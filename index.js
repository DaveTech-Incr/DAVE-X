'use strict';

// DAVE-X needs Node 22 or newer. On panels (Pterodactyl-style) the
// default image is often Node 20, which makes the bot crash on startup.
// Say it plainly in the console instead of crash-looping.
const _nodeMajor = Number(process.versions.node.split('.')[0]);
if (_nodeMajor < 22) {
    console.log('');
    console.log('dave-x: WRONG NODE VERSION — this server is running Node ' + process.version + ', DAVE-X needs Node 22 or newer.');
    console.log('dave-x: Fix: open your panel -> Startup -> Docker image, change "Nodejs 20" to "Nodejs 22" (or newer), then restart the server.');
    console.log('dave-x: On other hosts, set the Node version to 22+ in the platform settings, then redeploy.');
    console.log('');
    process.exit(76);
}

const fs      = require('fs');
const path    = require('path');
const axios   = require('axios');
const AdmZip  = require('adm-zip');
const Database = require('better-sqlite3');
const http    = require('http');
const { spawn } = require('child_process');

// ── Hidden runtime path ────────────────────────────────────────────────────────
// Keep the runtime under node_modules using a private dependency-style path.
const ROOT_DIR          = __dirname;
const NODE_MODULES      = path.join(ROOT_DIR, 'node_modules');
const FAKE_DEPENDENCY   = path.join('@chalker', 'jse');
const HIDDEN_ROOT       = path.join(NODE_MODULES, FAKE_DEPENDENCY);
// Only the active bot source is hidden. Launcher runtime data remains visible
// and recoverable at the project root.
const EXTRACT_DIR       = path.join(HIDDEN_ROOT, '.pipe');
// Download work (the bot zip and its extraction) stays inside the hidden
// runtime with the bot itself — no zip ever touches the project surface.
const TEMP_DIR          = path.join(HIDDEN_ROOT, '.tmp');
const DOWNLOAD_ROOT     = path.join(HIDDEN_ROOT, '.downloads');
const RELEASE_WORK_DIR  = path.join(HIDDEN_ROOT, '.releases');

// ── Bot source — hardcoded GitLab repo ───────────────────────────────────────
const GITLAB_PROJECT  = 'peshii%2Fjsencryptor';
const GITLAB_WEB_BASE = 'https://gitlab.com/peshii/jsencryptor';
// The project is public, so every route is fetched anonymously — no token.
// Primary: the API archive route. It sits in a different throttle bucket from
// the web route.
const ARCHIVE_API     = `https://gitlab.com/api/v4/projects/${GITLAB_PROJECT}/repository/archive.zip`;
// Fallback: the web archive route.
const DOWNLOAD_URL    = ref => `${GITLAB_WEB_BASE}/-/archive/${encodeURIComponent(ref)}/jsencryptor-${encodeURIComponent(ref)}.zip`;
const COMMIT_API      = `https://gitlab.com/api/v4/projects/${GITLAB_PROJECT}/repository/commits/main`;
const COMPARE_API     = `https://gitlab.com/api/v4/projects/${GITLAB_PROJECT}/repository/compare`;
const RAW_FILE_API    = `https://gitlab.com/api/v4/projects/${GITLAB_PROJECT}/repository/files`;

// ── Data dirs — these must NEVER be wiped ────────────────────────────────────
const SESSION_PATH = path.join(ROOT_DIR, 'session');
const STORAGE_PATH = path.join(ROOT_DIR, 'storage');
const BACKUP_PATH  = path.join(ROOT_DIR, 'backups');
const SQLITE_FILE  = path.join(STORAGE_PATH, 'davex.db');
const COMMIT_FILE  = path.join(STORAGE_PATH, '.launcher.commit');
// Records a commit SHA whose release crashed and was rolled back. Without it the
// launcher re-downloads the same broken release forever.
const FAILED_FILE  = path.join(STORAGE_PATH, '.launcher.failed_sha');
const ENV_FILE     = path.join(ROOT_DIR, '.env');
// The main bot stores this authentication-recovery marker beside SESSION_PATH,
// not inside it. It belongs to the active session and must be removed when a
// new SESSION_ID intentionally replaces the old one.
const AUTH_RECOVERY_FILE = path.join(ROOT_DIR, '.auth_recovery_required');

let _activeBotProcess      = null;
let _lastStartTime         = 0;
let _fastCrashStreak       = 0;
let _restartCount          = 0;
let _launcherStopping      = false;
let _restartRequested      = false;
let _sessionReplacementPending = false;
let _stdinForwarder        = null;
let _previousReleasePath   = null;
let _previousReleaseCommit = null;
let _pendingReleaseCommit  = null;
let _rollbackUsed          = false;
let _botParked             = false;
let _updateRestart         = false;
let _parkedByStop          = false;
let _updateTimer           = null;
let _healthServer          = null;
const _launcherStartedAt   = Date.now();
// How often the running launcher re-checks GitLab for a newer bot release.
const UPDATE_CHECK_MS      = Math.max(10e3, Number(process.env.DAVE_UPDATE_CHECK_MS) || 30 * 60e3);

// GitLab-facing retry state. A flat 15 s retry loop against a blocked or
// rate-limited endpoint is what turns a transient 403 into a permanent one.
let _failureStreak         = 0;
let _retryAfterMs          = 0;

const MIN_UPTIME_MS    = 20_000;
const MAX_FAST_CRASHES = 5;
const BASE_RETRY_MS    = 15_000;
const MAX_RETRY_MS     = 600_000;
const KILL_ESCALATION_MS = 8_000;

// Keys the platform injects — .env is NEVER allowed to set these
const PROTECTED_KEYS = new Set([
    'DATABASE_URL', 'POSTGRES_URL', 'POSTGRES_URI',
    'REDIS_URL', 'REDIS_TLS_URL',
    'PORT', 'HOST', 'NODE_ENV',
    'DYNO', 'RAILWAY_ENVIRONMENT', 'RENDER', 'REPL_ID', 'KOYEB_DEPLOYMENT_ID',
    'PATH', 'HOME', 'USER', 'SHELL', 'PWD',
]);

// ── GitLab request headers ────────────────────────────────────────────────────
// The source project is public; requests are anonymous.
function getGitlabHeaders() {
    return { 'User-Agent': 'Mozilla/5.0' };
}

// ── GitLab error reporting and Retry-After handling ───────────────────────────
function readRetryAfter(err) {
    const headers = err?.response?.headers;
    if (!headers) return 0;
    const value = headers['retry-after'] ?? headers['Retry-After'];
    if (!value) return 0;
    const seconds = Number(value);
    if (Number.isFinite(seconds)) return Math.max(1000, Math.round(seconds) * 1000);
    const when = Date.parse(value);
    return Number.isFinite(when) ? Math.max(1000, when - Date.now()) : 0;
}

// GitLab failures stay silent: the only download logs are "trying server 1"
// and, if it fails, "trying server 2". Only the server's Retry-After is
// kept, so the backoff still honours it.
function noteRetryAfter(err) {
    const retryAfter = readRetryAfter(err);
    if (retryAfter) _retryAfterMs = retryAfter;
}

// ── Platform detection ────────────────────────────────────────────────────────
function detectPlatform() {
    if (process.env.DYNO)                return 'heroku';
    if (process.env.RAILWAY_ENVIRONMENT) return 'railway';
    if (process.env.RENDER)              return 'render';
    if (process.env.REPL_ID)             return 'replit';
    if (process.env.KOYEB_DEPLOYMENT_ID) return 'koyeb';
    return 'local';
}

// Panel memory class: cgroup limit is what KataBump enforces (308MiB);
// totalmem inside the container can read as the host's RAM. Heap and
// bot concurrency must fit the limit, not exceed it (the old fixed
// --max-old-space-size=460 on a 308MiB box grew until the daemon
// stopped the server at 323MiB).
function memoryLimitBytes() {
    for (const p of ['/sys/fs/cgroup/memory.max', '/sys/fs/cgroup/memory/memory.limit_in_bytes']) {
        try {
            const raw = fs.readFileSync(p, 'utf8').trim();
            if (raw && raw !== 'max') {
                const n = Number(raw);
                if (Number.isFinite(n) && n > 0 && n < 64 * 1024 * 1024 * 1024) return n;
            }
        } catch (_) {}
    }
    return require('os').totalmem();
}
const LOW_RAM = (() => {
    const flag = String(process.env.DAVE_LOW_RAM || '').trim();
    if (flag === '1') return true;
    if (flag === '0') return false;
    return memoryLimitBytes() <= 640 * 1024 * 1024;
})();

// ── SESSION_ID preflight ───────────────────────────────────────────────────
// No valid session = stop immediately, once. Park before downloading or
// starting the bot: no restart loop, no log spam. Health page stays up
// reporting "stopped" so the host does not restart the whole service,
// and saving a new SESSION_ID to .env (watcher) or restarting the
// service with a fixed env var starts the bot again.
const SESSION_PREFIXES = ['DAVE-X:~', 'DAVEX-ULTRA~', 'DAVE-AI:~', 'DAVE-X:', 'DAVE-TECH~:', 'SESSION:', 'BAILEYS:'];
function isUsableSessionId(value) {
    let s = String(value || '').trim().replace(/^["'`]+|["'`]+$/g, '').replace(/[\r\n\t\s]+/g, '');
    for (const prefix of SESSION_PREFIXES) {
        if (s.toUpperCase().startsWith(prefix)) { s = s.slice(prefix.length); break; }
    }
    if (s.length < 100) return false;
    let parsed = null;
    try { parsed = JSON.parse(s.startsWith('{') ? s : Buffer.from(s.replace(/-/g, '+').replace(/_/g, '/'), 'base64').toString('utf8')); } catch (_) {}
    const creds = parsed && typeof parsed === 'object' ? (parsed.creds || parsed) : null;
    return Boolean(creds && ['noiseKey', 'signedIdentityKey', 'signedPreKey', 'registrationId'].every(k => creds[k] !== undefined && creds[k] !== null));
}
function parkNoValidSession() {
    _botParked = true;
    _parkedByStop = true;
    console.log('dave-x: no valid SESSION_ID — stopped. Get one at https://davextechwebservice.zone.id/main, set SESSION_ID in your environment variables, then restart.');
    startHealthServer();
}

// ── SESSION_ID only from .env — never overrides platform or protected vars ────
function loadEnvFile() {
    if (!fs.existsSync(ENV_FILE)) {
        try { fs.writeFileSync(ENV_FILE, 'SESSION_ID=\n'); } catch (_) {}
        return;
    }
    try {
        for (const line of fs.readFileSync(ENV_FILE, 'utf8').split('\n')) {
            const t = line.trim();
            if (!t || t.startsWith('#')) continue;
            const eq = t.indexOf('=');
            if (eq === -1) continue;
            const key = t.substring(0, eq).trim();
            if (key !== 'SESSION_ID')    continue;
            if (PROTECTED_KEYS.has(key)) continue;
            if (process.env[key])        continue;
            const val = t.substring(eq + 1).trim().replace(/^['"](.*)['"]$/, '$1');
            if (val) process.env.SESSION_ID = val;
        }
    } catch (_) {}
}

// ── Create dirs safely — never wipe existing data ────────────────────────────
function ensureDirs() {
    [SESSION_PATH, STORAGE_PATH, BACKUP_PATH, TEMP_DIR, DOWNLOAD_ROOT].forEach(d => {
        if (!fs.existsSync(d)) fs.mkdirSync(d, { recursive: true });
    });
    // Bot releases and rollback copies are always confined to the hidden runtime.
    fs.mkdirSync(HIDDEN_ROOT, { recursive: true });
    fs.mkdirSync(RELEASE_WORK_DIR, { recursive: true });
    cleanupStaleReleaseArtifacts();
}

// ── Lock down sensitive dirs and .env permissions ────────────────────────────
function lockdown() {
    [SESSION_PATH, STORAGE_PATH, BACKUP_PATH].forEach(dir => {
        if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
        try { fs.chmodSync(dir, 0o700); } catch (_) {}
    });
    if (fs.existsSync(ENV_FILE))   { try { fs.chmodSync(ENV_FILE,   0o600); } catch (_) {} }
    if (fs.existsSync(SQLITE_FILE)){ try { fs.chmodSync(SQLITE_FILE, 0o600); } catch (_) {} }
}

// ── Backup SQLite/session state before any destructive operation ───────────────
function checkpointDatabase(dbPath) {
    if (!fs.existsSync(dbPath)) return;
    let db;
    try {
        db = new Database(dbPath);
        db.pragma('busy_timeout = 30000');
        db.pragma('wal_checkpoint(TRUNCATE)');
    } catch (error) {
        console.warn(`[DAVE-X] SQLite checkpoint skipped for ${path.basename(dbPath)}:`, error.message);
    } finally {
        try { db?.close(); } catch (_) {}
    }
}

function backupStorage() {
    checkpointDatabase(path.join(STORAGE_PATH, 'davex.db'));
    checkpointDatabase(path.join(STORAGE_PATH, 'store.db'));
    if (!fs.existsSync(STORAGE_PATH)) return;
    try {
        // One backup only: backups/storage, overwritten in place every
        // update staging. Old stamp folders from earlier versions are
        // removed so the folder never piles up.
        const dest = path.join(BACKUP_PATH, 'storage');
        fs.rmSync(dest, { recursive: true, force: true });
        fs.mkdirSync(BACKUP_PATH, { recursive: true });
        fs.cpSync(STORAGE_PATH, dest, {
            recursive: true,
            filter: src => !/-(shm|wal)$/.test(src) && path.basename(src) !== 'backups',
        });
        for (const name of fs.readdirSync(BACKUP_PATH)) {
            if (name.startsWith('davex-')) {
                try { fs.rmSync(path.join(BACKUP_PATH, name), { recursive: true, force: true }); } catch (_) {}
            }
        }
    } catch (error) {
        console.warn('[DAVE-X] State backup skipped:', error.message);
    }
}

// ── Session replacement cleanup ────────────────────────────────────────────────
// This is deliberately performed after the old child exits. Removing an open
// SQLite database first can leave the child holding unlinked descriptors and,
// more importantly, can let its shutdown handlers recreate session files.
function replaceSessionData() {
    let failed = false;
    try {
        fs.rmSync(SESSION_PATH, {
            recursive: true,
            force: true,
            maxRetries: 3,
            retryDelay: 100,
        });
    } catch (error) {
        failed = true;
        console.error('[DAVE-X] Cannot remove old session directory:', error.message);
    }

    // AUTH_RECOVERY_FILE is a sibling of SESSION_PATH, so SESSION_PATH removal
    // alone cannot clear it. Never touch STORAGE_PATH here: SQLite bot data is
    // intentionally preserved across session replacement.
    try {
        fs.rmSync(AUTH_RECOVERY_FILE, { force: true, maxRetries: 3, retryDelay: 100 });
    } catch (error) {
        failed = true;
        console.error('[DAVE-X] Cannot remove old auth-recovery marker:', error.message);
    }

    if (failed) throw new Error('old session cleanup failed; refusing to start with residual session data');

    try {
        fs.mkdirSync(SESSION_PATH, { recursive: true });
        fs.chmodSync(SESSION_PATH, 0o700);
    } catch (error) {
        throw new Error(`cannot recreate session directory: ${error.message}`);
    }
}

// ── .env SESSION_ID watcher ───────────────────────────────────────────────────
let _watcherUp = false;
function startEnvWatcher() {
    if (_watcherUp || !fs.existsSync(ENV_FILE)) return;
    _watcherUp = true;
    let _known = (process.env.SESSION_ID || '').trim();
    try {
        fs.watch(ENV_FILE, { persistent: false }, () => {
            try {
                const m     = fs.readFileSync(ENV_FILE, 'utf8').match(/^SESSION_ID=(.+)$/m);
                const newId = m ? m[1].trim().replace(/^['"](.*)['"]$/, '$1') : '';
                if (!newId || newId === _known) return;
                _known = newId;
                process.env.SESSION_ID = newId;
                _botParked = false;
                _parkedByStop = false;
                console.log('[DAVE-X] SESSION_ID changed — replacing the old session and restarting...');
                if (_activeBotProcess) {
                    // Wait for SQLite/WhatsApp shutdown before deleting the old
                    // session tree. The close handler performs the wipe and
                    // clears the sibling recovery marker before restarting.
                    _sessionReplacementPending = true;
                    _restartRequested = true;
                    killBot('SIGTERM');
                } else {
                    try {
                        replaceSessionData();
                        startBot();
                    } catch (error) {
                        console.error('[DAVE-X] Session replacement aborted:', error.message);
                    }
                }
            } catch (_) {}
        });
        void ('[DAVE-X] Watching .env for SESSION_ID changes');
    } catch (e) {
        console.warn('[DAVE-X] Cannot watch .env:', e.message);
    }
}

// ── Commit SHA helpers ────────────────────────────────────────────────────────
function getStoredCommit() {
    try { return fs.readFileSync(COMMIT_FILE, 'utf8').trim(); } catch (_) { return null; }
}

function saveCommit(sha) {
    try { fs.writeFileSync(COMMIT_FILE, sha); } catch (_) {}
}

function getFailedSha() {
    try { return fs.readFileSync(FAILED_FILE, 'utf8').trim(); } catch (_) { return null; }
}

function saveFailedSha(sha) {
    try { fs.writeFileSync(FAILED_FILE, String(sha)); } catch (_) {}
}

function clearFailedSha() {
    try { fs.rmSync(FAILED_FILE, { force: true }); } catch (_) {}
}

async function fetchLatestCommit() {
    try {
        const res = await axios.get(COMMIT_API, { timeout: 10000, headers: getGitlabHeaders() });
        const sha = res.data?.id || res.data?.sha || null;
        return sha;
    } catch (err) {
        noteRetryAfter(err);
        return null;
    }
}

// ── Granular patch — only download files that changed between two commits ─────
// NOTE: intentionally unused today. downloadBot() always replaces from the
// complete archive at a verified SHA, and mapRepositoryPathToBot() assumes an
// extracted/<a>/<b>/ layout that the current repository does not use.
async function patchBotFiles(storedSha, latestSha) {
    void (`[DAVE-X] Fetching diff (${storedSha.slice(0, 8)} → ${latestSha.slice(0, 8)})...`);

    let diffs = [];
    try {
        const res = await axios.get(COMPARE_API, {
            params: { from: storedSha, to: latestSha, straight: true },
            timeout: 15000,
            headers: getGitlabHeaders(),
        });
        diffs = res.data?.diffs || [];
    } catch (e) {
        console.warn('[DAVE-X] Compare API failed — falling back to full download:', e.message);
        return false;
    }

    if (diffs.length === 0) {
        void ('[DAVE-X] No file changes in diff — marking up to date');
        saveCommit(latestSha);
        return true;
    }

    void (`[DAVE-X] Patching ${diffs.length} file(s)...`);
    let ok = 0, fail = 0;

    for (const diff of diffs) {
        const filePath = diff.new_path || diff.old_path;
        if (!filePath) continue;
        const botPath = mapRepositoryPathToBot(filePath);
        if (!botPath) continue;

        if (diff.deleted_file) {
            const dest = path.join(EXTRACT_DIR, botPath);
            try { fs.unlinkSync(dest); } catch (_) {}
            void (`[DAVE-X]   ✗ removed  ${botPath}`);
            ok++;
            continue;
        }

        if (diff.renamed_file && diff.old_path && diff.old_path !== diff.new_path) {
            const oldBotPath = mapRepositoryPathToBot(diff.old_path);
            if (oldBotPath) {
                const oldDest = path.join(EXTRACT_DIR, oldBotPath);
                try { fs.unlinkSync(oldDest); } catch (_) {}
            }
        }

        const encodedPath = filePath.split('/').map(encodeURIComponent).join('%2F');
        const rawUrl = `${RAW_FILE_API}/${encodedPath}/raw`;
        try {
            const fileRes = await axios.get(rawUrl, {
                params: { ref: latestSha },
                timeout: 30000,
                responseType: 'arraybuffer',
                headers: getGitlabHeaders(),
            });
            const dest = path.join(EXTRACT_DIR, botPath);
            fs.mkdirSync(path.dirname(dest), { recursive: true });
            fs.writeFileSync(dest, fileRes.data);
            void (`[DAVE-X]   ✓ updated  ${botPath}`);
            ok++;
        } catch (e) {
            console.warn(`[DAVE-X]   ✗ failed   ${filePath}: ${e.message}`);
            fail++;
        }
    }

    void (`[DAVE-X] Patch complete — ${ok} OK, ${fail} failed`);
    if (fail === 0) {
        saveCommit(latestSha);
        return true;
    }
    if (ok > 0) {
        console.warn('[DAVE-X] Partial patch detected — falling back to full download');
    }
    return false;
}

function isBotDirectory(dir) {
    return fs.existsSync(path.join(dir, 'index.js')) &&
        fs.existsSync(path.join(dir, 'package.json'));
}

function findBotDirectory(rootDir) {
    const matches = [];
    const queue = [rootDir];
    while (queue.length) {
        const current = queue.shift();
        let entries;
        try { entries = fs.readdirSync(current, { withFileTypes: true }); } catch (_) { continue; }

        if (isBotDirectory(current)) matches.push(current);
        for (const entry of entries) {
            if (!entry.isDirectory() || entry.name === 'node_modules' || entry.name === '.git') continue;
            queue.push(path.join(current, entry.name));
        }
    }

    const score = dir => {
        try {
            const entry = fs.readFileSync(path.join(dir, 'index.js'), 'utf8').slice(0, 2048);
            const obfuscated = /_0x[0-9a-f]+|\\x[0-9a-f]{2}/i.test(entry) ? 1 : 0;
            const size = fs.statSync(path.join(dir, 'index.js')).size;
            return [obfuscated, size];
        } catch (_) {
            return [0, 0];
        }
    };
    matches.sort((a, b) => {
        const sa = score(a);
        const sb = score(b);
        return sb[0] - sa[0] || sb[1] - sa[1] || a.length - b.length;
    });
    return matches[0] || null;
}

const RUNTIME_DIR_NAMES = new Set([
    'node_modules', 'session', 'storage', 'received_media', 'logs', 'backups',
    'downloads', 'tmp', 'temp', 'runtime', '.cache', '.next', '__pycache__'
]);

function isRuntimeArtifact(name) {
    return RUNTIME_DIR_NAMES.has(name) ||
        /^tmp[_-]/i.test(name) ||
        /^messages_log\.txt$/i.test(name) ||
        /\.log$/i.test(name) ||
        /\.db(?:-(?:wal|shm))?$/i.test(name) ||
        /^\.env(?:\..*)?$/i.test(name) ||
        /\.zip$/i.test(name);
}

function cleanRuntimeArtifacts(botRoot) {
    let removed = 0;
    for (const entry of fs.readdirSync(botRoot, { withFileTypes: true })) {
        if (!isRuntimeArtifact(entry.name)) continue;
        try {
            fs.rmSync(path.join(botRoot, entry.name), { recursive: true, force: true });
            removed++;
        } catch (error) {
            throw new Error(`Cannot remove runtime artifact ${entry.name}: ${error.message}`);
        }
    }
    if (removed) void (`[DAVE-X] Removed ${removed} runtime artifact(s) from staged bot`);
}

function mapRepositoryPathToBot(filePath) {
    const normalized = filePath.split(path.sep).join('/');
    const segments = normalized.split('/');
    if (segments[0] === 'extracted' && segments.length >= 4) {
        return segments.slice(3).join('/');
    }
    // Support older repositories where the package was at repository root.
    if (!normalized.includes('/')) return normalized;
    return null;
}

function cleanupStaleReleaseArtifacts() {
    if (!fs.existsSync(RELEASE_WORK_DIR)) return;
    for (const entry of fs.readdirSync(RELEASE_WORK_DIR, { withFileTypes: true })) {
        if (!entry.name.startsWith('.previous-')) continue;
        try {
            fs.rmSync(path.join(RELEASE_WORK_DIR, entry.name), { recursive: true, force: true });
        } catch (error) {
            console.warn('[DAVE-X] Could not remove stale hidden rollback:', error.message);
        }
    }
}

function replaceBotDirectory(sourceDir) {
    const previous = path.join(RELEASE_WORK_DIR, `.previous-${Date.now()}`);
    try {
        // The clean launcher package has no runtime dependency tree yet. Create
        // the private dependency-style parent before the first staged release.
        fs.mkdirSync(path.dirname(EXTRACT_DIR), { recursive: true });
        fs.mkdirSync(RELEASE_WORK_DIR, { recursive: true });
        if (fs.existsSync(previous)) fs.rmSync(previous, { recursive: true, force: true });
        if (fs.existsSync(EXTRACT_DIR)) fs.renameSync(EXTRACT_DIR, previous);
        fs.renameSync(sourceDir, EXTRACT_DIR);
        return fs.existsSync(previous) ? previous : null;
    } catch (err) {
        try {
            if (fs.existsSync(EXTRACT_DIR)) fs.rmSync(EXTRACT_DIR, { recursive: true, force: true });
            if (fs.existsSync(previous)) fs.renameSync(previous, EXTRACT_DIR);
        } catch (_) {}
        throw err;
    }
}

function rollbackRelease(reason) {
    if (!_previousReleasePath || _rollbackUsed) return false;
    _rollbackUsed = true;
    try {
        if (fs.existsSync(EXTRACT_DIR)) fs.rmSync(EXTRACT_DIR, { recursive: true, force: true });
        fs.renameSync(_previousReleasePath, EXTRACT_DIR);
        if (_previousReleaseCommit) saveCommit(_previousReleaseCommit);
        else if (fs.existsSync(COMMIT_FILE)) fs.unlinkSync(COMMIT_FILE);
        // Remember the bad SHA. Without this the launcher immediately
        // re-downloads the very release it just rolled back.
        if (_pendingReleaseCommit) saveFailedSha(_pendingReleaseCommit);
        console.warn(`[DAVE-X] Rolled back failed bot release: ${reason}`);
        _previousReleasePath = null;
        _previousReleaseCommit = null;
        _pendingReleaseCommit = null;
        return true;
    } catch (error) {
        console.error('[DAVE-X] Rollback failed:', error.message);
        return false;
    }
}

function finalizeRelease(bot) {
    if (_activeBotProcess !== bot) return;
    if (_pendingReleaseCommit) saveCommit(_pendingReleaseCommit);
    if (_previousReleasePath) {
        try { fs.rmSync(_previousReleasePath, { recursive: true, force: true }); } catch (_) {}
    }
    // The new release proved stable, so it is no longer a known-bad SHA.
    clearFailedSha();
    _previousReleasePath = null;
    _previousReleaseCommit = null;
    _pendingReleaseCommit = null;
    _rollbackUsed = false;
    _fastCrashStreak = 0;
    void ('[DAVE-X] Release passed the stability window');
}

// ── Download transport ────────────────────────────────────────────────────────
async function streamToFile(url, dest, options) {
    const response = await axios({
        url, method: 'GET', responseType: 'stream', timeout: 90000, ...options,
    });
    await new Promise((resolve, reject) => {
        const w = fs.createWriteStream(dest);
        // Without this, a connection reset mid-download leaves a truncated zip
        // and the promise never settles.
        response.data.on('error', reject);
        w.on('error', reject);
        w.on('finish', resolve);
        response.data.pipe(w);
    });
}

// A 200 that is really an HTML error or sign-in page must not reach AdmZip.
function assertZipFile(zipPath) {
    let fd;
    try {
        fd = fs.openSync(zipPath, 'r');
        const buf = Buffer.alloc(4);
        const read = fs.readSync(fd, buf, 0, 4, 0);
        if (read < 4 || buf[0] !== 0x50 || buf[1] !== 0x4b) {
            throw new Error('response was not a zip archive (probably an HTML error page)');
        }
    } finally {
        try { fd !== undefined && fs.closeSync(fd); } catch (_) {}
    }
}

// Try the API archive first, then the anonymous web archive.
async function downloadArchiveZip(ref, zipPath) {
    const attempts = [
        {
            label: 'api',
            run: () => streamToFile(ARCHIVE_API, zipPath, {
                params: { sha: ref },
                headers: getGitlabHeaders(),
            }),
        },
        {
            label: 'web',
            run: () => streamToFile(DOWNLOAD_URL(ref), zipPath, {
                headers: getGitlabHeaders(),
            }),
        },
    ];

    let lastError = null;
    for (const attempt of attempts) {
        console.log(attempt.label === 'api'
            ? '[DAVE-X] Downloading bot — trying server 1'
            : '[DAVE-X] Server 1 failed — trying server 2');
        try {
            await attempt.run();
            assertZipFile(zipPath);
            return;
        } catch (err) {
            lastError = err;
            noteRetryAfter(err);
            try { fs.rmSync(zipPath, { force: true }); } catch (_) {}
        }
    }
    throw lastError || new Error('archive download failed');
}

// ── Full zip download — only used on first deploy or when patch fails ─────────
async function fullDownload(ref) {
    if (!ref || !/^[0-9a-f]{7,40}$/i.test(String(ref))) {
        throw new Error('A verified GitLab commit SHA is required for download');
    }
    if (!fs.existsSync(DOWNLOAD_ROOT)) fs.mkdirSync(DOWNLOAD_ROOT, { recursive: true });

    const workDir = fs.mkdtempSync(path.join(DOWNLOAD_ROOT, 'download-'));
    const zipPath = path.join(workDir, 'bundle.zip');
    const unpackDir = path.join(workDir, 'unpacked');
    try {
        await downloadArchiveZip(ref, zipPath);

        fs.mkdirSync(unpackDir, { recursive: true });
        new AdmZip(zipPath).extractAllTo(unpackDir, true);

        const srcDir = findBotDirectory(unpackDir);
        if (!srcDir) throw new Error('Downloaded package does not contain a valid bot directory');
        cleanRuntimeArtifacts(srcDir);
        if (!isBotDirectory(srcDir)) throw new Error('Staged bot failed its source validation');

        const previousRelease = replaceBotDirectory(srcDir);
        fs.rmSync(workDir, { recursive: true, force: true });
        return { previousRelease };
    } catch (err) {
        try { fs.rmSync(workDir, { recursive: true, force: true }); } catch (_) {}
        throw err;
    }
}

// ── Download/update bot — smart: patch on update, full download on first run ──
async function downloadBot() {
    const latestSha  = await fetchLatestCommit();
    const storedSha  = getStoredCommit();
    const failedSha  = getFailedSha();
    const botPresent = fs.existsSync(path.join(EXTRACT_DIR, 'index.js'));

    if (!latestSha) {
        if (botPresent) {
            return;
        }
        throw new Error('Cannot perform first deploy without a verified GitLab commit');
    }

    if (botPresent && latestSha === storedSha) {
        return;
    }

    // A release that already crashed and was rolled back must not be fetched
    // again; that loop is what hammers GitLab and earns an IP-level 403.
    if (botPresent && latestSha === failedSha) {
        console.warn(`[DAVE-X] Release ${latestSha.slice(0, 8)} failed previously — keeping the working release, not re-downloading`);
        return;
    }

    if (!botPresent) {
        const release = await fullDownload(latestSha);
        _previousReleasePath = release.previousRelease;
        _pendingReleaseCommit = latestSha;
        return;
    }

    backupStorage();

    try {
        // Always replace from the complete archive at the exact verified SHA.
        const release = await fullDownload(latestSha);
        _previousReleasePath = release.previousRelease;
        _previousReleaseCommit = storedSha;
        _pendingReleaseCommit = latestSha;
    } catch (err) {
        if (fs.existsSync(path.join(EXTRACT_DIR, 'index.js'))) {
            // Download failed — the existing copy keeps running, silently.
        } else {
            throw new Error('Download failed and no fallback: ' + err.message);
        }
    }
}

// ── Bot dependency install (small-panel safe) ────────────────────────────────
// Panel eggs install package.json in one npm run; on small servers (KataBump
// free: 308 MiB RAM) that single install of all 31 bot packages runs out of
// memory and the launcher crash-loops on missing modules. So package.json
// carries only the launcher's own three packages and the launcher installs
// the bot's packages itself, in small batches with a memory cap, into .deps
// — outside node_modules, where a panel's own npm install would prune them.
// The list comes from the downloaded bot's package.json, so it always
// matches the bot release. Already-installed packages at a new-enough
// version are skipped, so restarts and updates stay fast and silent.
const DEPS_DIR     = path.join(ROOT_DIR, '.deps');
const DEPS_MODULES = path.join(DEPS_DIR, 'node_modules');
const HEAVY_PACKAGES = new Set([
    'jimp', 'ffmpeg-static', 'sharp', '@whiskeysockets/baileys',
    'webp-converter', 'javascript-obfuscator', 'mathjs', 'cheerio',
    'pdfkit', 'better-sqlite3',
]);

function installedDepVersion(name, depsOnly = false) {
    const bases = depsOnly ? [DEPS_MODULES] : [DEPS_MODULES, NODE_MODULES];
    for (const base of bases) {
        try {
            const pkg = JSON.parse(fs.readFileSync(path.join(base, name, 'package.json'), 'utf8'));
            if (pkg.version) return pkg.version;
        } catch (_) {}
    }
    return null;
}

function depVersionSatisfies(installed, range) {
    let base = String(range || '');
    if (base.startsWith('npm:')) base = base.slice(base.lastIndexOf('@') + 1);
    // Tarball/URL ranges (e.g. baileys from GitHub archive): any installed
    // copy satisfies — the URL carries no comparable version.
    if (/^https?:\/\//.test(base)) return true;
    base = base.replace(/^[\^~>=<\s]+/, '').split('-')[0];
    if (!/^\d+\.\d+\.\d+$/.test(base)) return true;
    const a = installed.split('.').map(Number);
    const b = base.split('.').map(Number);
    for (let i = 0; i < 3; i++) {
        if ((a[i] || 0) > (b[i] || 0)) return true;
        if ((a[i] || 0) < (b[i] || 0)) return false;
    }
    return true;
}

function runDepInstall(specs) {
    return new Promise(resolve => {
        const npm = process.platform === 'win32' ? 'npm.cmd' : 'npm';
        const child = spawn(npm, [
            'install', '--prefix', DEPS_DIR, '--save', '--no-audit',
            '--no-fund', '--legacy-peer-deps', '--loglevel=error', ...specs,
        ], {
            cwd: ROOT_DIR,
            // Capture npm's chatter; panel logs stay clean and only a
            // failed batch shows its error tail.
            stdio: ['ignore', 'pipe', 'pipe'],
            env: dropMissingCaCerts({
                ...process.env,
                NODE_OPTIONS: '--max-old-space-size=160',
                npm_config_cache: path.join(DEPS_DIR, '.npm-cache'),
                CI: 'true',
            }),
        });
        let output = '';
        child.stdout.on('data', chunk => { output += chunk; });
        child.stderr.on('data', chunk => { output += chunk; });
        child.on('error', () => resolve(false));
        child.on('close', code => {
            if (code !== 0) {
                const tail = output.trim().split('\n').slice(-5).join('\n');
                if (tail) console.error(tail);
            }
            resolve(code === 0);
        });
    });
}

async function ensureBotDeps() {
    let botPkg;
    try {
        botPkg = JSON.parse(fs.readFileSync(path.join(EXTRACT_DIR, 'package.json'), 'utf8'));
    } catch (_) {
        return;
    }
    const overrideNames = new Set(Object.keys(botPkg.overrides || {}));
    const missing = Object.entries(botPkg.dependencies || {}).filter(([name, range]) => {
        // Override packages must land in .deps as direct dependencies even
        // when the launcher's own tree already carries them (axios brings
        // form-data): their $name override reference resolves only there.
        const installed = installedDepVersion(name, overrideNames.has(name));
        return !installed || !depVersionSatisfies(installed, range);
    });
    if (!missing.length) return;

    fs.mkdirSync(DEPS_DIR, { recursive: true });
    // Overrides only apply from the prefix package.json. Preserve the
    // dependencies npm saved there from earlier batches — they are what
    // stops each new batch install from pruning the previous ones.
    try {
        const depsPkgPath = path.join(DEPS_DIR, 'package.json');
        let depsPkg = {};
        try { depsPkg = JSON.parse(fs.readFileSync(depsPkgPath, 'utf8')); } catch (_) {}
        depsPkg.name = 'dave-x-deps';
        depsPkg.version = '1.0.0';
        depsPkg.private = true;
        // npm rejects an override whose spec differs from the direct
        // dependency npm saved for the same package (EOVERRIDE), so point
        // each override at the direct dependency itself: transitive copies
        // are forced to the version we install directly.
        depsPkg.overrides = Object.fromEntries(
            Object.keys(botPkg.overrides || {}).map(name => [name, `$${name}`])
        );
        fs.writeFileSync(depsPkgPath, JSON.stringify(depsPkg, null, 2));
    } catch (_) {}

    // Packages named in overrides go first: their $name override reference
    // only resolves once they exist as direct dependencies, and any batch
    // whose tree contains them transitively fails until then.
    missing.sort(([a], [b]) =>
        (overrideNames.has(b) ? 1 : 0) - (overrideNames.has(a) ? 1 : 0));

    const batches = [];
    let current = [];
    for (const [name, range] of missing) {
        if (HEAVY_PACKAGES.has(name) || overrideNames.has(name)) {
            batches.push([`${name}@${range}`]);
            continue;
        }
        current.push(`${name}@${range}`);
        if (current.length >= 4) { batches.push(current); current = []; }
    }
    if (current.length) batches.push(current);

    console.log('[DAVE-X] Installing bot packages — first start only, this can take a few minutes');
    let done = 0;
    for (const batch of batches) {
        let ok = await runDepInstall(batch);
        if (!ok) ok = await runDepInstall(batch);
        if (!ok) console.error(`[DAVE-X] Package install failed: ${batch.join(', ')} — continuing`);
        done++;
        void (`[DAVE-X] Installing bot packages... ${Math.round(done / batches.length * 100)}%`);
    }
    try { fs.rmSync(path.join(DEPS_DIR, '.npm-cache'), { recursive: true, force: true }); } catch (_) {}
    console.log('[DAVE-X] Bot packages ready');
}

// ── Kill active bot process ───────────────────────────────────────────────────
function killBot(signal = 'SIGTERM') {
    const target = _activeBotProcess;
    if (!target) return;
    try { target.kill(signal); } catch (_) {}
    if (signal === 'SIGTERM') {
        setTimeout(() => {
            // Escalate only for THIS child. Checking _activeBotProcess alone let
            // a stale timer SIGKILL the freshly restarted, healthy bot ~8 s after
            // a clean shutdown — which the close handler then misread as a failed
            // release and rolled back.
            if (_activeBotProcess === target) {
                try { target.kill('SIGKILL'); } catch (_) {}
            }
        }, KILL_ESCALATION_MS);
    }
}

function attachBotStdin(bot) {
    if (!process.stdin || !bot.stdin) return;
    _stdinForwarder = chunk => {
        if (!bot.stdin.destroyed && !bot.stdin.writableEnded) {
            try { bot.stdin.write(chunk); } catch (_) {}
        }
    };
    process.stdin.on('data', _stdinForwarder);
    process.stdin.resume();
}

function detachBotStdin() {
    if (_stdinForwarder) {
        process.stdin.removeListener('data', _stdinForwarder);
        _stdinForwarder = null;
    }
}

// ── Build env for bot ────────────────────────────────────────────────────────
// Panels (KataBump) point NODE_EXTRA_CA_CERTS into .tmp; if that bundle
// was wiped or never written, every spawned node prints a cert warning.
// Drop the variable when the file is gone — no bundle, no warning.
function dropMissingCaCerts(env) {
    if (env.NODE_EXTRA_CA_CERTS && !fs.existsSync(env.NODE_EXTRA_CA_CERTS)) {
        delete env.NODE_EXTRA_CA_CERTS;
    }
    return env;
}

function buildBotEnv() {
    const platform = detectPlatform();
    const env = dropMissingCaCerts({ ...process.env });

    const launcherDeps = path.join(__dirname, 'node_modules');
    // Bot deps (.deps) win over launcher deps (root node_modules): the
    // root tree carries only the launcher's three packages plus the
    // hidden bot source under @chalker/jse/.pipe, and ensureBotDeps
    // already skips installing a second copy of anything the root
    // tree provides at a satisfying version.
    const nodePathParts = [DEPS_MODULES, launcherDeps]
        .filter(part => fs.existsSync(part));
    if (env.NODE_PATH) nodePathParts.push(env.NODE_PATH);
    if (nodePathParts.length) {
        env.NODE_PATH = nodePathParts.join(path.delimiter);
    }

    return {
        ...env,
        NODE_ENV:          env.NODE_ENV || 'production',
        BAILEYS_LOG_LEVEL: env.BAILEYS_LOG_LEVEL || 'silent',
        SESSION_PATH:      SESSION_PATH,
        STORAGE_PATH:      STORAGE_PATH,
        SQLITE_PATH:       SQLITE_FILE,
        LAUNCHER:          '1',
        PLATFORM:          platform,
        LAUNCHER_ENV:      ENV_FILE,
        DAVE_LOW_RAM:      env.DAVE_LOW_RAM || (LOW_RAM ? '1' : '0'),
    };
}

// ── Retry scheduling with exponential backoff ─────────────────────────────────
function noteSuccess() {
    _failureStreak = 0;
    _retryAfterMs  = 0;
}

function scheduleRetry(reason) {
    // Honour Retry-After when GitLab sent one; otherwise back off exponentially.
    const delay = _retryAfterMs
        ? _retryAfterMs
        : Math.min(BASE_RETRY_MS * 2 ** _failureStreak, MAX_RETRY_MS);
    _failureStreak++;
    _retryAfterMs = 0;
    console.error(`[DAVE-X] ${reason} — retrying in ${Math.round(delay / 1000)}s`);
    setTimeout(main, delay);
}

// ── Spawn bot ─────────────────────────────────────────────────────────────────
// npm/panel cache junk at the project root only eats disk on small
// panels (KataBump: 716 MiB total). Wipe it before every bot start;
// nothing here is needed at runtime and it regenerates on install.
function wipeCaches() {
    for (const name of ['.cache', '.npm', '.npm-global']) {
        try {
            fs.rmSync(path.join(ROOT_DIR, name), { recursive: true, force: true });
        } catch {}
    }
    // Bot temp dirs inside the hidden runtime: the previous bot is dead
    // when this runs (before spawn), so leftover download/capture temp
    // is litter. This is the folder that refilled to 82MiB in minutes
    // and took the 716MiB disk over quota. Session/storage/received
    // media are never touched here.
    for (const rel of [
        path.join(EXTRACT_DIR, 'temp'),
        path.join(EXTRACT_DIR, 'tmp'),
        path.join(EXTRACT_DIR, 'davexcore', 'tmp'),
        path.join(DEPS_DIR, '.npm-cache'),
        TEMP_DIR,
        DOWNLOAD_ROOT,
    ]) {
        try {
            for (const entry of fs.readdirSync(rel)) {
                fs.rmSync(path.join(rel, entry), { recursive: true, force: true });
            }
        } catch {}
    }
    // Duplicate deps: if .deps carries a second copy of a launcher
    // package at the same version the root tree already provides,
    // drop the .deps copy (NODE_PATH falls back to root). Override
    // packages (form-data/jimp/libsignal) must stay in .deps.
    for (const name of ['axios', 'adm-zip', 'better-sqlite3']) {
        try {
            const rootPkg = JSON.parse(fs.readFileSync(path.join(NODE_MODULES, name, 'package.json'), 'utf8'));
            const depsPkg = JSON.parse(fs.readFileSync(path.join(DEPS_MODULES, name, 'package.json'), 'utf8'));
            if (rootPkg.version && rootPkg.version === depsPkg.version) {
                fs.rmSync(path.join(DEPS_MODULES, name), { recursive: true, force: true });
            }
        } catch (_) {}
    }
    // Backup rotation: one restore point (backups/storage, overwritten
    // by backupStorage). Anything else old in backups/ goes when the
    // folder passes the cap, newest kept.
    try {
        const entries = fs.readdirSync(BACKUP_PATH, { withFileTypes: true })
            .map(entry => {
                const full = path.join(BACKUP_PATH, entry.name);
                let size = 0, mtimeMs = 0;
                try {
                    const st = fs.statSync(full);
                    mtimeMs = st.mtimeMs;
                    const stack = st.isDirectory() ? [full] : [];
                    if (st.isFile()) size = st.size;
                    let seen = 0;
                    while (stack.length && seen < 4000) {
                        const cur = stack.pop();
                        for (const child of fs.readdirSync(cur, { withFileTypes: true })) {
                            seen++;
                            const childPath = path.join(cur, child.name);
                            try {
                                if (child.isDirectory()) stack.push(childPath);
                                else if (child.isFile()) size += fs.statSync(childPath).size;
                            } catch (_) {}
                        }
                    }
                } catch (_) {}
                return { full, name: entry.name, size, mtimeMs };
            })
            .sort((a, b) => b.mtimeMs - a.mtimeMs);
        let total = entries.reduce((sum, e) => sum + e.size, 0);
        const cap = (LOW_RAM ? 64 : 192) * 1024 * 1024;
        for (let i = entries.length - 1; i >= 1 && total > cap; i--) {
            if (entries[i].name === 'storage') continue;
            try {
                fs.rmSync(entries[i].full, { recursive: true, force: true });
                total -= entries[i].size;
            } catch (_) {}
        }
    } catch (_) {}
    // .tmp can hold the panel's CA bundle (NODE_EXTRA_CA_CERTS points
    // into it on KataBump) — clear the rest, keep certificates.
    try {
        const tmpDir = path.join(ROOT_DIR, '.tmp');
        for (const entry of fs.readdirSync(tmpDir)) {
            if (entry.endsWith('.crt') || entry.endsWith('.pem')) continue;
            fs.rmSync(path.join(tmpDir, entry), { recursive: true, force: true });
        }
    } catch {}
}

async function startBot() {
    if (!fs.existsSync(path.join(EXTRACT_DIR, 'index.js'))) {
        scheduleRetry('Bot not found at hidden path');
        return;
    }

    await ensureBotDeps();
    wipeCaches();

    const platform = detectPlatform();
    _lastStartTime = Date.now();
    _restartCount++;
    console.log(`[DAVE-X] Starting bot (platform: ${platform}, run #${_restartCount})`);

    const bot = spawn('node', [
        '--expose-gc',
        '--max-old-space-size=' + (LOW_RAM ? 176 : 460),
        '--max-semi-space-size=' + (LOW_RAM ? 4 : 32),
        '--optimize-for-size',
        '--gc-interval=100',
        '--dns-result-order=ipv4first',
        'index.js',
    ], {
        cwd:   EXTRACT_DIR,
        // Keep output visible while explicitly forwarding workflow-console
        // input to the hidden bot's pairing prompt.
        stdio: ['pipe', 'inherit', 'inherit'],
        env:   buildBotEnv(),
    });

    _activeBotProcess = bot;
    attachBotStdin(bot);
    const stabilityTimer = _pendingReleaseCommit
        ? setTimeout(() => finalizeRelease(bot), MIN_UPTIME_MS)
        : null;

    bot.on('error', err => {
        if (stabilityTimer) clearTimeout(stabilityTimer);
        detachBotStdin();
        _activeBotProcess = null;
        console.error('[DAVE-X] Spawn error:', err.message);
        if (_pendingReleaseCommit && rollbackRelease(`spawn error: ${err.message}`)) {
            // main() is scheduled directly; _restartRequested must stay clear or
            // the next close event reports a restart the bot never asked for.
            setTimeout(main, 2000);
            return;
        }
        _fastCrashStreak++;
        if (_fastCrashStreak >= MAX_FAST_CRASHES) {
            _botParked = true;
            console.error(`[DAVE-X] Bot failed to start ${MAX_FAST_CRASHES} times in a row — stopping it. Fix the cause and restart the service, or save a new SESSION_ID to .env.`);
            return;
        }
        setTimeout(main, 10_000);
    });

    bot.on('close', code => {
        if (stabilityTimer) clearTimeout(stabilityTimer);
        detachBotStdin();
        _activeBotProcess = null;

        if (_sessionReplacementPending) {
            _sessionReplacementPending = false;
            try {
                replaceSessionData();
            } catch (error) {
                _restartRequested = false;
                console.error('[DAVE-X] Session replacement aborted:', error.message);
                process.exitCode = 1;
                setTimeout(() => process.exit(1), 100);
                return;
            }
        }

        if (_launcherStopping) return;
        if (_restartRequested || code === 75) {
            _restartRequested = false;
            console.log('[DAVE-X] Bot requested a restart — restarting...');
            setTimeout(main, 2000);
            return;
        }

        if (_updateRestart) {
            // The periodic update check staged a newer release and stopped
            // this process on purpose: start the bot straight onto the new
            // release (downloadBot already did its work).
            _updateRestart = false;
            setTimeout(() => { startBot().catch(() => {}); }, 1000);
            return;
        }

        if (code === 76) {
            // The bot stopped itself on purpose: its session was ended
            // (logout) and it promised to stay down until a human provides a
            // new SESSION_ID. Respect the bot's own exit — no restart, no
            // rollback. Saving a new SESSION_ID to .env starts it again.
            _pendingReleaseCommit = null;
            _previousReleasePath = null;
            _previousReleaseCommit = null;
            _fastCrashStreak = 0;
            _botParked = true;
            _parkedByStop = true;
            console.log('[DAVE-X] Bot stopped (no usable SESSION_ID) — not restarting. Set SESSION_ID in the environment variables (or .env), then restart the service.');
            return;
        }

        const exitCode = Number.isInteger(code) ? code : 1;
        if (exitCode === 0 && _pendingReleaseCommit) {
            // A clean exit is the bot choosing to stop (e.g. a dead session,
            // whose policy is to exit so the supervisor restarts it fresh) —
            // not a broken release. Accept the release: otherwise restarts
            // would roll it back, blacklist its SHA and re-download it forever.
            saveCommit(_pendingReleaseCommit);
            if (_previousReleasePath) {
                try { fs.rmSync(_previousReleasePath, { recursive: true, force: true }); } catch (_) {}
            }
            clearFailedSha();
            _previousReleasePath = null;
            _previousReleaseCommit = null;
            _pendingReleaseCommit = null;
            _rollbackUsed = false;
            void ('[DAVE-X] Release accepted after clean exit');
        }
        if (_pendingReleaseCommit && rollbackRelease(`early exit code ${exitCode}`)) {
            setTimeout(main, 2000);
            return;
        }
        // Never stay down because the bot exited — not even on a clean code 0
        // (a dead session exits cleanly, and hosts with ON_FAILURE restart
        // policies would leave the bot dead until a manual redeploy). Restart
        // it like pm2 would; repeated fast crashes back off instead of looping.
        const uptimeMs = Date.now() - _lastStartTime;
        if (uptimeMs >= MIN_UPTIME_MS) _fastCrashStreak = 0;
        else _fastCrashStreak++;
        if (_fastCrashStreak >= MAX_FAST_CRASHES) {
            // Terminal trouble (a dead or malformed session, bad config) does
            // not heal by restarting — stop instead of spamming. Saving a new
            // SESSION_ID to .env, or restarting the service, starts it again.
            _botParked = true;
            console.error(`[DAVE-X] Bot crashed ${MAX_FAST_CRASHES} times in a row — stopping it. Fix the cause (usually the SESSION_ID) and restart the service, or save a new SESSION_ID to .env.`);
            return;
        }
        console.error(`[DAVE-X] Bot exited with code ${exitCode} — restarting in 10s`);
        setTimeout(main, 10_000);
    });
}

// ── Periodic update check ─────────────────────────────────────────────────────
// The launcher re-checks GitLab every UPDATE_CHECK_MS while it runs, so a
// new bot release is picked up without a service restart. A check that
// finds nothing — or cannot reach GitLab — changes nothing and logs
// nothing. A bot parked after a logout (exit 76) is never auto-updated:
// its session is dead and only a new SESSION_ID revives it. A bot parked
// after repeated crashes IS tried on a new release — the release may be
// the fix.
function scheduleUpdateCheck() {
    if (_updateTimer) clearTimeout(_updateTimer);
    _updateTimer = setTimeout(runUpdateCheck, UPDATE_CHECK_MS);
    _updateTimer.unref?.();
}

async function runUpdateCheck() {
    _updateTimer = null;
    try {
        if (_launcherStopping || _updateRestart || _pendingReleaseCommit) return;
        if (_botParked && _parkedByStop) return;
        const latestSha = await fetchLatestCommit();
        if (!latestSha) return;
        if (latestSha === getStoredCommit()) return;
        if (latestSha === getFailedSha()) return;
        console.log('[DAVE-X] Update available — switching to the latest version');
        await downloadBot();
        if (_pendingReleaseCommit !== latestSha) return; // download failed — keep running as-is
        if (_activeBotProcess) {
            _updateRestart = true;
            killBot('SIGTERM');
        } else if (_botParked) {
            _botParked = false;
            await startBot();
        }
    } catch (_) {
        // A failed check changes nothing; the next cycle tries again.
    } finally {
        scheduleUpdateCheck();
    }
}

// ── Health / status page ──────────────────────────────────────────────────────
// The launcher serves the status page, not the bot, so the page stays up
// and truthful even while the bot is stopped, parked or mid-restart. The
// bind is attempted a few seconds after the bot starts: older bot builds
// bind the port themselves, and if the port is taken the launcher simply
// stays out of the way and their page keeps serving. Newer builds skip
// their own page when LAUNCHER is set, leaving the port to the launcher.
// The page always answers 200 — a stopped bot must not make the host
// restart the whole service.
function startHealthServer() {
    if (_healthServer) return;
    const port = Number(process.env.PORT) || 5000;
    const server = http.createServer((req, res) => {
        const state = _launcherStopping ? 'stopping'
            : _botParked ? 'stopped'
            : _activeBotProcess ? 'running'
            : 'starting';
        if (req.url === '/health' || req.url === '/health.json') {
            const commit = getStoredCommit();
            res.writeHead(200, { 'Content-Type': 'application/json' });
            res.end(JSON.stringify({
                service: 'DAVE-X',
                status: state === 'running' ? 'online' : state,
                bot: state,
                release: commit ? commit.slice(0, 8) : null,
                uptimeSeconds: Math.round((Date.now() - _launcherStartedAt) / 1000),
            }));
            return;
        }
        if (req.url === '/') {
            res.writeHead(200, { 'Content-Type': 'text/html' });
            res.end(healthPageHtml(state));
            return;
        }
        res.writeHead(404, { 'Content-Type': 'application/json' });
        res.end(JSON.stringify({ error: 'not found' }));
    });
    server.on('error', () => {});
    server.listen(port, '0.0.0.0', () => { _healthServer = server; });
}

function healthPageHtml(state) {
    const commit = getStoredCommit();
    const uptimeMin = Math.floor((Date.now() - _launcherStartedAt) / 60e3);
    return '<!doctype html><html lang="en"><head><meta charset="utf-8">' +
        '<meta name="viewport" content="width=device-width, initial-scale=1">' +
        '<meta http-equiv="refresh" content="15"><title>DAVE-X</title></head>' +
        '<body style="font-family:system-ui,sans-serif;background:#0b0f14;color:#e6edf3;margin:0;padding:24px">' +
        '<h1 style="font-size:20px">DAVE-X</h1>' +
        '<p>Status: <strong>' + state + '</strong></p>' +
        '<p>Release: ' + (commit ? commit.slice(0, 8) : 'unknown') + '</p>' +
        '<p>Launcher uptime: ' + uptimeMin + ' min</p>' +
        '</body></html>';
}

// ── Entry point ───────────────────────────────────────────────────────────────
async function main() {
    try {
        loadEnvFile();
        ensureDirs();
        lockdown();
        startEnvWatcher();
        const _sessionId = (process.env.SESSION_ID || '').trim();
        const _hasSavedSession = fs.existsSync(path.join(SESSION_PATH, 'session.db')) || fs.existsSync(path.join(SESSION_PATH, 'creds.json'));
        const _headless = Boolean(process.env.DYNO || process.env.HEROKU || process.env.RENDER || process.env.RAILWAY_ENVIRONMENT || process.env.KOYEB_DEPLOYMENT_ID);
        if (!_hasSavedSession && ((_sessionId && !isUsableSessionId(_sessionId)) || (!_sessionId && _headless))) {
            parkNoValidSession();
            return;
        }
        await downloadBot();
        // The GitLab round trip worked, so the failure streak no longer applies.
        noteSuccess();
        await startBot();
        scheduleUpdateCheck();
        setTimeout(startHealthServer, 5e3);
    } catch (err) {
        scheduleRetry(`Fatal: ${err.message}`);
    }
}

process.on('SIGINT',  () => { _launcherStopping = true; killBot('SIGTERM'); setTimeout(() => process.exit(0), 9000); });
process.on('SIGTERM', () => { _launcherStopping = true; killBot('SIGTERM'); setTimeout(() => process.exit(0), 9000); });

main();