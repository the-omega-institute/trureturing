import { execFileSync, spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { once } from 'node:events';
import { createReadStream } from 'node:fs';
import { copyFile, lstat, mkdir, mkdtemp, open, readdir, readFile, rename, rm, stat, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { performance } from 'node:perf_hooks';
import { dirname, isAbsolute, join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { gunzipSync } from 'node:zlib';

const workspace = process.env.GITHUB_WORKSPACE;
process.chdir(workspace);

const stage = 'build/lean-cache/shards';
const operation = process.argv[2] || process.env.INPUT_OPERATION;
const targets = (process.env.INPUT_TARGETS || '').trim().split(/\s+/).filter(Boolean);
const targetsFile = process.env['INPUT_TARGETS-FILE'];
const actionPath = dirname(fileURLToPath(import.meta.url));
const cacheReadDenied = /cache read denied:/i;
const cacheReadDiagnosticPrefix = /^(?:Failed to restore: )?(?:Failed to GetCacheEntryDownloadURL: )?(?:(?:Received non-retryable error|Failed to make request after \d+ attempts): )?/i;
const cacheReadAuthResponse = /^(?:(?:HTTP(?:\/[\d.]+)? |Cache service responded with |Failed request: \()40[13]\b|401 Unauthorized\b|403 Forbidden\b)/i;

async function loadCacheClient() {
  const manifests = ['package.json', 'package-lock.json'];
  const hash = createHash('sha256').update([process.version, process.platform, process.arch].join('/'));
  for (const manifest of manifests) hash.update('\0').update(await readFile(join(actionPath, manifest)));
  const parent = join(process.env.RUNNER_TEMP, 'lean-actions-sdk');
  const install = join(parent, hash.digest('hex'));
  await mkdir(parent, { recursive: true });
  try {
    await stat(install);
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
    const temporary = await mkdtemp(join(parent, 'install-'));
    try {
      for (const file of manifests) await copyFile(join(actionPath, file), join(temporary, file));
      execFileSync('npm', ['ci', '--ignore-scripts', '--omit=dev', '--no-audit', '--no-fund'], {
        cwd: temporary, env: { PATH: process.env.PATH, HOME: process.env.HOME }, stdio: 'inherit', timeout: 120000,
      });
      // A completed installation becomes visible in a single rename. Other
      // processes can only observe an intact tree from the same package lock.
      try {
        await rename(temporary, install);
      } catch (error) {
        if (!['EEXIST', 'ENOTEMPTY'].includes(error.code)) throw error;
      }
    } finally {
      await rm(temporary, { recursive: true, force: true });
    }
  }
  const library = join(install, 'node_modules/@actions/cache/lib');
  const cache = await import(pathToFileURL(join(library, 'cache.js')).href);
  const utils = await import(pathToFileURL(join(library, 'internal/cacheUtils.js')).href);
  const compression = await utils.getCompressionMethod();
  return { cache, packageFile: join(install, 'node_modules/@actions/cache/package.json'),
    cacheVersion: path => utils.getCacheVersion([path], compression) };
}

async function digestFile(path) {
  const hash = createHash('sha256');
  for await (const chunk of createReadStream(path)) hash.update(chunk);
  return hash.digest('hex');
}

function requirePublisher(kind, allowCompilerChild = false) {
  const env = process.env;
  const workflow = kind === 'report' ? 'report-release-publish.yml' : 'cache-release-publish.yml';
  const events = ['schedule', 'workflow_dispatch'];
  if (kind === 'compiler') events.push('push');
  if (kind === 'report') events.push('workflow_run');
  const path = env.GITHUB_REPOSITORY + '/.github/workflows/';
  const worker = allowCompilerChild && kind === 'compiler' && env.GITHUB_EVENT_NAME === 'workflow_dispatch'
    && env.GITHUB_WORKFLOW_REF === path + 'ci-lean-generation-compile.yml@refs/heads/dev';
  if (!events.includes(env.GITHUB_EVENT_NAME)
      || env.GITHUB_REF !== 'refs/heads/dev' || env.GITHUB_REF_PROTECTED !== 'true'
      || env.STRATALINT_CACHE_WRITES !== 'true'
      || (!worker && env.GITHUB_WORKFLOW_REF !== path + workflow + '@refs/heads/dev')) {
    throw new Error('shared cache writes require the protected dev Release publisher');
  }
}

async function generationIndex(digest, file) {
  if (!/^[0-9a-f]{64}$/.test(digest) || !file) throw new Error('invalid generation index arguments');
  const put = operation === 'generation-put' || operation === 'compiler-receipts-put';
  if (put) {
    requirePublisher(operation === 'compiler-receipts-put' ? 'compiler' : undefined);
    if (await digestFile(file) !== digest) throw new Error('generation index digest mismatch');
  }
  // The Actions cache version includes the literal path. Every run and both
  // operations must use this workspace-relative name, regardless of caller.
  const path = 'build/lean-cache/generation/index.json';
  const key = 'lean-generation-v1-' + digest;
  const receipt = operation === 'compiler-receipts-put' || operation === 'compiler-assigned';
  const { cache, packageFile } = await loadCacheClient();
  const core = createRequire(packageFile)('@actions/core');
  await mkdir(dirname(path), { recursive: true });
  if (!put || resolve(file) !== resolve(path)) await rm(path, { force: true });
  let restored = await restoreCheckpoint(cache, core, path, key, receipt && !put);
  if (put && !restored) {
    if (resolve(file) !== resolve(path)) await copyFile(file, path);
    if (await digestFile(path) !== digest) throw new Error('generation index digest mismatch');
    // The SDK returns a positive entry ID after the service finalizes the upload.
    const finalized = id => Number.isSafeInteger(id) && id > 0;
    const saved = await checkpointRequest(core, () => cache.saveCache([path], key), finalized, { verifyReservation: true });
    if (receipt && finalized(saved)) return;
    await rm(path, { force: true });
    restored = await restoreCheckpoint(cache, core, path, key, receipt);
  }
  if (!restored) {
    if (!put) process.exitCode = 4;
    throw new Error('missing Actions generation index ' + digest);
  }
  if (await digestFile(path) !== digest) {
    if (!put) process.exitCode = 5;
    throw new Error('corrupt Actions generation index ' + digest);
  }
  if (!put && resolve(file) !== resolve(path)) await copyFile(path, file);
}

async function moduleCacheEntry(key, digest, file) {
  const put = operation === 'module-put';
  const env = process.env;
  const hostOverlay = key === 'omega-overlay-' + digest &&
    env.GITHUB_EVENT_NAME === 'push' && env.GITHUB_REF === 'refs/heads/dev' &&
    env.GITHUB_REF_PROTECTED === 'true' &&
    env.GITHUB_WORKFLOW_REF === env.GITHUB_REPOSITORY + '/.github/workflows/ci-current.yml@refs/heads/dev';
  const runUnit = /^[1-9][0-9]*$/.test(env.GITHUB_RUN_ID) && /^[0-9a-f]{40}$/.test(env.GITHUB_SHA) &&
    key === `omega-run-${env.GITHUB_RUN_ID}-${env.GITHUB_SHA}-${digest}` &&
    ['push', 'pull_request'].includes(env.GITHUB_EVENT_NAME) &&
    env.GITHUB_WORKFLOW_REF === env.GITHUB_REPOSITORY + '/.github/workflows/ci-current.yml@' + env.GITHUB_REF;
  if (put && !hostOverlay && !runUnit) requirePublisher(key?.endsWith('-report') ? 'report' : 'compiler', true);
  if (!key || key.length > 512 || /[,\r\n]/.test(key) || !/^[0-9a-f]{64}$/.test(digest) || !file) {
    throw new Error('invalid module cache address');
  }
  // The user-visible key stays stable. The Actions SDK binds the content-specific
  // relative path into its cache version so two revisions of a shard can coexist.
  const path = join('build/lean-cache/modules', digest, 'payload');
  const { cache, packageFile, cacheVersion } = await loadCacheClient();
  const started = performance.now();
  let result = 'read-error';
  const core = createRequire(packageFile)('@actions/core');
  await mkdir(dirname(path), { recursive: true });
  try {
    if (put && await checkpointRequest(core,
      () => cache.restoreCache([path], key, [], { lookupOnly: true }), matched => matched === key) !== key) {
      if (await digestFile(file) !== digest) throw new Error('module cache upload checksum mismatch');
      await copyFile(file, path);
      const finalized = id => Number.isSafeInteger(id) && id > 0;
      const saved = await checkpointRequest(core, () => cache.saveCache([path], key), finalized, { preserveFailedReceipt: true });
      if ((hostOverlay || runUnit) && finalized(saved)) return;
    }
    await rm(path, { force: true });
    if (!await restoreCheckpoint(cache, core, path, key, put)) {
      result = 'miss';
      process.exitCode = 4;
      throw new Error('module cache entry unavailable');
    }
    if (await digestFile(path) !== digest) {
      result = 'checksum-mismatch';
      process.exitCode = 5;
      throw new Error('module cache entry checksum mismatch');
    }
    if (!put) {
      result = 'copy-error';
      await copyFile(path, file);
      result = 'verified';
    }
  } catch (error) {
    // Classify the SDK diagnostic without exporting its message or the service URL.
    if (!put && result === 'read-error' && /Cache Service Url not found/i.test(error?.message)) {
      result = 'no-service-url';
    }
    throw error;
  } finally {
    await rm(path, { force: true });
    if (!put && env.LEAN_MODULE_READ_TRACE === '1') {
      console.error('MODULE_CACHE_READ ' + JSON.stringify({
        key, version: cacheVersion(path), digest, result, delivered: result === 'verified',
        ms: Math.round(performance.now() - started),
      }));
    }
  }
}

// The SDK logs throttling and returns the same sentinel as a cache miss or
// a lost reservation. Respect the reported reset before retrying the operation.
async function checkpointRequest(core, request, succeeded,
    { verifyReservation = false, preserveFailedReceipt = false, retryBudget = 75000, catalogRestore } = {}) {
  const { warning, error } = core;
  const deadline = performance.now() + retryBudget;
  const emptyRestoreDiagnostic = 'Failed to restore: ';
  let attempts = 0;
  let retriedEmptyRestore = false;
  for (;;) {
    let retrySeconds;
    let failure;
    let terminalFailure;
    let readDenial;
    let emptyRestoreLogs = 0;
    const diagnose = (detail, message = detail, statusCode) => {
      if (catalogRestore) {
        // The SDK may log a permission denial and return the miss sentinel.
        const authStatus = statusCode === 401 || statusCode === 403;
        if (authStatus || cacheReadDenied.test(message) ||
            cacheReadAuthResponse.test(message.replace(cacheReadDiagnosticPrefix, ''))) {
          readDenial ??= authStatus ? `HTTP ${statusCode}: ${message}` : message;
          return;
        }
      }
      const reset = /rate limit will reset in (\d+) seconds?/i.exec(detail);
      if (reset) retrySeconds = Number(reset[1]);
      else if (/rate limited|too many requests|\b429\b/i.test(detail)) retrySeconds ??= 2;
      else if (/The server is busy|\b(?:502|503|504|ECONNRESET|ETIMEDOUT|EAI_AGAIN)\b/i.test(detail)) retrySeconds ??= 1;
      else terminalFailure = detail;
      failure = detail;
    };
    const capture = log => (message, ...args) => {
      const detail = String(message);
      if (catalogRestore && detail === emptyRestoreDiagnostic) emptyRestoreLogs++;
      else diagnose(detail);
      log(message, ...args);
    };
    core.warning = capture(warning);
    core.error = capture(error);
    let result;
    let rejected = false;
    try {
      result = await request();
    } catch (error) {
      rejected = true;
      const message = String(error?.message ?? error);
      diagnose([error?.statusCode, error?.code, message].join(' '), message, error?.statusCode);
      if (readDenial === undefined && retrySeconds === undefined && !emptyRestoreLogs && !retriedEmptyRestore) throw error;
    } finally {
      core.warning = warning;
      core.error = error;
    }
    if (readDenial !== undefined) throw new Error(catalogRestore + ': ' + readDenial);
    if (emptyRestoreLogs > 0) {
      // The SDK can swallow a restore exception with an empty message.
      const ms = 250 + Math.random() * 250;
      if (!retriedEmptyRestore && emptyRestoreLogs === 1 && failure === undefined &&
          !rejected && result === undefined && performance.now() + ms < deadline) {
        retriedEmptyRestore = true;
        console.log('Retrying ' + catalogRestore + ' after an empty Actions Cache restore diagnostic');
        await delay(ms);
        continue;
      }
      throw new Error(catalogRestore + ': ' + (terminalFailure ?? failure ?? emptyRestoreDiagnostic));
    }
    if (succeeded(result)) return result;
    if (retriedEmptyRestore && (terminalFailure !== undefined ||
        (result === undefined && retrySeconds === undefined))) {
      throw new Error(catalogRestore + ': ' + (terminalFailure ?? 'cache miss after an empty restore diagnostic'));
    }
    const canRestore = preserveFailedReceipt && !rejected;
    if (retrySeconds === undefined) {
      const reservationRace = verifyReservation && /already exists|another job may be (?:creating|finalizing)|already reserv/i.test(failure);
      if (failure && !canRestore && !reservationRace) {
        throw new Error(failure);
      }
      return result;
    }
    const ms = 1000 * Math.max(retrySeconds, Math.min(16, 2 ** attempts)) + Math.random() * 2000;
    if (performance.now() + ms >= deadline) {
      if (canRestore) return result;
      throw new Error(failure);
    }
    console.log('Retrying Actions Cache request in ' + Math.ceil(ms / 1000) + 's');
    await delay(ms);
    attempts++;
  }
}

async function restoreCheckpoint(cache, core, path, key, waitForPublication = false,
    { recoverCompiler = false, catalogRestore } = {}) {
  const prefix = key + '-retry-';
  const restoreKeys = recoverCompiler ? [prefix] : [];
  const matchesKey = candidate => candidate === key || (recoverCompiler && typeof candidate === 'string' &&
    candidate.startsWith(prefix) && /^[0-9a-f]{16}$/.test(candidate.slice(prefix.length)));
  // A successful upload or competing reservation can take time to become readable.
  for (const ms of waitForPublication ? [0, 1000, 2000, 4000, 8000, 16000] : [0]) {
    if (ms) await delay(ms);
    const matched = await checkpointRequest(core, async () => {
      if (catalogRestore) await rm(path, { force: true });
      return cache.restoreCache([path], key, restoreKeys);
    }, matchesKey, { catalogRestore });
    if (matchesKey(matched)) return true;
    if (matched !== undefined) throw new Error('unexpected Actions cache key ' + matched);
  }
  return false;
}

async function compilerEntries(prefix) {
  const repo = process.env.GITHUB_REPOSITORY;
  const ref = 'refs/heads/dev';
  const entries = [];
  for (let page = 1; ; page++) {
    const params = new URLSearchParams({ sort: 'created_at', direction: 'asc', ref,
      per_page: '100', key: prefix, page: String(page) });
    const endpoint = 'repos/' + repo + '/actions/caches?' + params;
    for (let attempt = 0; ; attempt++) {
      let response;
      try {
        response = execFileSync('gh', ['api', '--include', endpoint], { encoding: 'utf8', timeout: 120000,
          maxBuffer: 16 * 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe'] });
      } catch (error) {
        const header = String(error.stdout || '').split(/\r?\n\r?\n/, 1)[0];
        const limited = /HTTP 429|rate limit/i.test(String(error.stderr)) ||
          /^(?:retry-after:|x-ratelimit-remaining:\s*0\s*$)/im.test(header) && /HTTP 403/.test(String(error.stderr));
        if (!limited || attempt >= 3) throw error;
        const after = /^retry-after:\s*(\d+)\s*$/im.exec(header);
        const reset = /^x-ratelimit-reset:\s*(\d+)\s*$/im.exec(header);
        let seconds = after ? Number(after[1]) : 60 * 2 ** attempt;
        if (reset && /^x-ratelimit-remaining:\s*0\s*$/im.test(header)) {
          seconds = Math.max(seconds, Number(reset[1]) - Math.floor(Date.now() / 1000) + 1);
        }
        console.log(`Compiler inventory page ${page} rate limited. Retrying in ${seconds}s.`);
        await delay(Math.max(seconds, 1) * 1000);
        continue;
      }
      const boundary = /\r?\n\r?\n/.exec(response);
      if (!boundary) throw new Error('missing compiler inventory response headers');
      const rows = JSON.parse(response.slice(boundary.index + boundary[0].length)).actions_caches;
      if (!Array.isArray(rows)) throw new Error('invalid compiler inventory page');
      entries.push(...rows.filter(row => row.ref === ref));
      if (rows.length < 100) return entries;
      break;
    }
  }
}

async function compilerLookupInDev() {
  const path = process.env.GITHUB_EVENT_PATH;
  if (!path) return false;
  const event = JSON.parse(await readFile(path, 'utf8'));
  return event.repository?.default_branch === 'dev';
}

async function compilerCheckpoint(kind, ...args) {
  requirePublisher('compiler', kind === 'unit');
  if (!['unit', 'catalog'].includes(kind)) throw new Error('invalid compiler checkpoint kind');
  const prefix = 'lean-compiler-' + kind + '-v1-';
  // Every runner must use the same literal path to derive the SDK cache version.
  const path = join(stage, 'compiler-checkpoints', kind);
  const { cache, cacheVersion, packageFile } = await loadCacheClient();
  if (operation === 'compiler-cache-lookup') {
    const [id, output] = args;
    if (kind !== 'unit' || args.length !== 2 || !/^[0-9a-f]{64}$/.test(id) || !isAbsolute(output)) {
      throw new Error('invalid compiler checkpoint lookup');
    }
    // An SDK lookup can also see the default branch. Only probe when both scopes are protected dev.
    if (!await compilerLookupInDev()) {
      process.exitCode = 4;
      return;
    }
    const address = prefix + id + '-';
    const core = createRequire(packageFile)('@actions/core');
    const matched = await checkpointRequest(core, () =>
      cache.restoreCache([path], address, [address], { lookupOnly: true }), key => typeof key === 'string',
    { retryBudget: 0 });
    if (matched === undefined) {
      process.exitCode = 4;
      return;
    }
    const entry = matched.startsWith(address) && /^([0-9a-f]{64})-([1-9][0-9]*)(?:-retry-[0-9a-f]{16})?$/.exec(matched.slice(address.length));
    if (!entry || !Number.isSafeInteger(Number(entry[2]))) throw new Error('unexpected compiler checkpoint address');
    await writeFile(output, JSON.stringify({ sha256: entry[1], bytes: Number(entry[2]) }));
    return;
  }
  if (operation === 'compiler-cache-list') {
    const [output] = args;
    if (args.length !== 1 || !output) throw new Error('expected a compiler inventory destination');
    const version = cacheVersion(path);
    const rows = [];
    for (const entry of await compilerEntries(prefix)) {
      if (entry.version !== version || !entry.key.startsWith(prefix)) continue;
      const match = /^([0-9a-f]{64})-([0-9a-f]{64})-([1-9][0-9]*)(?:-retry-[0-9a-f]{16})?$/.exec(entry.key.slice(prefix.length));
      if (!match || !Number.isSafeInteger(Number(match[3]))) continue;
      const [, id, sha256, bytes] = match;
      if (kind === 'catalog' && id !== sha256) continue;
      rows.push({ id, sha256, bytes: Number(bytes) });
    }
    await writeFile(output, JSON.stringify(rows));
    return;
  }
  const [id, sha256, bytes, file] = args;
  if (args.length !== 4 || !isAbsolute(file) || !/^[0-9a-f]{64}$/.test(id) || !/^[0-9a-f]{64}$/.test(sha256)
      || !/^[1-9][0-9]*$/.test(bytes) || !Number.isSafeInteger(Number(bytes))
      || (kind === 'catalog' && id !== sha256)) {
    throw new Error('invalid compiler checkpoint address');
  }
  const key = prefix + id + '-' + sha256 + '-' + bytes;
  const verify = async candidate => {
    if ((await stat(candidate)).size !== Number(bytes) || await digestFile(candidate) !== sha256) {
      throw new Error('compiler checkpoint checksum or length mismatch');
    }
  };
  const core = createRequire(packageFile)('@actions/core');
  const put = operation === 'compiler-cache-put';
  const catalogRestore = kind === 'catalog'
    ? (put ? 'compiler-cache-put catalog readback' : 'compiler-cache-get catalog restore')
    : undefined;
  // Concurrent operations in a single runner must not extract over one another.
  const temporary = await mkdtemp(join(process.env.RUNNER_TEMP, 'compiler-checkpoint-'));
  try {
    process.env.GITHUB_WORKSPACE = temporary;
    process.chdir(temporary);
    await mkdir(dirname(path), { recursive: true });
    if (put) {
      await copyFile(file, path);
      await verify(path);
      if (await checkpointRequest(core, () => cache.saveCache([path], key), id => id > 0, { verifyReservation: true }) > 0) return;
      await rm(path, { force: true });
      if (await restoreCheckpoint(cache, core, path, key, true, { recoverCompiler: true, catalogRestore })) {
        await verify(path);
        return;
      }
      // A reservation can survive an interrupted upload. Keep the verified content
      // address and give this upload its own reservation within that address.
      const retryKey = key + '-retry-' + randomBytes(8).toString('hex');
      await copyFile(file, path);
      await verify(path);
      console.log('Retrying compiler checkpoint under ' + retryKey);
      await checkpointRequest(core, () => cache.saveCache([path], retryKey), id => id > 0, { verifyReservation: true });
      await rm(path, { force: true });
      if (await restoreCheckpoint(cache, core, path, retryKey, true, { catalogRestore })) {
        await verify(path);
        return;
      }
      throw new Error('Actions Cache did not publish compiler checkpoint ' + key);
    }
    if (!await restoreCheckpoint(cache, core, path, key, false, { recoverCompiler: true, catalogRestore })) {
      process.exitCode = 4;
      throw new Error('Actions compiler checkpoint unavailable: ' + key);
    }
    await verify(path);
    await copyFile(path, file);
  } finally {
    process.chdir(workspace);
    process.env.GITHUB_WORKSPACE = workspace;
    await rm(temporary, { recursive: true, force: true });
  }
}

// Actions owns transport. The compiler publisher selects the local job and its receipts.
async function matrixAssignment(env, planPath, receiptPath) {
  const bundlePath = join(env.RUNNER_TEMP, 'compiler-bundle.json');
  if (!env.COMPILER_BUNDLE) throw new Error('missing compiler matrix bundle');
  if (env.COMPILER_BUNDLE.startsWith('sha256:')) {
    await generationIndex(env.COMPILER_BUNDLE.slice(7), bundlePath);
  } else {
    const data = gunzipSync(Buffer.from(env.COMPILER_BUNDLE, 'base64'), { maxOutputLength: 64 * 1024 * 1024 });
    await writeFile(bundlePath, data);
  }
  const root = process.cwd();
  const profile = join(root, 'Meta/compiler-matrix');
  const selected = execFileSync('mise', ['-C', profile, 'exec', 'http:trureturing-compiler-cache',
    '--', '/usr/bin/env', '-C', root, 'trureturing-compiler-publication', 'select-compiler-matrix',
    planPath, bundlePath, receiptPath], {
    env: { ...env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml', MISE_CEILING_PATHS: dirname(profile),
      MISE_TRUSTED_CONFIG_PATHS: join(profile, 'mise.toml') },
    stdio: ['ignore', 'pipe', 'inherit'], maxBuffer: 64 * 1024 * 1024,
  });
  return JSON.parse(selected);
}

async function runCompilerDispatch() {
  const assigned = operation === 'compiler-assigned';
  requirePublisher('compiler', assigned);
  const temp = process.env.RUNNER_TEMP;
  const plan = join(temp, 'module-plan.json');
  const resume = join(temp, 'compiler-resume');
  const env = { ...process.env, LEAN_MODULE_ACTIONS_CACHE: '1' };
  const run = (script, ...args) => execFileSync('python3', ['-B', script, ...args], { env, stdio: 'inherit' });
  if (!assigned) {
    const controller = '.github/scripts/compiler-release-coordinator.py';
    if (operation === 'compiler-coordinate-prepare') {
      run(controller, '--prepare-only', '--plan', plan, '--directory', resume);
      const producer = join(temp, 'compiler-producer');
      if ((await readdir(temp)).includes('compiler-producer')) {
        const destination = join(resume, 'compiler-producer');
        await rename(producer, destination);
        await writeFile(join(destination, 'parent-attempt'), env.GITHUB_RUN_ATTEMPT + '\n');
      }
    } else {
      const args = ['--plan', join(resume, 'module-plan.json'), '--pending', join(resume, 'pending.json')];
      if (env.COMPILER_DISPATCH_MATRICES === 'true') args.push('--matrix');
      for (const [name, flag] of [['COMPILER_MAX_ACTIVE', '--max-active'],
        ['COMPILER_UNITS_PER_BATCH', '--units-per-batch'], ['COMPILER_SHARDS_PER_BATCH', '--shards-per-batch']]) {
        if (env[name]) args.push(flag, env[name]);
      }
      run(controller, ...args);
    }
    return;
  }
  if (env.GITHUB_EVENT_NAME !== 'workflow_dispatch' ||
      env.GITHUB_WORKFLOW_REF !== env.GITHUB_REPOSITORY + '/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev') {
    throw new Error('compiler assignment requires the protected child workflow');
  }
  const receipts = join(temp, 'compiler-receipts.json');
  const matrix = env.COMPILER_PHASE === 'matrix';
  const { phase, assignment: assignments } = matrix ? await matrixAssignment(env, plan, receipts)
    : { phase: env.COMPILER_PHASE, assignment: JSON.parse(env.COMPILER_ASSIGNMENT) };
  const units = phase === 'units';
  if ((!units && phase !== 'shards') || !Array.isArray(assignments) || !assignments.length ||
      new Set(assignments).size !== assignments.length || !assignments.every(value => units
        ? typeof value === 'string' && /^[0-9a-f]{64}$/.test(value)
        : Number.isSafeInteger(value) && value >= 0)) throw new Error('invalid compiler assignment');
  const directory = join(temp, 'compiler-result');
  await mkdir(directory, { recursive: true });
  const result = join(directory, 'result.json');
  if (env.COMPILER_RECEIPT_DIGEST && env.COMPILER_RECEIPTS) throw new Error('multiple compiler receipt inputs');
  if (env.COMPILER_RECEIPT_DIGEST) {
    await generationIndex(env.COMPILER_RECEIPT_DIGEST, receipts);
  } else if (env.COMPILER_RECEIPTS) {
    // The verified parent supplies the prerequisite addresses already checked against its plan.
    const decoded = gunzipSync(Buffer.from(env.COMPILER_RECEIPTS, 'base64'), { maxOutputLength: 64 * 1024 * 1024 });
    await writeFile(receipts, decoded);
  } else if (!matrix) {
    const root = process.cwd();
    const profile = join(root, 'Meta/module-plan');
    const data = execFileSync('mise', ['-C', profile, 'exec', 'http:trureturing-compiler-cache',
      '--', '/usr/bin/env', '-C', root, 'trureturing-compiler-publication', 'compiler-receipts', plan], {
      env: { ...env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml', MISE_CEILING_PATHS: dirname(profile),
        MISE_TRUSTED_CONFIG_PATHS: join(profile, 'mise.toml') },
      stdio: ['ignore', 'pipe', 'inherit'], maxBuffer: 64 * 1024 * 1024,
    });
    await writeFile(receipts, data);
  }
  const assignment = join(temp, 'compiler-assignment.json');
  await writeFile(assignment, JSON.stringify(assignments));
  if (units) {
    env.LEAN_COMPILER_UNIT_LOOKUP = await compilerLookupInDev() ? '1' : '0';
    const root = process.cwd();
    execFileSync('mise', ['-C', 'Meta/compiler-assigned-units', 'exec', 'http:trureturing-compiled-judge-runtime',
      '--', '/usr/bin/env', '-C', root, 'trureturing-compiled-judge-runtime', '--host-root', root,
      'compiler-units', plan, assignment, receipts, result], { env, stdio: 'inherit' });
  } else {
    const root = process.cwd();
    const profile = join(root, 'Meta/compiler-shard-worker');
    execFileSync('mise', ['-C', profile, 'exec', 'http:trureturing-compiler-cache',
      '--', '/usr/bin/env', '-C', root, 'trureturing-compiler-publication',
      'run-compiler-shard-batch', plan, assignment, receipts, result], {
      env: { ...env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml', MISE_CEILING_PATHS: dirname(profile),
        MISE_TRUSTED_CONFIG_PATHS: join(profile, 'mise.toml') },
      stdio: 'inherit',
    });
  }
}

function planPublisher(kind) {
  const profile = join(workspace, 'release-workflow/Meta', kind === 'report' ? 'module-report-plan' : 'module-plan');
  const tool = execFileSync('mise', ['-q', '-C', profile, 'which', '--tool',
    'http:trureturing-compiler-cache', 'trureturing-compiler-publication'], {
    encoding: 'utf8', env: { ...process.env, MISE_CEILING_PATHS: dirname(profile) },
  }).trim();
  if (!isAbsolute(tool)) throw new Error('missing controller publication planner');
  return tool;
}

async function replayCompilerPlan(tool, plan) {
  let data;
  try {
    data = execFileSync(tool, ['replay-compiler-plan'], {
      env: { ...process.env, INPUT_KIND: 'compiler' },
      stdio: ['ignore', 'pipe', 'inherit'], maxBuffer: 128 * 1024 * 1024,
    });
  } catch (error) {
    if (error.status === 3) return false;
    throw error;
  }
  const saved = JSON.parse(data);
  let end = data.length;
  while (end && (data[end - 1] === 10 || data[end - 1] === 13)) end--;
  await writeFile(plan + '.partial', Buffer.concat([data.subarray(0, end), Buffer.from('\n')]));
  await rename(plan + '.partial', plan);
  console.log(JSON.stringify({ shards: Object.keys(saved.shards).length, lanes: saved.lanes.length }));
  return true;
}

async function runModuleCache() {
  const temp = process.env.RUNNER_TEMP;
  const plan = join(temp, 'module-plan.json');
  const tool = 'tools/scripts/worktree/lean_module_cache.py';
  const kind = process.env.INPUT_KIND || '';
  if (kind && !['compiler', 'report'].includes(kind)) throw new Error('invalid publication kind');
  let args;
  if (operation === 'restore-published') {
    if (targetsFile && !(await readFile(targetsFile, 'utf8')).trim()) return;
    args = ['restore'];
    if (kind) args.push('--kind', kind);
    if (process.env.INPUT_STAGED === 'true') args.push('--staged');
    if (process.env.INPUT_VERSION) args.push('--version', process.env.INPUT_VERSION);
    const job = process.env.GITHUB_JOB;
    // Omega batches share the planner's published compiler version.
    if (process.env['INPUT_LAKE-SEED'] === 'true' && process.env.GITHUB_EVENT_NAME === 'pull_request'
        && ['current', 'omega-batch'].includes(job) && kind !== 'report'
        && (!process.env.INPUT_VERSION || (job === 'omega-batch' && !kind)) && process.env.INPUT_STAGED !== 'true') {
      args.push('--lake-seed');
    }
    if (job === 'omega-batch' && !kind && targetsFile && process.env.INPUT_VERSION
        && process.env.INPUT_STAGED !== 'true') {
      // Both report selection and compiler keys read the Inspector workspace before restoration.
      const issuer = await lstat(join(workspace, 'Meta/tools-release.json')).catch(error => {
        if (error.code !== 'ENOENT') throw error;
      });
      if (issuer && !issuer.isFile()) throw new Error('Invalid tools release pin');
      const checkpoint = join(workspace, 'Meta/checkpoint-workspace');
      if (!(await lstat(join(checkpoint, 'mise.toml'))).isFile()) throw new Error('Invalid checkpoint workspace pin');
      execFileSync('mise', ['-C', checkpoint, 'exec', 'http:trureturing-compiled-judge-runtime',
        '--', 'trureturing-compiled-judge-runtime', '--host-root', workspace, 'register-workspace'], {
        env: { ...process.env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml', MISE_CEILING_PATHS: dirname(checkpoint),
          MISE_TRUSTED_CONFIG_PATHS: checkpoint + ':' + join(workspace, '.config/mise/conf.d'), MISE_ACTIVATE_AGGRESSIVE: '1' },
        stdio: 'inherit',
      });
      const profile = join(workspace, 'Meta/omega-published-restore');
      const restore = ['restore-published-compiler', process.env.INPUT_VERSION, targetsFile];
      if (args.includes('--lake-seed')) restore.push('--lake-seed');
      return execFileSync('mise', ['-C', profile, 'exec', 'http:trureturing-compiler-cache',
        'http:trureturing-compiled-judge-runtime', '--', '/usr/bin/env', '-C', workspace,
        'trureturing-compiler-publication', ...restore, '--reports', 'trureturing-compiled-judge-runtime'], {
        env: { ...process.env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml', MISE_CEILING_PATHS: dirname(profile),
          MISE_TRUSTED_CONFIG_PATHS: join(profile, 'mise.toml') },
        stdio: 'inherit',
      });
    }
    if (targetsFile) args.push('--targets-file', targetsFile);
    else if (targets.length) args.push('--targets', ...targets);
  } else if (operation === 'module-plan') {
    const publisher = planPublisher(kind);
    if (kind === 'report' && process.env.LEAN_REPORT_PLAN_CHECKOUT === 'true') {
      return execFileSync(publisher, ['plan-report-checkout'], {
        stdio: 'inherit', env: { ...process.env, LEAN_MODULE_ACTIONS_CACHE: '1' },
      });
    }
    const request = execFileSync(publisher, ['module-request', operation], {
      encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit'],
    });
    const planned = JSON.parse(request);
    args = planned.args;
    if (!Array.isArray(args) || args[0] !== 'plan') throw new Error('invalid module plan request');
    if (kind !== 'report') {
      if (await replayCompilerPlan(publisher, plan)) return;
      if (planned.checkout === true) {
        return execFileSync(publisher, ['plan-compiler-checkout'], {
          stdio: 'inherit', env: { ...process.env, INPUT_KIND: 'compiler', LEAN_MODULE_ACTIONS_CACHE: '1' },
        });
      }
    }
  } else {
    requirePublisher(kind || 'compiler');
    const profile = resolve(actionPath, '../../../Meta/module-stage');
    const output = join(temp, 'module-index.json');
    const pending = await open(output + '.partial', 'w');
    try {
      execFileSync('mise', ['-q', '-C', profile, 'exec', 'http:trureturing-compiler-cache',
        '--', '/usr/bin/env', '-C', workspace, 'trureturing-compiler-publication', 'stage-module-index', plan], {
        stdio: ['ignore', pending.fd, 'inherit'], env: { ...process.env, LEAN_MODULE_ACTIONS_CACHE: '1' },
      });
    } finally {
      await pending.close();
    }
    return rename(output + '.partial', output);
  }
  try {
    execFileSync('python3', ['-B', tool, ...args], {
      stdio: 'inherit', env: { ...process.env, LEAN_MODULE_ACTIONS_CACHE: '1' },
    });
  } catch (error) {
    if (operation !== 'restore-published' || error.status !== 3 || process.env.INPUT_VERSION) throw error;
    console.log('No published module cache yet. Continuing with the local Lean build.');
  }
}

async function main() {
  if (operation === 'omega-unit-worker') {
    // Keep the cache runtime within the registered consumer action's process tree.
    const inputs = ['PLAN', 'ASSIGNMENT', 'RECEIPTS', 'RESULT'].map(name => {
      const value = process.env['OMEGA_UNIT_' + name];
      if (!value) throw new Error('missing Omega unit worker input ' + name);
      return value;
    });
    const command = ['-B', 'src/D5Checks/unit_worker.py', '--ci', ...inputs];
    const child = spawn('bash', ['.github/actions/lean-compile-layer/measure.sh', '--compile', 'python3', ...command],
      { cwd: workspace, stdio: 'inherit' });
    const [code, signal] = await once(child, 'exit');
    if (signal) process.kill(process.pid, signal);
    else process.exitCode = code;
    return;
  }
  if (['compiler-coordinate-prepare', 'compiler-coordinate', 'compiler-assigned'].includes(operation)) return runCompilerDispatch();
  if (operation === 'module-promote') {
    const profile = resolve(actionPath, '../../../Meta/module-promotion');
    const publisher = ['-q', '-C', profile, 'exec', 'http:trureturing-compiler-cache', '--',
      '/usr/bin/env', '-C', workspace, 'trureturing-compiler-publication'];
    const compiler = process.env.INPUT_KIND === 'compiler';
    const result = execFileSync('mise', [...publisher, 'promote-module-index',
      process.env.INPUT_KIND, process.env.INPUT_VERSION], { stdio: compiler ? ['inherit', 'pipe', 'inherit'] : 'inherit' });
    if (compiler) {
      execFileSync('mise', [...publisher, 'module-result', operation, '0'], {
        input: result, stdio: ['pipe', 'inherit', 'inherit'],
      });
    }
    return;
  }
  if (['module-plan', 'module-stage', 'restore-published'].includes(operation)) return runModuleCache();
  if (['compiler-cache-list', 'compiler-cache-lookup', 'compiler-cache-put', 'compiler-cache-get'].includes(operation)) {
    return compilerCheckpoint(...process.argv.slice(3));
  }
  if (operation === 'module-get' || operation === 'module-put') return moduleCacheEntry(...process.argv.slice(3));
  if (['generation-get', 'generation-put', 'compiler-receipts-put'].includes(operation)) {
    return generationIndex(process.argv[3], process.argv[4]);
  }
  throw new Error('invalid Actions shard operation');
}

try {
  await main();
} catch (error) {
  process.exitCode ||= 1;
  console.error('LEAN_ACTIONS_SHARDS ' + error.message);
}
