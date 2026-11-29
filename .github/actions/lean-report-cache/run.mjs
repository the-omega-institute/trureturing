import {createHash} from 'node:crypto';
import {createReadStream, createWriteStream} from 'node:fs';
import {mkdir, mkdtemp, readFile, rename, rm, stat, writeFile} from 'node:fs/promises';
import {dirname, join, resolve} from 'node:path';
import {spawn} from 'node:child_process';
import {Transform} from 'node:stream';
import {createZstdDecompress} from 'node:zlib';
import {pipeline} from 'node:stream/promises';
import {fileURLToPath} from 'node:url';

const prefix = 'lean-report-facet-v1-';
const version = createHash('sha256').update('lean-report-facet-v1/raw-singleton-tar.gz').digest('hex');
const address = /^lean-report-facet-v1-([a-f0-9]{64})-([a-f0-9]{64})-([1-9]\d*)-([a-f0-9]{40})$/;
const repo = 'the-omega-institute/trureturing';
const script = fileURLToPath(import.meta.url);

function requirePublisher(env) {
  if (env.GITHUB_REPOSITORY !== repo || env.GITHUB_REF !== 'refs/heads/dev' ||
      env.GITHUB_REF_PROTECTED !== 'true' || env.STRATALINT_CACHE_WRITES !== 'true' ||
      env.GITHUB_WORKFLOW_REF !== repo + '/.github/workflows/report-release-publish.yml@refs/heads/dev' ||
      !['workflow_run', 'schedule', 'workflow_dispatch'].includes(env.GITHUB_EVENT_NAME)) {
    throw Error('Report cache writes require the protected report publisher');
  }
}

const transientStatuses = new Set([429, 500, 502, 503, 504]);

function retryAfter(response, attempt) {
  const value = response.headers.get('retry-after');
  const seconds = value === null ? NaN : Number(value);
  if (Number.isFinite(seconds)) return Math.min(60_000, Math.max(0, seconds * 1000) + Math.floor(Math.random() * 250));
  const date = value === null ? NaN : Date.parse(value);
  if (Number.isFinite(date)) return Math.min(60_000, Math.max(0, date - Date.now()) + Math.floor(Math.random() * 250));
  return Math.min(60_000, 1_000 * 2 ** attempt) + Math.floor(Math.random() * 250);
}

function sleep(milliseconds) {
  return new Promise(resolve => setTimeout(resolve, milliseconds));
}

async function checkedFetch(url, options = {}) {
  // A streamed upload body cannot be replayed. Its caller retries the complete
  // row and creates a fresh stream for every attempt.
  const replayable = options.body === undefined || typeof options.body === 'string';
  const attempts = options.retry === false || !replayable ? 1 : 5;
  for (let attempt = 0; ; attempt++) {
    const response = await fetch(url, {...options, signal: AbortSignal.timeout(45000)});
    if (response.ok) return response;
    const status = response.status;
    const retry = attempt + 1 < attempts && transientStatuses.has(status);
    if (!retry) {
      await response.body?.cancel().catch(() => {});
      const error = Error('cache request returned HTTP ' + status);
      error.status = status;
      error.retryAfter = retryAfter(response, attempt);
      throw error;
    }
    const delay = retryAfter(response, attempt);
    await response.body?.cancel().catch(() => {});
    await sleep(delay);
  }
}

function httpsUrl(value) {
  const url = new URL(value);
  if (url.protocol !== 'https:' || url.username || url.password) throw Error('Invalid cache transport URL');
  return url;
}

async function rpc(method, args) {
  const path = '/twirp/github.actions.results.api.v1.CacheService/' + method;
  const url = new URL(path, httpsUrl(process.env.ACTIONS_RESULTS_URL));
  const response = await checkedFetch(url, {
    method: 'POST', redirect: 'error', body: JSON.stringify(args),
    headers: {Authorization: 'Bearer ' + process.env.ACTIONS_RUNTIME_TOKEN, 'Content-Type': 'application/json'}
  });
  return response.json();
}

async function lookup(key, partial = false, cacheVersion = version) {
  const args = {key, version: cacheVersion};
  if (partial) args.restore_keys = [key];
  const reply = await rpc('GetCacheEntryDownloadURL', args);
  if (!reply.ok) return null;
  return {key: reply.matched_key ?? reply.matchedKey, url: reply.signed_download_url ?? reply.signedDownloadUrl};
}

async function mapEntries(items, fn, limit = 4) {
  const queue = items.values();
  await Promise.all(Array.from({length: Math.min(limit, items.length)}, async () => {
    for (const item of queue) await fn(item);
  }));
}

async function retryTransient(operation) {
  for (let attempt = 0; ; attempt++) {
    try {
      return await operation();
    } catch (error) {
      if (attempt >= 4 || !transientStatuses.has(error.status)) throw error;
      await sleep(error.retryAfter ?? Math.min(60_000, 1_000 * 2 ** attempt) + Math.floor(Math.random() * 250));
    }
  }
}

async function inventory(requestPrefix, visit) {
  const url = new URL('https://api.github.com/repos/' + repo + '/actions/caches');
  url.search = new URLSearchParams({ref: 'refs/heads/dev', key: requestPrefix, per_page: '100',
    sort: 'created_at', direction: 'desc'});
  for (let page = 1; ; page++) {
    url.searchParams.set('page', page);
    const response = await checkedFetch(url, {headers: {Authorization: 'Bearer ' + process.env.GH_TOKEN,
      Accept: 'application/vnd.github+json'}});
    const {actions_caches: rows} = await response.json();
    for (const row of rows) {
      if (row.ref === 'refs/heads/dev' && row.version === version && row.key.startsWith(requestPrefix)) visit(row);
    }
    if (rows.length < 100) break;
  }
}

function measure(expected) {
  let count = 0;
  const hash = createHash('sha256');
  return new Transform({
    transform(chunk, encoding, done) {
      count += chunk.length;
      if (count > expected.bytes) return done(Error('Report cache payload exceeds protected byte count'));
      hash.update(chunk);
      done(null, chunk);
    },
    flush(done) {
      done(count === expected.bytes && hash.digest('hex') === expected.sha256 ? null :
        Error('Report cache payload differs from its protected digest or size'));
    }
  });
}

function publisherCacheProgress(operation, totals) {
  let last = performance.now();
  return () => {
    if (!['publish', 'finalize-lane'].includes(process.env.INPUT_OPERATION)) return;
    const now = performance.now();
    if (now - last < 30000) return;
    last = now;
    console.log('Report Actions Cache ' + operation + ' progress ' + JSON.stringify(totals()));
  };
}

export async function get(ids, directory) {
  const wanted = new Set(ids);
  if (ids.some(id => typeof id !== 'string' || !/^[0-9a-f]{64}$/.test(id))) throw Error('Invalid report input key');
  const candidates = new Map();
  const hits = {};
  await mkdir(directory, {recursive: true});
  const temp = await mkdtemp(join(directory, 'pending-'));
  const checkpoint = async () => {
    const file = join(temp, 'hits.json');
    await writeFile(file, JSON.stringify(hits));
    await rename(file, join(directory, 'hits.json'));
  };
  let unavailable = 0, downloaded = 0;
  const progress = publisherCacheProgress('download', () => ({requested: wanted.size, downloaded, unavailable}));
  try {
    await checkpoint();
    const batchedInventory = wanted.size > 128;
    if (!batchedInventory) {
      await mapEntries([...wanted], async id => {
        try {
          const row = await lookup(prefix + id + '-', true);
          if (row && address.exec(row.key)?.[1] === id) candidates.set(id, row);
        } catch { unavailable++; }
      });
    }
    // Large import closures share one paginated inventory, then request only known inputs.
    const trusted = new Map();
    const searches = batchedInventory ? [prefix] : [...candidates.keys()].map(id => prefix + id + '-');
    await mapEntries(searches, async query => {
      try {
        await inventory(query, row => {
          const match = address.exec(row.key);
          if (!match || !wanted.has(match[1]) || !Number.isSafeInteger(+match[3]) || row.size_in_bytes !== +match[3]) return;
          if (!trusted.has(match[1]) || candidates.get(match[1])?.key === row.key) trusted.set(match[1], row.key);
        });
      } catch { unavailable++; }
    });
    const entries = [...trusted];
    for (let start = 0; start < entries.length; start += 8) {
      await mapEntries(entries.slice(start, start + 8), async ([id, key]) => {
        try {
          const preliminary = candidates.get(id);
          const exact = preliminary?.key === key ? preliminary : await lookup(key);
          if (!exact || exact.key !== key) return;
          const [, , sha256, size, source] = address.exec(key);
          const identity = {sha256, bytes: Number(size), source};
          const response = await checkedFetch(httpsUrl(exact.url), {});
          const staged = join(temp, id);
          await pipeline(response.body, measure(identity), createWriteStream(staged, {flags: 'wx'}));
          await rename(staged, join(directory, id + '.tar.gz'));
          hits[id] = identity;
          downloaded++;
        } catch { unavailable++; }
      });
      await checkpoint();
      progress();
    }
  } finally {
    await rm(temp, {recursive: true, force: true});
  }
  console.log('Report Actions Cache lookup ' + JSON.stringify({requested: wanted.size, downloaded: Object.keys(hits).length, unavailable}));
}

export async function put(rows, receipt) {
  requirePublisher(process.env);
  let saved = 0, existing = 0, unavailable = 0;
  const failures = {};
  const progress = publisherCacheProgress('upload', () => ({requested: rows.length, saved, existing, unavailable}));
  const confirmed = new Set();
  // Keep each worker's upload stream serial. The coordinator may have up to
  // 64 workers, so four uploads per worker overwhelms the Actions Cache API.
  await mapEntries(rows, async row => {
    const {id, sha256, bytes, source, path} = row;
    const key = prefix + [id, sha256, bytes, source].join('-');
    try {
      if (!address.test(key) || !Number.isSafeInteger(bytes) || (await stat(path)).size !== bytes) {
        throw Error('Invalid report upload address');
      }
      const result = await retryTransient(async () => {
        if ((await lookup(key))?.key === key) return 'existing';
        const entry = await rpc('CreateCacheEntry', {key, version});
        if (!entry.ok) throw Error('reservation declined');
        // The v2 cache upload URL is a signed Azure block-blob URL. Each singleton fits a single PUT.
        const body = measure(row);
        await Promise.all([
          pipeline(createReadStream(path), body),
          checkedFetch(httpsUrl(entry.signed_upload_url ?? entry.signedUploadUrl), {method: 'PUT', redirect: 'error',
            retry: false,
            headers: {'x-ms-blob-type': 'BlockBlob', 'x-ms-version': '2023-11-03', 'x-ms-date': new Date().toUTCString(),
              'Content-Type': 'application/octet-stream', 'Content-Length': String(bytes)}, body, duplex: 'half'})
            .finally(() => body.destroy())
        ]);
        const final = await rpc('FinalizeCacheEntryUpload', {key, version, size_bytes: String(bytes)});
        if (!final.ok) throw Error('Report cache finalization failed');
        return 'saved';
      });
      if (result === 'existing') existing++;
      else saved++;
      confirmed.add(id);
    } catch (error) {
      unavailable++;
      const status = /HTTP \d{3}/.exec(error.message)?.[0] ?? error.name;
      failures[status] = (failures[status] ?? 0) + 1;
    } finally { progress(); }
  }, 1);
  if (receipt) {
    const temporary = receipt + '.pending';
    await writeFile(temporary, JSON.stringify([...confirmed].sort()));
    await rename(temporary, receipt);
  }
  console.log('Report Actions Cache ' + JSON.stringify({saved, existing, unavailable, failures}));
}

// The compiler SDK stores a single gzip payload in a zstd-compressed tar archive.
export async function compilerUnit(id, sha256, size, destination) {
  requirePublisher(process.env);
  if (![id, sha256].every(value => /^[0-9a-f]{64}$/.test(value)) || !/^[1-9]\d*$/.test(size) ||
      !Number.isSafeInteger(+size)) throw Error('Invalid compiler unit address');
  const member = 'build/lean-cache/shards/compiler-checkpoints/unit';
  const cacheVersion = createHash('sha256').update(member + '|zstd-without-long|1.0').digest('hex');
  const key = 'lean-compiler-unit-v1-' + [id, sha256, size].join('-');
  const exact = await lookup(key, false, cacheVersion);
  if (!exact || exact.key !== key) return false;
  const response = await checkedFetch(httpsUrl(exact.url), {});
  const stage = await mkdtemp(join(dirname(destination), 'compiler-unit-'));
  try {
    // Stream exactly the named member to stdout; no archived paths are installed.
    const tar = spawn('tar', ['-xOf', '-', '--', member], {stdio: ['pipe', 'pipe', 'ignore']});
    const done = new Promise((ok, fail) => {
      tar.once('error', fail);
      tar.once('exit', code => code === 0 ? ok() : fail(Error('Invalid compiler SDK archive')));
    });
    const file = join(stage, 'unit');
    try {
      await Promise.all([done, pipeline(response.body, createZstdDecompress(), tar.stdin),
        pipeline(tar.stdout, measure({bytes: +size, sha256}), createWriteStream(file, {flags: 'wx'}))]);
    } finally { tar.kill(); }
    await rename(file, destination);
    return true;
  } finally { await rm(stage, {recursive: true, force: true}); }
}

async function python(file, args, env) {
  const child = spawn('python3', ['-B', file, ...args], {env, stdio: 'inherit'});
  const code = await new Promise((ok, fail) => { child.once('error', fail); child.once('exit', ok); });
  if (code !== 0) throw Error('Report worker exited with ' + code);
}

async function action() {
  const env = {...process.env, LEAN_REPORT_CACHE_BRIDGE: script};
  const op = env.INPUT_OPERATION;
  const helpers = resolve(dirname(script), '../../scripts');
  if (op === 'restore' || op === 'restore-compilers') {
    const args = ['--targets-file', env['INPUT_TARGETS-FILE']];
    if (op === 'restore') args.push('--with-published');
    else {
      args.push('--compilers-only');
      if (env.GITHUB_EVENT_NAME === 'pull_request' && env.GITHUB_JOB === 'current') args.push('--lake-seed');
    }
    return python(join(helpers, 'restore_report_progress.py'), args, {...env, LEAN_MODULE_ACTIONS_CACHE: '1'});
  }
  requirePublisher(env);
  if (op === 'coordinate') {
    return python(join(helpers, 'report_coordinator.py'), ['coordinate'], env);
  }
  if (op === 'backfill') {
    return python(join(helpers, 'report_cache_backfill.py'), ['--source', env.SOURCE], env);
  }
  if (op === 'finalize-lane') {
    return python(join(helpers, 'report_progress.py'), ['cache-final-lane', '--plan', join(env.RUNNER_TEMP, 'module-plan.json'),
      '--lane', env.MODULE_LANE], {...env, LEAN_MODULE_ACTIONS_CACHE: '1'});
  }
  if (op !== 'publish') throw Error('Unknown report operation');
  const args = ['--parent-run', env.PARENT_RUN, '--parent-attempt', env.PARENT_ATTEMPT];
  if (env.OWNER_RUN) {
    await python(join(helpers, 'report_coordinator.py'), ['verify'], env);
  } else {
    await python(join(helpers, 'report_schedule.py'), ['--verify-compiler-parent', ...args], env);
  }
  const dir = join(env.RUNNER_TEMP, 'report-progress');
  return python(join(helpers, 'report_progress.py'), ['work', '--plan', join(dir, 'report-plan.json'),
    '--compiler-plan', join(dir, 'module-plan.json'), '--lane', env.LANE, ...args], env);
}

if (process.argv[1] && resolve(process.argv[1]) === script) try {
  const [op, request, directory] = process.argv.slice(2);
  if (!op) await action();
  else if (op === 'compiler-unit') {
    if (!(await compilerUnit(...process.argv.slice(3)))) process.exitCode = 4;
  }
  else if (op === 'get') await get(JSON.parse(await readFile(request, 'utf8')), directory);
  else if (op === 'put') await put(JSON.parse(await readFile(request, 'utf8')), directory);
  else throw Error('Unknown report cache operation');
} catch (error) {
  // Signed blob URL query strings and runtime credentials must stay out of logs.
  console.error('Report cache operation failed: ' + String(error.message).split('?')[0].slice(0, 220));
  process.exitCode = 1;
}
