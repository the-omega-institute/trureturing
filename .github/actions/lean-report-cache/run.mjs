import {createHash} from 'node:crypto';
import {createReadStream, createWriteStream} from 'node:fs';
import {mkdir, mkdtemp, readFile, rename, rm, stat, writeFile} from 'node:fs/promises';
import {dirname, join, resolve} from 'node:path';
import {execFileSync, spawn} from 'node:child_process';
import {Transform, Writable} from 'node:stream';
import {createZstdDecompress} from 'node:zlib';
import {pipeline} from 'node:stream/promises';
import {fileURLToPath} from 'node:url';

function reportCache(type, format) {
  const family = 'lean-report-' + type + '-v1';
  return {
    prefix: family + '-',
    version: createHash('sha256').update(family + '/' + format).digest('hex'),
    address: new RegExp('^' + family + '-([a-f0-9]{64})-([a-f0-9]{64})-([1-9][0-9]*)-([a-f0-9]{40})$'),
  };
}

const facetCache = reportCache('facet', 'raw-singleton-tar.gz');
export const unitCache = reportCache('unit', 'raw-unit-tar.gz');
export const catalogCache = reportCache('catalog', 'raw-json');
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

const requests = {githubApi: 0, cacheRpc: 0, blobDownload: 0, blobUpload: 0};

async function checkedFetch(url, options) {
  const host = new URL(url);
  if (host.hostname === 'api.github.com') requests.githubApi++;
  else if (host.pathname.startsWith('/twirp/')) requests.cacheRpc++;
  else if (options.method === 'PUT') requests.blobUpload++;
  else requests.blobDownload++;
  const response = await fetch(url, {...options, signal: AbortSignal.timeout(45000)});
  if (response.ok) return response;
  const error = Error('cache request returned HTTP ' + response.status);
  error.status = response.status;
  error.retryAfter = response.headers.get('retry-after');
  error.rateLimitExhausted = response.headers.get('x-ratelimit-remaining') === '0';
  await response.body?.cancel();
  throw error;
}

// Retry only the failed cache operation. A blob PUT reopens the verified file
// against the same reservation. A throttled finalization never reuploads it.
async function cacheStep(stage, operation) {
  for (let attempt = 0; ; attempt++) {
    try {
      return await operation();
    } catch (error) {
      const repeatable = stage === 'upload' || stage === 'finalize' || stage === 'lookup' || stage === 'download';
      const interrupted = interruptedDownload(error) || (error.name === 'TypeError' && error.message === 'fetch failed');
      const transient = interrupted || [408, 500, 502, 503, 504].includes(error.status);
      if (attempt >= 4 || (error.status !== 429 && !(repeatable && transient))) throw error;
      const header = error.retryAfter;
      const seconds = header && /^\d+$/.test(header) ? Number(header) : NaN;
      const requested = Number.isFinite(seconds) ? seconds * 1000 : Date.parse(header) - Date.now();
      const minimum = Number.isFinite(requested) ? Math.max(0, requested) : 1000 * 2 ** attempt;
      if (minimum > 120_000) throw error;
      const delay = minimum + Math.floor(Math.random() * 1000);
      console.log(`Report Actions Cache ${stage} received ${error.status ? 'HTTP ' + error.status : error.name}, retry ${attempt + 1}/4 in ${delay}ms`);
      await new Promise(resolve => setTimeout(resolve, delay));
    }
  }
}

function httpsUrl(value) {
  const url = new URL(value);
  if (url.protocol !== 'https:' || url.username || url.password) throw Error('Invalid cache transport URL');
  return url;
}

const interruptedDownloads = new Set(['ERR_STREAM_PREMATURE_CLOSE', 'ECONNRESET', 'UND_ERR_SOCKET', 'EPIPE', 'ETIMEDOUT']);

function interruptedDownload(error) {
  return error.name === 'TimeoutError' || interruptedDownloads.has(error.code) || interruptedDownloads.has(error.cause?.code);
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

async function lookup(key, partial, cacheVersion, prefix = key) {
  const args = {key, version: cacheVersion};
  if (partial) args.restore_keys = [prefix];
  const reply = await rpc('GetCacheEntryDownloadURL', args);
  if (!reply.ok) return null;
  return {key: reply.matched_key ?? reply.matchedKey, url: reply.signed_download_url ?? reply.signedDownloadUrl};
}

async function mapEntries(items, fn, concurrency = 4) {
  const queue = items.values();
  await Promise.all(Array.from({length: Math.min(concurrency, items.length)}, async () => {
    for (const item of queue) await fn(item);
  }));
}

async function inventoryPage(requestPrefix, page) {
  const url = new URL('https://api.github.com/repos/' + repo + '/actions/caches');
  url.search = new URLSearchParams({ref: 'refs/heads/dev', key: requestPrefix, per_page: '100',
    sort: 'created_at', direction: 'desc', page: String(page)});
  let response;
  try {
    response = await checkedFetch(url, {headers: {Authorization: 'Bearer ' + process.env.GH_TOKEN,
      Accept: 'application/vnd.github+json'}});
  } catch (error) {
    if (error.status) {
      const details = [`page ${page}`];
      if (error.rateLimitExhausted) details.push('x-ratelimit-remaining=0');
      if (error.retryAfter) details.push('retry-after present');
      error.message += ' (protected inventory ' + details.join(', ') + ')';
    }
    throw error;
  }
  return response.json();
}

async function inventory(requestPrefix, {prefix, version}, visit, firstPage) {
  // The service's total only bounds prefetch. A short page ends the traversal.
  // Keep per-key searches serial because inputs are already queried concurrently.
  const width = requestPrefix === prefix ? 4 : 1;
  let next = 1, last = 1;
  for (;;) {
    const count = Math.max(1, Math.min(width, last - next + 1));
    const pages = await Promise.allSettled(Array.from({length: count}, (_, i) =>
      next + i === 1 && firstPage ? firstPage : inventoryPage(requestPrefix, next + i)));
    // Descending creation order decides which protected key wins per input.
    for (const page of pages) {
      if (page.status === 'rejected') throw page.reason;
      const {actions_caches: rows, total_count: total} = page.value;
      if (!Array.isArray(rows)) throw Error('Invalid protected inventory page ' + next);
      for (const row of rows) {
        if (row.ref === 'refs/heads/dev' && row.version === version && row.key.startsWith(requestPrefix) && visit(row)) return;
      }
      if (rows.length < 100) return;
      if (Number.isSafeInteger(total)) last = Math.ceil(total / 100);
      next++;
    }
  }
}

function reportInputId(row, address) {
  const match = address.exec(row.key);
  if (match && Number.isSafeInteger(+match[3]) && row.size_in_bytes === +match[3]) return match[1];
}

async function findCatalogKeys(id, sources) {
  if (typeof id !== 'string' || !/^[0-9a-f]{64}$/.test(id) || !Array.isArray(sources) ||
      sources.some(source => source !== undefined && (typeof source !== 'string' || !/^[0-9a-f]{40}$/.test(source)))) {
    throw Error('Invalid Report catalog lookup');
  }
  const pending = new Set(sources);
  const keys = new Map();
  if (pending.size) await inventory(catalogCache.prefix + id + '-', catalogCache, row => {
    if (reportInputId(row, catalogCache.address) !== id) return false;
    const source = pending.has(undefined) ? undefined : row.key.slice(-40);
    if (!pending.delete(source)) return false;
    keys.set(source, row.key);
    return pending.size === 0;
  });
  return keys;
}

class InvalidCachePayload extends Error {}

function measure(expected) {
  let count = 0;
  const hash = createHash('sha256');
  return new Transform({
    transform(chunk, encoding, done) {
      count += chunk.length;
      if (count > expected.bytes) return done(new InvalidCachePayload('Report cache payload exceeds protected byte count'));
      hash.update(chunk);
      done(null, chunk);
    },
    flush(done) {
      done(count === expected.bytes && hash.digest('hex') === expected.sha256 ? null :
        new InvalidCachePayload('Report cache payload differs from its protected digest or size'));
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

export async function get(request, directory, operation = 'get', family = facetCache, catalogSource) {
  const {prefix, version, address} = family;
  const strictCatalog = operation === 'get-catalog-base';
  const assignedCatalog = strictCatalog && family === catalogCache && !Array.isArray(request);
  let assigned;
  let ids = request;
  if (operation === 'get-assigned' || assignedCatalog) {
    requirePublisher(process.env);
    assigned = Object.entries(request);
    if (assignedCatalog && (assigned.length !== 1 || !/^[0-9a-f]{40}$/.test(catalogSource))) {
      throw Error('Invalid assigned Report catalog lookup');
    }
    for (const [id, key] of assigned) {
      const match = typeof key === 'string' && address.exec(key);
      if (!match || match[1] !== id || !Number.isSafeInteger(Number(match[3])) ||
          (assignedCatalog && match[4] !== catalogSource)) throw Error('Invalid assigned report address');
    }
    ids = Object.keys(request);
  }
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
  function inventoryUnavailable(error) {
    if (unavailable++ === 0) {
      const reason = error.status ? 'HTTP ' + error.status : error.name;
      console.log('Protected report cache inventory unavailable: ' + reason);
    }
  }
  async function discover(firstPage) {
    if (family === catalogCache) {
      if (ids.length !== 1) throw Error('Invalid Report catalog lookup');
      const key = (await findCatalogKeys(ids[0], [catalogSource])).get(catalogSource);
      return key ? [[ids[0], key]] : [];
    }
    const batchedInventory = wanted.size > 128;
    if (!batchedInventory) {
      await mapEntries([...wanted], async id => {
        try {
          const row = await cacheStep('lookup', () => lookup(prefix + id + '-', true, version));
          if (row && address.exec(row.key)?.[1] === id) candidates.set(id, row);
        } catch { unavailable++; }
      });
    }
    // Large import closures share one paginated inventory, then request only known inputs.
    const trusted = new Map();
    const searches = batchedInventory ? [prefix] : [...candidates.keys()].map(id => prefix + id + '-');
    await mapEntries(searches, async query => {
      try {
        await inventory(query, family, row => {
          const id = reportInputId(row, address);
          if (!wanted.has(id)) return;
          if (!trusted.has(id) || candidates.get(id)?.key === row.key) trusted.set(id, row.key);
        }, firstPage);
      } catch (error) { inventoryUnavailable(error); }
    });
    return [...trusted];
  }
  async function restoreEntry(id, key) {
    try {
      const preliminary = candidates.get(id);
      const exact = preliminary?.key === key ? preliminary : await cacheStep('lookup', () => lookup(key, false, version));
      if (!exact || exact.key !== key) {
        if (strictCatalog) throw Error('Listed protected catalog unavailable');
        return;
      }
      const [, , sha256, size, source] = address.exec(key);
      const identity = {sha256, bytes: Number(size), source};
      const staged = join(temp, id);
      await cacheStep('download', async () => {
        const response = await checkedFetch(httpsUrl(exact.url), {});
        await pipeline(response.body, measure(identity), createWriteStream(staged));
      });
      await rename(staged, join(directory, id + '.tar.gz'));
      hits[id] = identity;
      downloaded++;
    } catch (error) {
      if (strictCatalog) throw error;
      unavailable++;
    }
  }
  let quotaExhausted = false;
  async function restoreRequested(id) {
    if (quotaExhausted) return;
    let key;
    try {
      await inventory(prefix + id + '-', family, row => {
        if (reportInputId(row, address) !== id) return false;
        key = row.key;
        return true;
      });
    } catch (error) {
      inventoryUnavailable(error);
      if (process.env.INPUT_OPERATION === 'finalize-lane' && [403, 429].includes(error.status)) quotaExhausted = true;
    }
    if (key) await restoreEntry(id, key);
  }
  try {
    await checkpoint();
    let firstPage;
    let byInput = process.env.GITHUB_EVENT_NAME === 'pull_request';
    if (!assigned && wanted.size > 128 && family === facetCache && process.env.INPUT_OPERATION === 'finalize-lane') {
      try {
        firstPage = await inventoryPage(prefix, 1);
      } catch (error) {
        inventoryUnavailable(error);
        return;
      }
      // Each input usually needs one page. A dense lane can share the full catalog instead.
      const pages = Math.ceil(firstPage.total_count / 100);
      byInput = Number.isSafeInteger(firstPage.total_count) && wanted.size < pages;
      console.log(`Final report cache lookup: ${wanted.size} inputs, ${firstPage.total_count} catalog entries, ${byInput ? 'per-input' : 'full catalog'}`);
    }
    if (!assigned && byInput && wanted.size > 128) {
      // Publish verified hits while the caller still has time to consume them.
      const inputs = [...wanted];
      for (let start = 0; start < inputs.length; start += 16) {
        await mapEntries(inputs.slice(start, start + 16), restoreRequested, 8);
        await checkpoint();
        progress();
        if (quotaExhausted) break;
      }
    } else {
      const entries = assigned ?? await discover(firstPage);
      for (let start = 0; start < entries.length; start += 8) {
        await mapEntries(entries.slice(start, start + 8), ([id, key]) => restoreEntry(id, key));
        await checkpoint();
        progress();
      }
    }
  } finally {
    await rm(temp, {recursive: true, force: true});
  }
  console.log('Report Actions Cache lookup ' + JSON.stringify({requested: wanted.size, downloaded: Object.keys(hits).length, unavailable}));
}

export async function put(rows, receipt, family = unitCache) {
  const {prefix, version, address} = family;
  requirePublisher(process.env);
  let saved = 0, existing = 0, unavailable = 0;
  const failures = {};
  const progress = publisherCacheProgress('upload', () => ({requested: rows.length, saved, existing, unavailable}));
  const confirmed = new Set();
  if (receipt) await writeFile(receipt, '[]');
  for (const row of rows) {
    const {id, sha256, bytes, source, path} = row;
    const key = prefix + [id, sha256, bytes, source].join('-');
    let stage = 'validate';
    async function readback(hit) {
      if (hit?.key !== key) return false;
      const response = await checkedFetch(httpsUrl(hit.url), {});
      await pipeline(response.body, measure(row), async chunks => {
        for await (const chunk of chunks) { /* drain the measured archive */ }
      });
      return true;
    }
    try {
      if (!address.test(key) || !Number.isSafeInteger(bytes) || (await stat(path)).size !== bytes) {
        throw Error('Invalid report upload address');
      }
      stage = 'lookup';
      const hit = await cacheStep(stage, () => lookup(key, false, version));
      if (hit?.key === key) {
        if (row.verify_existing) {
          stage = 'readback';
          await readback(hit);
        }
        existing++;
      } else {
        stage = 'reserve';
        const entry = await cacheStep(stage, () => rpc('CreateCacheEntry', {key, version}));
        if (!entry.ok) throw Error('reservation declined');
        const destination = httpsUrl(entry.signed_upload_url ?? entry.signedUploadUrl);
        stage = 'upload';
        await cacheStep(stage, async () => {
          const body = measure(row);
          await Promise.all([
            pipeline(createReadStream(path), body),
            checkedFetch(destination, {method: 'PUT', redirect: 'error',
              headers: {'x-ms-blob-type': 'BlockBlob', 'x-ms-version': '2023-11-03', 'x-ms-date': new Date().toUTCString(),
                'Content-Type': 'application/octet-stream', 'Content-Length': String(bytes)}, body, duplex: 'half'})
              .finally(() => body.destroy())
          ]);
        });
        stage = 'finalize';
        const final = await cacheStep(stage, () => rpc('FinalizeCacheEntryUpload', {key, version, size_bytes: String(bytes)}));
        if (!final.ok) throw Error('Report cache finalization failed');
        saved++;
      }
    } catch (error) {
      const status = error.status ? 'HTTP ' + error.status : error.name;
      const failure = stage + ' ' + status;
      // A competing writer or an interrupted reply can leave a finalized entry.
      // Only identical bytes at this exact protected address settle the assignment.
      console.log(`Report Actions Cache ${failure} for input ${/^[a-f0-9]{64}$/.test(id) ? id : 'invalid'}`);
      let recovered = false;
      if (stage === 'reserve' || stage === 'finalize' || (stage === 'upload' && error.status === 409)) {
        try { recovered = await readback(await lookup(key, false, version)); }
        catch (error) { console.log(`Report Actions Cache readback ${error.status || error.name} for input ${id}`); }
      }
      if (!recovered) {
        failures[failure] = (failures[failure] ?? 0) + 1;
        unavailable++;
        progress();
        continue;
      }
      existing++;
    }
    confirmed.add(id);
    if (receipt) {
      await writeFile(receipt + '.pending', JSON.stringify([...confirmed].sort()));
      await rename(receipt + '.pending', receipt);
    }
    progress();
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
  const prefix = key + '-retry-';
  const exact = await cacheStep('lookup', () => lookup(key, true, cacheVersion, prefix));
  if (!exact || (exact.key !== key && !(exact.key?.startsWith(prefix) &&
      /^[0-9a-f]{16}$/.test(exact.key.slice(prefix.length))))) return false;
  return cacheStep('download', async () => {
    const stage = await mkdtemp(join(dirname(destination), 'compiler-unit-'));
    try {
      const response = await checkedFetch(httpsUrl(exact.url), {});
      // Consume trailing tar padding through EOF while extracting only the named member.
      const tar = spawn('tar', ['--ignore-zeros', '-xOf', '-', '--', member], {stdio: ['pipe', 'pipe', 'ignore']});
      const done = new Promise((ok, fail) => {
        tar.once('error', fail);
        tar.once('close', code => code === 0 ? ok() : fail(new InvalidCachePayload('Invalid compiler SDK archive')));
      });
      const file = join(stage, 'unit');
      const streams = [done, pipeline(response.body, createZstdDecompress(), tar.stdin),
        pipeline(tar.stdout, measure({bytes: +size, sha256}), createWriteStream(file, {flags: 'wx'}))];
      try {
        await Promise.all(streams);
      } catch (error) {
        tar.kill();
        await Promise.allSettled(streams);
        throw error;
      }
      await rename(file, destination);
      return true;
    } finally { await rm(stage, {recursive: true, force: true}); }
  });
}

function python(file, args, env) {
  return runWorker('python3', ['-B', file, ...args], env);
}

function reportWorker(file, args, env) {
  const runtime = env.TRURETURING_REPORT_WORKER_RUNTIME;
  if (runtime) {
    return runWorker(runtime, ['--host-root', env.GITHUB_WORKSPACE, 'report-worker', 'run', file, ...args], env);
  }
  return python(file, args, env);
}

function publisherTool(helpers, env, name, runtime, tool = 'http:' + runtime) {
  const profile = resolve(helpers, '../../Meta', name);
  const options = {encoding: 'utf8', env: {...env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml',
    MISE_CEILING_PATHS: dirname(profile), MISE_TRUSTED_CONFIG_PATHS: profile}};
  try {
    execFileSync('mise', ['-C', profile, 'install', tool], {...options, stdio: ['ignore', 'inherit', 'inherit']});
  } catch (error) {
    throw Error(`Failed to install ${tool} from ${name} (exit ${error.status ?? error.code ?? 'unknown'})`, {cause: error});
  }
  const command = execFileSync('mise', ['-C', profile, 'which', runtime, '--tool', tool], options).trim();
  if (!command.startsWith('/')) throw Error('Missing publisher facts runtime for ' + name);
  return command;
}

function publisherFacts(helpers, env, op) {
  const worker = op === 'publish' || op === 'reuse';
  if (worker && !env.OWNER_RUN) throw Error('Report worker requires an owner run');
  // The protected owner supplies the profile, even for historical source checkouts.
  const command = publisherTool(helpers, env, 'report-publisher-facts', 'trureturing-compiled-judge-runtime');
  const commands = new Set(execFileSync(command, ['--help'], {encoding: 'utf8', env}).split(/\s+/));
  // An incomplete protected runtime must stop the operation before Python can use its legacy policy.
  const bind = (key, enabled, ...required) => {
    const variable = 'TRURETURING_REPORT_' + key;
    if (!enabled) {
      delete env[variable];
      return;
    }
    for (const name of required) {
      if (!commands.has(name)) throw Error(`Report publisher ${op} requires ${name}`);
    }
    env[variable] = command;
  };
  const facts = op !== 'finalize-lane';
  bind('UNIT_ROW', true, 'report-unit-row');
  // The preceding publisher can still use the original Python batching policy.
  bind('UNIT_WRITES', ['publish', 'reuse', 'backfill'].includes(op) && commands.has('report-unit-writes'));
  bind('BACKFILL_UNITS', op === 'backfill' && commands.has('report-backfill-units'));
  bind('LANES', ['coordinate', 'publish', 'backfill'].includes(op) && commands.has('report-lanes'));
  bind('OWNER_LANES', ['coordinate', 'backfill'].includes(op) && commands.has('report-owner-lanes'));
  bind('PUBLICATION', true, 'report-publication');
  bind('REPAIR', op === 'finalize-lane' && commands.has('report-repair-missing') && commands.has('report-repair-members'));
  bind('FACT_INPUTS', facts, 'report-fact-inputs');
  bind('ARCHIVE', facts, 'report-archive-checks');
  bind('SHARD', facts, 'report-shard');
  bind('CONFLICTS', facts, 'report-conflicts');
  bind('TRACE', facts, 'report-traces');
  bind('FINGERPRINT', facts, 'report-fingerprint');
  bind('SOURCE', facts, 'report-source');
  bind('INSTALL', facts, 'report-install');
  bind('ROW', facts, 'report-row');
  bind('PAIRED_SHARD', ['coordinate', 'publish', 'backfill'].includes(op) && commands.has('report-paired-shard'));
  bind('HASH_STREAM', facts, 'report-hash-stream');
  bind('INDEX', facts, 'report-index');
  bind('OWNERS', facts, 'report-owners');
  bind('PROJECTIONS', facts, 'report-projections');
  bind('DISPATCH', op === 'coordinate', 'report-dispatch', 'report-workers');
  bind('PHASE', op === 'coordinate', 'report-phase');
  bind('PLAN', op === 'coordinate', 'report-plan-job', 'report-plan-source');
  bind('SESSION', op === 'coordinate', 'report-session', 'report-writer', 'report-plan-artifact');
  bind('WORKER_OWNER', worker, 'report-worker-owner');
  bind('WAVE', op === 'publish', 'report-wave');
  bind('READY_WAVE', op === 'coordinate', 'report-ready-wave', 'report-group-reads');
  bind('ASSIGNED_FACTS', op === 'reuse', 'report-assigned-facts');
  bind('COMPOSER', facts && op !== 'coordinate', 'report-compose-facts');
  env.TRURETURING_REPORT_TARGETS = publisherTool(helpers, env, 'module-report-plan',
    'trureturing-compiler-publication', 'http:trureturing-compiler-cache');
  if (op === 'coordinate' || (op === 'backfill' && env.REPORT_PUBLISHED_BACKFILL !== 'true')) {
    env.TRURETURING_REPORT_COMPILER = publisherTool(helpers, env, 'compiler-pin', 'trureturing-compiler-publication');
  }
  delete env.TRURETURING_REPORT_SCRIBE;
  if (op === 'backfill') {
    env.TRURETURING_REPORT_SCRIBE = publisherTool(helpers, env, 'ci-unit-definition',
      'trureturing-scribe', 'http:trureturing-scribe-lean-inputs');
  }
}

async function runWorker(command, args, env) {
  // Give the worker a blocking stdout and let Node handle the runner's backpressure.
  const child = spawn(command, args, {env, stdio: ['inherit', 'pipe', 'inherit']});
  const exited = new Promise((ok, fail) => { child.once('error', fail); child.once('close', ok); });
  const stdout = process.stdout;
  const relay = new Writable({
    write(chunk, encoding, callback) { stdout.write(chunk, encoding, callback); },
  });
  const stdoutError = error => relay.destroy(error);
  stdout.on('error', stdoutError);
  const work = [exited, pipeline(child.stdout, relay)];
  let code;
  try {
    [code] = await Promise.all(work);
  } catch (error) {
    child.kill();
    await Promise.allSettled(work);
    throw error;
  } finally {
    stdout.off('error', stdoutError);
  }
  if (code !== 0) throw Error('Report worker exited with ' + code);
}

async function action() {
  const env = {...process.env, LEAN_REPORT_CACHE_BRIDGE: script};
  const op = env.INPUT_OPERATION;
  const helpers = resolve(dirname(script), '../../scripts');
  const reportSelection = env['INPUT_REPORT-SELECTION'];
  const isPr = env.GITHUB_EVENT_NAME === 'pull_request';
  delete env.TRURETURING_REPORT_COMPILER;
  if (op === 'restore' && !isPr) {
    const targets = env['INPUT_TARGETS-FILE'];
    if (!targets) throw Error('restore requires targets-file');
    const root = resolve(helpers, '../..');
    const runtime = 'trureturing-compiled-judge-runtime';
    try {
      env.TRURETURING_REPORT_COMPILER = publisherTool(helpers, env, 'compiler-pin', 'trureturing-compiler-publication');
    } catch (error) {
      // Local and promoted Reports can still be restored without walking the release history.
      console.warn('Published Report history unavailable: ' + error.message);
    }
    return runWorker('mise', ['-C', join(root, 'Meta/hosted-push-report-restore'), 'exec', 'http:' + runtime,
      '--', '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-published-reports', targets],
      {...env, MISE_ACTIVATE_AGGRESSIVE: '1', LEAN_MODULE_ACTIONS_CACHE: '0'});
  }
  // Existing restore callers may explicitly supply a PR selection or a target list.
  if (op === 'restore-pr-reports' || (op === 'restore' && isPr && reportSelection)) {
    if (!isPr || !reportSelection) throw Error('restore-pr-reports requires a PR report-selection');
    const root = resolve(helpers, '../..');
    const runtime = 'trureturing-compiled-judge-runtime';
    return runWorker('mise', ['-C', join(root, 'Meta/pr-report-restore'), 'exec', 'http:' + runtime,
      '--', '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-pr-reports', reportSelection],
      {...env, MISE_ACTIVATE_AGGRESSIVE: '1', LEAN_MODULE_ACTIONS_CACHE: '0'});
  }
  if (op === 'restore-compilers') {
    const targets = env['INPUT_TARGETS-FILE'];
    if (!targets) throw Error('restore-compilers requires targets-file');
    const root = resolve(helpers, '../..');
    const runtime = 'trureturing-compiled-judge-runtime';
    return runWorker('mise', ['-C', join(root, 'Meta/hosted-compiler-restore'), 'exec', 'http:' + runtime,
      '--', '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-compilers', targets],
      {...env, MISE_ACTIVATE_AGGRESSIVE: '1'});
  }
  if (op === 'restore') {
    if (!env['INPUT_TARGETS-FILE']) throw Error('restore requires targets-file');
    const args = ['--targets-file', env['INPUT_TARGETS-FILE'],
      '--actions-only'];
    return python(join(helpers, 'restore_report_progress.py'), args, {...env, LEAN_MODULE_ACTIONS_CACHE: '0'});
  }
  requirePublisher(env);
  env.LEAN_MODULE_ACTIONS_CACHE = '1';
  if (['coordinate', 'backfill', 'publish', 'reuse', 'finalize-lane'].includes(op)) publisherFacts(helpers, env, op);
  if (op === 'coordinate') {
    return python(join(helpers, 'report_coordinator.py'), ['coordinate'], env);
  }
  if (op === 'backfill') {
    return python(join(helpers, 'report_cache_backfill.py'), ['--source', env.SOURCE], env);
  }
  if (op === 'finalize-lane') {
    return reportWorker(join(helpers, 'report_progress.py'), ['cache-final-lane', '--plan', join(env.RUNNER_TEMP, 'module-plan.json'),
      '--lane', env.MODULE_LANE], env);
  }
  if (op !== 'publish' && op !== 'reuse') throw Error('Unknown report operation');
  await python(join(helpers, 'report_coordinator.py'), ['verify'], env);
  if (op === 'reuse') return python(join(helpers, 'report_progress_reuse.py'), [], env);
  const dir = join(env.RUNNER_TEMP, 'report-progress');
  return reportWorker(join(helpers, 'report_progress.py'), ['work', '--plan', join(dir, 'report-plan.json'),
    '--compiler-plan', join(dir, 'module-plan.json'), '--lane', env.LANE,
    '--parent-run', env.PARENT_RUN, '--parent-attempt', env.PARENT_ATTEMPT], env);
}

if (process.argv[1] && resolve(process.argv[1]) === script) try {
  const [op, request, directory] = process.argv.slice(2);
  if (!op) await action();
  else if (op === 'compiler-unit') {
    if (!(await compilerUnit(...process.argv.slice(3)))) process.exitCode = 4;
  }
  else if (op === 'list-catalog-sources') {
    requirePublisher(process.env);
    const {id, sources} = JSON.parse(await readFile(request, 'utf8'));
    const keys = await findCatalogKeys(id, sources);
    await writeFile(directory, JSON.stringify(Object.fromEntries(keys)));
  }
  else if (['get', 'get-assigned', 'get-unit', 'get-unit-assigned', 'get-catalog', 'get-catalog-base'].includes(op)) {
    const family = op.includes('unit') ? unitCache : op.startsWith('get-catalog') ? catalogCache : facetCache;
    await get(JSON.parse(await readFile(request, 'utf8')), directory,
      op.endsWith('-assigned') ? 'get-assigned' : op, family, process.argv[5]);
  } else if (op === 'put-unit' || op === 'put-catalog') {
    await put(JSON.parse(await readFile(request, 'utf8')), directory, op === 'put-unit' ? unitCache : catalogCache);
  }
  else throw Error('Unknown report cache operation');
} catch (error) {
  // Signed blob URL query strings and runtime credentials must stay out of logs.
  console.error('Report cache operation failed: ' + String(error.message).split('?')[0].slice(0, 220));
  if (process.argv[2] === 'compiler-unit') {
    // Leave Node's uncaught-exception status (1) distinct from completed reads.
    process.exitCode = error instanceof InvalidCachePayload || error.code?.startsWith('ZSTD_error_') ? 65 : 2;
  } else process.exitCode = 1;
} finally {
  if (Object.values(requests).some(count => count > 0)) console.log('Report cache transport ' + JSON.stringify(requests));
}
