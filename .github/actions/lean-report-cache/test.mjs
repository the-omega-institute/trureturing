import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtemp, readFile, readdir, rm, writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {basename, join} from 'node:path';
import {test} from 'node:test';
import {get, put, unitCache, catalogCache, compilerUnit} from './run.mjs';
import childProcess from 'node:child_process';
import {EventEmitter} from 'node:events';
import {syncBuiltinESMExports} from 'node:module';
import {PassThrough, Readable, Writable} from 'node:stream';
import {fileURLToPath} from 'node:url';
import {format} from 'node:util';
import {zstdCompressSync} from 'node:zlib';
import {Worker} from 'node:worker_threads';

const repo = 'the-omega-institute/trureturing';
const protectedRef = 'refs/heads/dev';
const source = 'c'.repeat(40);
const payload = Buffer.from('report');
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const version = hash('lean-report-facet-v1/raw-singleton-tar.gz');
const prefix = 'lean-report-facet-v1-';
const key = (id, sha = hash(payload)) => prefix + [id, sha, payload.length, source].join('-');
const unitVersion = hash('lean-report-unit-v1/raw-unit-tar.gz');
const unitKey = id => 'lean-report-unit-v1-' + [id, hash(payload), payload.length, source].join('-');
const metadata = (id, extra = {}) => ({key: key(id), version, ref: protectedRef, size_in_bytes: payload.length, ...extra});
const json = data => Response.json(data);
const rpcMethod = url => url.pathname.split('/').at(-1);

function environment(t, fetch) {
  const previous = {...process.env};
  Object.assign(process.env, {
    GH_TOKEN: 'test-read', ACTIONS_RUNTIME_TOKEN: 'test-runtime', ACTIONS_RESULTS_URL: 'https://results.test/',
    GITHUB_REPOSITORY: repo, GITHUB_REF: protectedRef, GITHUB_REF_PROTECTED: 'true',
    GITHUB_WORKFLOW_REF: repo + '/.github/workflows/report-release-publish.yml@' + protectedRef,
    STRATALINT_CACHE_WRITES: 'true', GITHUB_EVENT_NAME: 'workflow_dispatch'
  });
  t.after(() => { process.env = previous; });
  t.mock.method(globalThis, 'fetch', fetch);
}

async function directory(t) {
  const path = await mkdtemp(join(tmpdir(), 'report-cache-test-'));
  t.after(() => rm(path, {recursive: true, force: true}));
  return path;
}

test('runtime match requires protected ref, exact version, size and downloaded digest', async t => {
  const ids = 'abcdef'.split('').map(x => x.repeat(64));
  const downloads = [];
  const rest = [];
  const shadow = key(ids[0], '9'.repeat(64));
  environment(t, async (url, options) => {
    if (url.host === 'results.test') {
      assert.equal(options.headers.Authorization, 'Bearer test-runtime');
      assert.equal(rpcMethod(url), 'GetCacheEntryDownloadURL');
      const request = JSON.parse(options.body);
      assert.equal(request.version, version);
      const id = request.key.slice(prefix.length, prefix.length + 64);
      if (id === ids[5]) return json({ok: false});
      const matched = request.restore_keys && id === ids[0] ? shadow : key(id);
      return json({ok: true, matched_key: matched, signed_download_url: 'https://blob.test/' + matched});
    }
    if (url.host === 'api.github.com') {
      assert.equal(url.searchParams.get('ref'), protectedRef);
      assert.equal(options.headers.Authorization, 'Bearer test-read');
      const id = url.searchParams.get('key').slice(prefix.length, -1);
      rest.push(id);
      const row = metadata(id);
      if (id === ids[1]) row.ref = 'refs/pull/1/merge';
      if (id === ids[2]) row.version = 'wrong-version';
      if (id === ids[3]) row.size_in_bytes++;
      return json({actions_caches: [row]});
    }
    downloads.push(url.pathname.slice(1));
    assert.equal(options.headers, undefined);
    return new Response(url.pathname.slice(1) === key(ids[4]) ? Buffer.from('broken') : payload);
  });
  const output = await directory(t);
  await get(ids, output);
  assert.deepEqual(rest.sort(), ids.slice(0, 5));
  assert.deepEqual(downloads.sort(), [key(ids[0]), key(ids[4])].sort());
  assert.deepEqual(await readdir(output), [ids[0] + '.tar.gz', 'hits.json']);
  assert.deepEqual(await readFile(join(output, ids[0] + '.tar.gz')), payload);
  assert.deepEqual(JSON.parse(await readFile(join(output, 'hits.json'))), {
    [ids[0]]: {source, sha256: hash(payload), bytes: payload.length}
  });
});

test('one catalog lookup pins the protected source when requested and fails closed for a publisher', async t => {
  const id = hash('mathlib catalog');
  const previous = 'a'.repeat(40);
  const sources = [source, previous];
  const entries = sources.map(ref => metadata(id, {version: catalogCache.version,
    key: catalogCache.prefix + [id, hash(payload), payload.length, ref].join('-')}));
  let available = true;
  const reads = [];
  environment(t, async (url, options) => {
    reads.push(url.host);
    if (url.host === 'api.github.com') {
      assert.equal(url.searchParams.get('key'), catalogCache.prefix + id + '-');
      assert.equal(url.searchParams.get('direction'), 'desc');
      return json({actions_caches: entries, total_count: entries.length});
    }
    if (url.host === 'results.test') {
      const request = JSON.parse(options.body);
      assert.equal(request.restore_keys, undefined);
      return json({ok: available, matchedKey: request.key, signedDownloadUrl: 'https://blob.test/archive'});
    }
    return new Response(payload);
  });
  const output = await directory(t);
  for (const pin of [undefined, previous]) {
    await get([id], output, 'get', catalogCache, pin);
    assert.equal(JSON.parse(await readFile(join(output, 'hits.json')))[id].source, pin ?? source);
    assert.deepEqual(reads.splice(0), ['api.github.com', 'results.test', 'blob.test']);
  }
  available = false;
  await assert.rejects(get([id], output, 'get-catalog-base', catalogCache), /catalog unavailable/);
  entries.length = 0;
  await get([id], output, 'get-catalog-base', catalogCache);
  assert.deepEqual(JSON.parse(await readFile(join(output, 'hits.json'))), {});
});

test('one historical catalog walk preserves the exact protected keys and keeps publication fresh', async t => {
  const output = await directory(t);
  const common = hash('legacy');
  const [early, late, modern, absent] = ['a', 'b', 'c', 'd'].map(c => c.repeat(40));
  const specific = hash(modern);
  const catalogPrefix = 'lean-report-catalog-v1-';
  const catalogVersion = hash('lean-report-catalog-v1/raw-json');
  assert.equal(catalogCache.prefix, catalogPrefix);
  assert.equal(catalogCache.version, catalogVersion);
  const entry = (id, ref, bytes) => metadata(id, {version: catalogVersion, size_in_bytes: bytes.length,
    key: catalogPrefix + [id, hash(bytes), bytes.length, ref].join('-')});
  const first = entry(common, early, 'early'), last = entry(common, late, 'late');
  const selected = entry(specific, modern, 'modern');
  const filler = entry(common, 'f'.repeat(40), 'not requested');
  const rows = [{...last, ref: 'refs/pull/1/merge'}, {...last, version: 'old'}, {...last, size_in_bytes: 0},
    selected, first, entry(common, early, 'older'), ...Array(1816).fill(filler), last];
  const blobs = new Map([[first.key, 'early'], [last.key, 'late'], [selected.key, 'modern']]);
  const pages = [], lookups = [], downloads = [];
  let fault;
  environment(t, async (url, options) => {
    if (url.host === 'api.github.com') {
      const {key, page, ...params} = Object.fromEntries(url.searchParams);
      assert.deepEqual(params, {ref: protectedRef, per_page: '100', sort: 'created_at', direction: 'desc'});
      const id = key.slice(catalogPrefix.length, -1);
      assert.equal(key, catalogPrefix + id + '-');
      pages.push([id, Number(page)]);
      if (id === common && page === '2' && fault instanceof Response) return fault;
      const list = id === common ? rows : id === specific ? [selected] : [];
      return json({total_count: list.length, actions_caches: list.slice((page - 1) * 100, page * 100)});
    }
    if (url.host === 'results.test') {
      const request = JSON.parse(options.body);
      assert.equal(rpcMethod(url), 'GetCacheEntryDownloadURL');
      assert.deepEqual(request, {key: request.key, version: catalogVersion});
      assert.ok(blobs.has(request.key));
      lookups.push(request.key);
      if (fault === 'evicted') return json({ok: false});
      return json({ok: true, matched_key: request.key, signed_download_url: 'https://blob.test/' + request.key});
    }
    assert.equal(url.host, 'blob.test');
    const key = url.pathname.slice(1);
    downloads.push(key);
    return new Response(fault === 'corrupt' ? 'wrong' : blobs.get(key));
  });

  let invocation = 0;
  async function read(id, ref, key, failure) {
    const file = join(output, 'read.json');
    const dir = await mkdtemp(join(output, 'read-'));
    await writeFile(file, JSON.stringify(key ? {[id]: key} : [id]));
    await invoke(['get-catalog-base', file, dir, ...(ref ? [ref] : [])], failure);
    const artifact = join(dir, id + '.tar.gz');
    if (failure) {
      await assert.rejects(readFile(artifact), {code: 'ENOENT'});
      return;
    }
    const hit = JSON.parse(await readFile(join(dir, 'hits.json')))[id];
    if (hit) {
      const bytes = await readFile(artifact);
      assert.deepEqual(hit, {sha256: hash(bytes), bytes: bytes.length, source: ref ?? modern});
      assert.equal(bytes.toString(), blobs.get(key ?? downloads.at(-1)));
    } else await assert.rejects(readFile(artifact), {code: 'ENOENT'});
    return hit;
  }
  const refs = [early, late, modern, absent];
  const legacyPages = () => pages.filter(([id]) => id === common).map(([, page]) => page);
  const walk = Array.from({length: 19}, (_, i) => i + 1);
  const single = [];
  for (const ref of refs) single.push(await read(hash(ref), ref) ?? await read(common, ref));
  assert.deepEqual(legacyPages(), [1, ...walk, ...walk]);
  assert.equal(pages.length, 43);
  pages.length = lookups.length = downloads.length = 0;

  const shared = [];
  for (const ref of refs) shared.push(await read(hash(ref), ref));
  assert.deepEqual(lookups, [selected.key]);
  const request = join(output, 'requested.json'), result = join(output, 'keys.json');
  await writeFile(request, JSON.stringify({id: common, sources: [early, late, absent]}));
  const list = failure => invoke(['list-catalog-sources', request, result], failure);
  async function invoke(args, failure) {
    const argv = process.argv, status = process.exitCode, log = console.error;
    const errors = [];
    try {
      const action = new URL('./run.mjs', import.meta.url);
      process.argv = [argv[0], fileURLToPath(action), ...args];
      process.exitCode = 0;
      console.error = (...parts) => errors.push(format(...parts));
      action.searchParams.set('invocation', ++invocation);
      await import(action.href);
      assert.equal(process.exitCode, failure ? 1 : 0);
    } finally {
      process.argv = argv;
      process.exitCode = status;
      console.error = log;
    }
    if (failure) {
      assert.equal(errors.length, 1);
      assert.ok(errors[0].includes(failure), errors[0]);
      assert.doesNotMatch(errors[0], /private fixture body|test-read|test-runtime/);
    } else assert.deepEqual(errors, []);
  }
  await list();
  const keys = JSON.parse(await readFile(result));
  assert.deepEqual(keys, {[early]: first.key, [late]: last.key});
  for (const [i, ref] of refs.entries()) {
    if (keys[ref]) shared[i] = await read(common, ref, keys[ref]);
  }
  assert.deepEqual(shared, single);
  assert.deepEqual(legacyPages(), walk);
  assert.equal(pages.length, 23);
  assert.deepEqual(lookups, [selected.key, first.key, last.key]);
  assert.deepEqual(downloads, lookups);

  const fresh = entry(common, modern, 'fresh');
  blobs.set(fresh.key, 'fresh');
  rows.unshift(fresh);
  pages.length = 0;
  assert.equal((await read(common)).sha256, hash('fresh'));
  assert.deepEqual(legacyPages(), [1]);
  for (const [page, diagnostic] of [
    [new Response('private fixture body', {status: 403}), 'HTTP 403 (protected inventory page 2)'],
    [new Response('private fixture body', {status: 403, headers: {'x-ratelimit-remaining': '0'}}),
      'HTTP 403 (protected inventory page 2, x-ratelimit-remaining=0)'],
    [new Response('private fixture body', {status: 429, headers: {'retry-after': '60'}}),
      'HTTP 429 (protected inventory page 2, retry-after present)'],
    [json({actions_caches: ''}), 'Invalid protected inventory page 2'],
  ]) {
    fault = page;
    pages.length = 0;
    const before = lookups.length;
    await rm(result, {force: true});
    await list(diagnostic);
    await assert.rejects(readFile(result), {code: 'ENOENT'});
    assert.equal(lookups.length, before);
    assert.deepEqual(legacyPages(), [1, 2]);
  }
  await read(common, late, first.key, 'Invalid assigned report address');
  fault = 'evicted';
  await read(common, early, first.key, 'Listed protected catalog unavailable');
  fault = 'corrupt';
  await read(common, early, first.key, 'differs from its protected digest or size');
});

test('assigned cache addresses use exact lookups and keep only matching bytes', async t => {
  const ids = ['hit', 'evicted', 'wrong-key', 'corrupt'].map(hash);
  const assigned = Object.fromEntries(ids.map(id => [id, key(id)]));
  const seen = [];
  environment(t, async (url, options) => {
    if (url.host === 'results.test') {
      const request = JSON.parse(options.body);
      assert.equal(request.restore_keys, undefined);
      assert.equal(request.version, version);
      seen.push(request.key);
      if (request.key === key(ids[1])) return json({ok: false});
      return json({ok: true, matchedKey: request.key === key(ids[2]) ? key(ids[1]) : request.key,
                   signedDownloadUrl: 'https://blob.test/' + request.key});
    }
    assert.equal(url.host, 'blob.test');
    return new Response(url.pathname === '/' + key(ids[3]) ? Buffer.from('broken') : payload);
  });
  const output = await directory(t);
  await get(assigned, output, 'get-assigned');
  assert.deepEqual(seen.sort(), Object.values(assigned).sort());
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))), [ids[0]]);
  await assert.rejects(get({[ids[0]]: key(ids[1])}, output, 'get-assigned'), /Invalid assigned/);
  process.env.GITHUB_REF = 'refs/pull/123/merge';
  await assert.rejects(get(assigned, output, 'get-assigned'), /protected report publisher/);
});

test('large selection shares paginated protected inventory and requests only actual hits', async t => {
  const ids = Array.from({length: 140}, (_, i) => hash(String(i)));
  const pages = [];
  const requested = [];
  environment(t, async (url, options) => {
    if (url.host === 'api.github.com') {
      assert.equal(url.searchParams.get('key'), prefix);
      pages.push(url.searchParams.get('page'));
      return json({actions_caches: pages.length === 1 ? Array(100).fill(metadata(hash('other'))) : [metadata(ids[97])]});
    }
    if (url.host === 'results.test') {
      const request = JSON.parse(options.body);
      assert.equal(request.restore_keys, undefined);
      requested.push(request.key);
      return json({ok: true, matchedKey: request.key, signedDownloadUrl: 'https://blob.test/payload'});
    }
    return new Response(payload);
  });
  const output = await directory(t);
  await get(ids, output);
  assert.deepEqual(pages, ['1', '2']);
  assert.deepEqual(requested, [key(ids[97])]);
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))), [ids[97]]);
});

test('large pull requests read the protected addresses of their own inputs', async t => {
  const ids = Array.from({length: 140}, (_, i) => hash('pr-' + i));
  const [hit, shadow, corrupt, unavailable, wrongSize, wrongVersion] = ids;
  const laterHit = ids[19];
  const inputQueries = [];
  const requested = [];
  let wholeCatalogQueries = 0;
  const output = await directory(t);
  environment(t, async (url, options) => {
    if (url.host === 'api.github.com') {
      assert.equal(url.searchParams.get('ref'), protectedRef);
      const query = url.searchParams.get('key');
      if (query === prefix) {
        wholeCatalogQueries++;
        return new Response(null, {status: 403});
      }
      const id = query.slice(prefix.length, -1);
      assert.equal(query, prefix + id + '-');
      inputQueries.push(id);
      if (id === unavailable) return new Response(null, {status: 503});
      if (id === wrongSize) return json({actions_caches: [metadata(id, {size_in_bytes: 1})]});
      if (id === wrongVersion) return json({actions_caches: [metadata(id, {version: 'obsolete'})]});
      if (id === laterHit) {
        const checkpoint = JSON.parse(await readFile(join(output, 'hits.json')));
        assert.deepEqual(Object.keys(checkpoint), [hit]);
      }
      const rows = [hit, shadow, corrupt, laterHit].includes(id) ?
        [metadata(id, {ref: 'refs/pull/1/merge'}), metadata(id)] : [];
      return json({actions_caches: rows});
    }
    if (url.host === 'results.test') {
      const request = JSON.parse(options.body);
      assert.equal(request.restore_keys, undefined);
      requested.push(request.key);
      const matchedKey = request.key === key(shadow) ? key(shadow, 'f'.repeat(64)) : request.key;
      return json({ok: true, matchedKey, signedDownloadUrl: 'https://blob.test/' + matchedKey});
    }
    return new Response(url.pathname === '/' + key(corrupt) ? Buffer.from('broken') : payload);
  });
  process.env.GITHUB_EVENT_NAME = 'pull_request';
  await get(ids, output);
  assert.equal(wholeCatalogQueries, 0);
  assert.deepEqual(inputQueries.sort(), [...ids].sort());
  assert.deepEqual(requested.sort(), [hit, shadow, corrupt, laterHit].map(id => key(id)).sort());
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))).sort(), [hit, laterHit].sort());
});

test('final report lanes compare input count with catalog pages and checkpoint completed batches', async t => {
  const inputs = Array.from({length: 169}, (_, i) => hash('final-' + i));
  const output = await directory(t);
  let count = 100656, limited = false;
  const catalogPages = [], requested = [];
  const wanted = inputs[0];
  environment(t, async (url, options) => {
    if (url.host === 'api.github.com') {
      const query = url.searchParams.get('key');
      const page = Number(url.searchParams.get('page'));
      if (query === prefix) {
        catalogPages.push(page);
        const rows = page === 1 ? Array.from({length: 100}, () => metadata(wanted)) : [];
        return json({total_count: count, actions_caches: rows});
      }
      const id = query.slice(prefix.length, -1);
      requested.push(id);
      if (limited && id === inputs[16]) {
        const hits = JSON.parse(await readFile(join(output, 'hits.json')));
        assert.deepEqual(Object.keys(hits), [wanted]);
        return new Response(null, {status: 429});
      }
      if (id === inputs[1]) return new Response(null, {status: 500});
      if (id === inputs[2]) return new Response(null, {status: 404});
      return json({actions_caches: id === wanted ? [metadata(id)] : []});
    }
    if (url.host === 'results.test') {
      assert.deepEqual(JSON.parse(options.body), {key: key(wanted), version});
      return json({ok: true, matched_key: key(wanted), signed_download_url: 'https://blob.test/report'});
    }
    return new Response(payload);
  });
  process.env.INPUT_OPERATION = 'finalize-lane';
  await get(inputs, output);
  assert.deepEqual(catalogPages, [1]);
  assert.deepEqual(new Set(requested), new Set(inputs));
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))), [wanted]);
  catalogPages.length = requested.length = 0;
  limited = true;
  await get(inputs, output);
  assert.ok(requested.includes(inputs[16]));
  assert.ok(requested.length <= 32);
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))), [wanted]);
  catalogPages.length = requested.length = 0;
  count = 100;
  await get(inputs, output);
  assert.deepEqual(catalogPages, [1, 2]);
  assert.deepEqual(requested, []);
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))), [wanted]);
});

test('a large pull request stops at its first valid protected row on a full page', async t => {
  const ids = Array.from({length: 129}, (_, i) => hash('paged-pr-' + i));
  const id = ids[0];
  const pagedKey = prefix + id + '-';
  const pages = [], downloads = [];
  environment(t, async (url, options) => {
    if (url.host === 'api.github.com') {
      const query = url.searchParams.get('key');
      if (query !== pagedKey) return json({total_count: 0, actions_caches: []});
      const page = Number(url.searchParams.get('page'));
      pages.push(page);
      const rows = Array.from({length: page === 1 ? 100 : 1}, () => metadata(id));
      return json({total_count: 101, actions_caches: rows});
    }
    if (url.host === 'results.test') {
      const {key: requested} = JSON.parse(options.body);
      downloads.push(requested);
      return json({ok: true, matchedKey: requested, signedDownloadUrl: 'https://blob.test/payload'});
    }
    return new Response(payload);
  });
  process.env.GITHUB_EVENT_NAME = 'pull_request';
  const output = await directory(t);
  await get(ids, output);
  assert.deepEqual(pages, [1]);
  assert.deepEqual(downloads, [key(id)]);
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))), [id]);
});

for (const stop of ['short page', 'HTTP 429']) {
  test('prefetch keeps newest-first results through the first ' + stop, async t => {
    const ids = Array.from({length: 140}, (_, i) => hash(String(i)));
    const order = [], requests = [], downloads = [];
    const olderKey = key(ids[0]).slice(0, -40) + 'd'.repeat(40);
    const full = row => [row, ...Array(99).fill(metadata(hash('unwanted')))];
    let finishSecond;
    const waitForThird = new Promise(resolve => { finishSecond = resolve; });
    environment(t, async (url, options) => {
      if (url.host === 'api.github.com') {
        const page = Number(url.searchParams.get('page'));
        requests.push(page);
        let rows;
        if (page === 1) rows = full(metadata(hash('other')));
        else if (page === 2) {
          await waitForThird;
          rows = full(metadata(ids[0]));
        } else if (page === 3) {
          finishSecond();
          rows = full(metadata(ids[0], {key: olderKey}));
        } else if (page === 4 && stop === 'HTTP 429') {
          return new Response(null, {status: 429, headers: {'retry-after': '60'}});
        } else {
          rows = [metadata(page === 4 ? ids[1] : ids[2])];
        }
        order.push(page);
        return json({total_count: 900, actions_caches: rows});
      }
      if (url.host === 'results.test') {
        const {key} = JSON.parse(options.body);
        downloads.push(key);
        return json({ok: true, matchedKey: key, signedDownloadUrl: 'https://blob.test/payload'});
      }
      return new Response(payload);
    });
    const output = await directory(t);
    await get(ids, output);
    assert.deepEqual(requests, [1, 2, 3, 4, 5]);
    assert.ok(order.indexOf(3) < order.indexOf(2));
    const expected = stop === 'short page' ? ids.slice(0, 2) : [ids[0]];
    assert.deepEqual(downloads.sort(), expected.map(id => key(id)).sort());
    assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))).sort(), expected.sort());
  });
}

test('one assigned compiler unit survives a transient HTTP 500 downloading its bytes', async t => {
  const output = await directory(t);
  const id = hash('compiler-backed unit');
  const key = unitKey(id);
  let lookups = 0, downloads = 0;
  environment(t, async (url, options) => {
    if (url.host === 'blob.test') {
      if (++downloads === 1) return new Response(null, {status: 500, headers: {'retry-after': '0'}});
      return new Response(payload);
    }
    assert.equal(rpcMethod(url), 'GetCacheEntryDownloadURL');
    assert.deepEqual(JSON.parse(options.body), {key, version: unitVersion});
    lookups++;
    return json({ok: true, matched_key: key, signed_download_url: 'https://blob.test/read'});
  });
  await get({[id]: key}, output, 'get-assigned', unitCache);
  assert.deepEqual(await readFile(join(output, id + '.tar.gz')), payload);
  assert.deepEqual(Object.keys(JSON.parse(await readFile(join(output, 'hits.json')))), [id]);
  assert.equal(lookups, 1);
  assert.equal(downloads, 2);
});

test('only the protected report workflow can reserve, upload and finalize report unit bytes', async t => {
  const id = hash('id');
  const existing = hash('existing');
  const finalized = [];
  const uploads = [];
  let throttledUpload = false;
  let reservations = 0;
  let finalizeAttempts = 0;
  environment(t, async (url, options) => {
    if (url.host === 'blob.test') {
      if (url.pathname === '/existing') return new Response(payload);
      assert.equal(options.method, 'PUT');
      assert.equal(options.headers['x-ms-blob-type'], 'BlockBlob');
      assert.equal(options.headers['Content-Length'], String(payload.length));
      assert.equal(options.headers.Authorization, undefined);
      if (!throttledUpload) {
        throttledUpload = true;
        assert.deepEqual(Buffer.from(await new Response(options.body).arrayBuffer()), payload);
        return new Response(null, {status: 429, headers: {'retry-after': '0'}});
      }
      uploads.push(Buffer.from(await new Response(options.body).arrayBuffer()));
      return new Response(null, {status: 201});
    }
    const request = JSON.parse(options.body);
    assert.equal(request.version, unitVersion);
    assert.equal(options.headers.Authorization, 'Bearer test-runtime');
    switch (rpcMethod(url)) {
      case 'GetCacheEntryDownloadURL':
        return request.key === unitKey(existing)
          ? json({ok: true, matched_key: request.key, signed_download_url: 'https://blob.test/existing'})
          : json({ok: false});
      case 'CreateCacheEntry':
        assert.deepEqual(JSON.parse(await readFile(receipt)), [existing]);
        reservations++;
        return json({ok: true, signed_upload_url: 'https://blob.test/upload'});
      case 'FinalizeCacheEntryUpload':
        if (++finalizeAttempts === 1) return new Response(null, {status: 429, headers: {'retry-after': '0'}});
        finalized.push(request);
        return json({ok: true});
      default: throw Error('unexpected RPC');
    }
  });
  process.env.INPUT_OPERATION = 'publish';
  let tick = 0;
  t.mock.method(performance, 'now', () => (tick += 31000));
  const logged = t.mock.method(console, 'log', () => {});
  const output = await directory(t);
  const path = join(output, 'test.tar.gz');
  await writeFile(path, payload);
  const row = {id, sha256: hash(payload), source, bytes: payload.length, path, verify_existing: true};
  const receipt = join(output, 'confirmed.json');
  await assert.rejects(put([row]), TypeError);
  await put([{...row, id: hash('bad'), path: join(output, 'absent')}, {...row, id: existing}, row], receipt);
  assert.equal(throttledUpload, true);
  assert.equal(reservations, 1);
  assert.equal(finalizeAttempts, 2);
  assert.deepEqual(JSON.parse(await readFile(receipt)), [existing, id].sort());
  assert.deepEqual(uploads, [payload]);
  const lines = logged.mock.calls.map(call => call.arguments[0]);
  const updates = lines.filter(line => line.startsWith('Report Actions Cache upload progress '));
  assert.equal(updates.length, 3);
  const totals = JSON.parse(updates.at(-1).slice(updates.at(-1).indexOf('{')));
  assert.deepEqual(totals, {requested: 3, saved: 1, existing: 1, unavailable: 1});
  assert.deepEqual(finalized, [{key: unitKey(id), version: unitVersion, size_bytes: String(payload.length)}]);
  process.env.GITHUB_REF = 'refs/pull/1/merge';
  await assert.rejects(put([row]), /protected report publisher/);
  assert.equal(uploads.length, 1);
});

test('interrupted blob transfer reuses the reservation; contenders confirm only readable identical bytes', async t => {
  const output = await directory(t);
  const path = join(output, 'payload');
  await writeFile(path, payload);
  const row = {id: hash('contended'), sha256: hash(payload), source, bytes: payload.length, path};
  let reserve = 0, uploads = 0, finalized = false, corrupt = false;
  let notifyCompetingWrite;
  const competingWrite = new Promise(resolve => { notifyCompetingWrite = resolve; });
  let notifyReserved;
  const reserved = new Promise(resolve => { notifyReserved = resolve; });
  environment(t, async (url, options) => {
    if (url.host === 'blob.test') {
      if (url.pathname === '/read') return new Response(corrupt ? Buffer.from('xxxxxx') : payload);
      assert.deepEqual(Buffer.from(await new Response(options.body).arrayBuffer()), payload);
      if (++uploads === 1) throw new TypeError('fetch failed', {cause: {code: 'ECONNRESET'}});
      return new Response(null, {status: 201});
    }
    switch (rpcMethod(url)) {
      case 'GetCacheEntryDownloadURL':
        return finalized ? json({ok: true, matched_key: unitKey(row.id), signed_download_url: 'https://blob.test/read'})
          : json({ok: false});
      case 'CreateCacheEntry':
        if (++reserve === 1) {
          notifyReserved();
          await competingWrite;
          return json({ok: true, signed_upload_url: 'https://blob.test/write'});
        }
        notifyCompetingWrite();
        return new Response(null, {status: 409});
      case 'FinalizeCacheEntryUpload':
        finalized = true;
        return new Response(null, {status: 409});
      default: throw Error('unexpected RPC');
    }
  });
  const logged = t.mock.method(console, 'log', () => {});
  const first = join(output, 'first'), second = join(output, 'second');
  const owner = put([row], first);
  await reserved;
  await put([row], second);
  assert.deepEqual(JSON.parse(await readFile(second)), []);
  await owner;
  assert.deepEqual(JSON.parse(await readFile(first)), [row.id]);
  assert.equal(reserve, 2);
  assert.equal(uploads, 2);
  corrupt = true;
  await put([{...row, verify_existing: true}], second);
  assert.deepEqual(JSON.parse(await readFile(second)), []);
  await put([row], first);
  assert.deepEqual(JSON.parse(await readFile(first)), []);
  const lines = logged.mock.calls.map(call => call.arguments[0]);
  assert.ok(lines.includes('Report Actions Cache reserve HTTP 409 for input ' + row.id));
  assert.ok(lines.includes('Report Actions Cache finalize HTTP 409 for input ' + row.id));
});

let reportInvocation = 0;
const reportScript = fileURLToPath(new URL('./run.mjs', import.meta.url));
const reportRoot = join(fileURLToPath(new URL('.', import.meta.url)), '../../..');

function mockCommands(t, spawn, exec = () => assert.fail('unexpected tool lookup')) {
  t.mock.method(childProcess, 'spawn', spawn);
  t.mock.method(childProcess, 'execFileSync', exec);
  syncBuiltinESMExports();
  t.after(() => {
    t.mock.restoreAll();
    syncBuiltinESMExports();
  });
}

async function runReport(env, args = [], runner) {
  const {argv, env: previous, exitCode} = process;
  const stdout = Object.getOwnPropertyDescriptor(process, 'stdout');
  const {log, error, warn} = console;
  const chunks = [], errors = [];
  const sink = runner ?? new Writable({
    write(chunk, encoding, done) { chunks.push(chunk); done(); }
  });
  try {
    process.argv = [process.execPath, reportScript, ...args];
    process.env = {...env};
    process.exitCode = 0;
    Object.defineProperty(process, 'stdout', {value: sink, configurable: true});
    console.log = (...args) => sink.write(format(...args) + '\n');
    console.error = console.warn = (...args) => errors.push(format(...args) + '\n');
    await import('./run.mjs?report-test=' + ++reportInvocation);
    return {status: process.exitCode, stdout: Buffer.concat(chunks), stderr: errors.join('')};
  } finally {
    Object.defineProperty(process, 'stdout', stdout);
    Object.assign(process, {argv, env: previous, exitCode});
    Object.assign(console, {log, error, warn});
  }
}

test('read the compiler SDK envelope without a compiler write or filesystem extraction', async t => {
  const root = await directory(t);
  const member = 'build/lean-cache/shards/compiler-checkpoints/unit';
  const id = hash('unit-id'), sha = hash(payload), size = String(payload.length);
  const key = ['lean-compiler-unit-v1', id, sha, size].join('-');
  const destination = join(root, 'verified');
  // Each fixture entry fits in one header and one data block.
  function entry(name, type, data) {
    const block = Buffer.alloc(1024);
    block.write(name);
    block.write(['0000644', '0000000', '0000000', ''].join('\0'), 100);
    block.write(data.length.toString(8).padStart(11, '0') + '\0', 124);
    block.write('00000000000\0        ' + type, 136);
    block.write('ustar\0' + '00', 257);
    const sum = block.reduce((total, byte) => total + byte, 0);
    block.write(sum.toString(8).padStart(6, '0') + '\0 ', 148);
    data.copy(block, 512);
    return block;
  }
  function envelope(bytes) {
    return Buffer.concat([
      entry('PaxHeaders/long', 'x', Buffer.from('138 path=' + 'x'.repeat(128) + '\n')),
      entry('long', '0', Buffer.from('decoy')),
      entry('PaxHeaders/unit', 'x', Buffer.from((member.length + 9) + ' path=' + member + '\n')),
      entry(member, '0', bytes), Buffer.alloc(1024 * 1024)
    ]);
  }
  const good = envelope(payload), broken = Buffer.from('broken'), bad = envelope(broken);
  let archive = zstdCompressSync(good);
  let extracted = payload, tarExit = 0, killed = 0;
  const received = [];
  mockCommands(t, (command, args, options) => {
    assert.equal(command, 'tar');
    assert.deepEqual(args, ['--ignore-zeros', '-xOf', '-', '--', member]);
    assert.deepEqual(options, {stdio: ['pipe', 'pipe', 'ignore']});
    const child = new EventEmitter(), chunks = [];
    child.stdout = new PassThrough();
    child.stdin = new Writable({
      write(chunk, encoding, done) { chunks.push(chunk); done(); },
      final(done) {
        received.push(Buffer.concat(chunks));
        child.stdout.end(extracted);
        done();
        child.emit('close', tarExit);
      }
    });
    child.kill = () => {
      killed++;
      child.stdout.destroy();
      child.emit('close', null);
    };
    return child;
  });
  let lookups = 0, downloads = 0;
  let matchedKey = key;
  let present = true;
  environment(t, async (url, options) => {
    if (url.host === 'blob.test') {
      if (++downloads === 1) return new Response(null, {status: 503, headers: {'retry-after': '0'}});
      if (downloads === 2) {
        const broken = new ReadableStream({start(controller) {
          controller.enqueue(archive.subarray(0, 8));
          controller.error(Object.assign(new Error('Premature close'), {code: 'ERR_STREAM_PREMATURE_CLOSE'}));
        }});
        return new Response(broken);
      }
      return new Response(archive);
    }
    const request = JSON.parse(options.body);
    assert.equal(rpcMethod(url), 'GetCacheEntryDownloadURL');
    assert.deepEqual(request, {version: hash(member + '|zstd-without-long|1.0'), key, restore_keys: [key + '-retry-']});
    if (++lookups === 1) return new Response(null, {status: 503, headers: {'retry-after': '0'}});
    if (!present) return json({ok: false});
    return json({ok: true, matched_key: matchedKey, signed_download_url: 'https://blob.test/unit'});
  });
  assert.equal(await compilerUnit(id, sha, size, destination), true);
  assert.equal(lookups, 2);
  assert.equal(downloads, 3);
  assert.equal(killed, 1);
  assert.deepEqual(received, [good]);
  assert.deepEqual(await readFile(destination), payload);
  matchedKey = key + '-retry-0123456789abcdef';
  assert.equal(await compilerUnit(id, sha, size, destination), true);
  assert.deepEqual(await readFile(destination), payload);
  matchedKey = key + '-retry-invalid';
  assert.equal(await compilerUnit(id, sha, size, destination), false);
  matchedKey = key;
  archive = zstdCompressSync(bad);
  extracted = broken;
  await assert.rejects(compilerUnit(id, sha, size, destination), /digest or size/);
  assert.equal(downloads, 5);
  assert.deepEqual(await readFile(destination), payload);
  present = false;
  assert.equal(await compilerUnit(id, sha, size, destination), false);
  assert.equal(lookups, 6);
  assert.equal(downloads, 5);
  assert.deepEqual(received, [good, good, bad]);
  const args = ['compiler-unit', id, sha, size, destination];
  const hit = url => url.host === 'blob.test' ? new Response(archive) :
    json({ok: true, matched_key: key, signed_download_url: 'https://blob.test/unit'});
  for (const [fetch, status, diagnostic] of [
    [hit, 65, /digest or size/],
    [() => json({ok: false}), 4, /^$/],
    [() => new Response(null, {status: 429, headers: {'retry-after': '121'}}), 2, /HTTP 429/]
  ]) {
    globalThis.fetch.mock.mockImplementation(fetch);
    const read = await runReport(process.env, args);
    assert.equal(read.status, status, read.stderr);
    assert.match(read.stderr, diagnostic);
    assert.deepEqual(await readFile(destination), payload);
  }

  // An exception outside the action promise must terminate only the isolated JS thread.
  const fault = `
    import childProcess from 'node:child_process';
    import {syncBuiltinESMExports} from 'node:module';
    import {pathToFileURL} from 'node:url';
    childProcess.spawn = childProcess.execFileSync = () => { throw Error('unexpected command'); };
    syncBuiltinESMExports();
    globalThis.fetch = () => {
      process.nextTick(() => { throw Error('interrupted runtime'); });
      return new Promise(() => {});
    };
    await import(pathToFileURL(process.argv[1]));
  `;
  const thread = new Worker(new URL('data:text/javascript,' + encodeURIComponent(fault)), {
    argv: [reportScript, ...args], execArgv: []
  });
  let interruption;
  thread.once('error', error => { interruption = error; });
  assert.equal(await new Promise(resolve => thread.once('exit', resolve)), 1);
  assert.equal(interruption?.message, 'interrupted runtime');
  assert.deepEqual(await readFile(destination), payload);

  archive = zstdCompressSync(good);
  extracted = payload;
  globalThis.fetch.mock.mockImplementation(hit);
  tarExit = 2;
  const rejected = await runReport(process.env, args);
  assert.equal(rejected.status, 65);
  assert.match(rejected.stderr, /Invalid compiler SDK archive/);
  assert.deepEqual(await readFile(destination), payload);
  tarExit = 0;
  assert.equal((await runReport(process.env, args)).status, 0);
  assert.deepEqual(received, [good, good, bad, bad, good, good]);
  assert.deepEqual(await readdir(root), ['verified']);
  assert.deepEqual(await readFile(destination), payload);
  const calls = globalThis.fetch.mock.callCount();
  process.env.GITHUB_REF = 'refs/pull/1/merge';
  await assert.rejects(compilerUnit(id, sha, size, destination), /protected report publisher/);
  assert.equal(globalThis.fetch.mock.callCount(), calls);
  assert.equal(childProcess.spawn.mock.callCount(), 7);
  assert.equal(childProcess.execFileSync.mock.callCount(), 0);
});

test('report action requires and rechecks the owner of bounded work', async t => {
  environment(t, () => { throw Error('unexpected network access'); });
  const dir = '/workspace';
  const runtime = join(dir, 'runtime');
  const worker = join(dir, 'report-worker');
  const script = fileURLToPath(new URL('./run.mjs', import.meta.url));
  const profiles = fileURLToPath(new URL('../../../Meta', import.meta.url));
  const tools = {
    'report-publisher-facts': ['trureturing-compiled-judge-runtime', 'RUNTIME'],
    'module-report-plan': ['trureturing-compiler-publication', 'TARGETS', 'trureturing-compiler-cache'],
    'compiler-pin': ['trureturing-compiler-publication', 'COMPILER'],
    'ci-unit-definition': ['trureturing-scribe', 'SCRIBE', 'trureturing-scribe-lean-inputs'],
  };
  const installed = `Usage: trureturing-compiled-judge-runtime REPORT_COMMAND
    JSON commands: report-publisher-bindings report-fact-inputs report-assigned-facts report-frontiers
    report-compose-facts report-archive-checks report-shard report-conflicts report-traces report-early-groups
    report-fingerprint report-source report-install report-row report-unit-row report-unit-writes
    report-backfill-units report-publication report-dispatch report-workers report-worker-owner report-wave
    report-lanes report-owner-lanes report-paired-shard report-prebuilt-misses report-repair-missing
    report-repair-members report-ready-wave report-address-page report-group-reads report-plan-job
    report-plan-source report-session report-phase report-writer report-plan-artifact report-hash-stream
    report-index report-owners report-projections`.split(/\s+/);
  const without = name => [...installed.filter(word => word !== name), name + '-old'];
  let words, reply;
  const execute = t.mock.method(childProcess, 'execFileSync', (command, args, {env, encoding, input}) => {
    if (command === runtime) {
      assert.equal(encoding, 'utf8');
      if (args[0] === '--help') {
        assert.deepEqual(args, ['--help']);
        assert.equal(input, undefined);
        return '  ' + words.join('\n\t') + '\n';
      }
      assert.deepEqual(args, ['report-publisher-bindings']);
      assert.deepEqual(JSON.parse(input), [env.INPUT_OPERATION, words, env.REPORT_PUBLISHED_BACKFILL === 'true']);
      if (reply instanceof Error) throw reply;
      return typeof reply === 'string' ? reply : JSON.stringify(reply);
    }
    assert.equal(command, 'mise');
    const profile = args[1];
    assert.equal(env.MISE_CEILING_PATHS, profiles);
    assert.equal(env.MISE_TRUSTED_CONFIG_PATHS, profile);
    const [name, key, tool = name] = tools[basename(profile)];
    const id = 'http:' + tool;
    const request = args[2] === 'install' ? ['install', id] : ['which', name, '--tool', id];
    assert.deepEqual(args, ['-C', join(profiles, basename(profile)), ...request]);
    if (key !== 'RUNTIME' && !env[key]) throw Error('missing tool');
    return args[2] === 'install' ? '' : env[key] + '\n';
  });

  const calls = [];
  t.mock.method(childProcess, 'spawn', (command, args, {env, stdio}) => {
    assert.deepEqual(stdio, ['inherit', 'pipe', 'inherit']);
    assert.equal(env.ACTIONS_RUNTIME_TOKEN, 'test-runtime');
    assert.equal(env.LEAN_REPORT_CACHE_BRIDGE, script);
    for (const key of reply.set) assert.equal(env['TRURETURING_REPORT_' + key], runtime, key);
    for (const key of reply.clear) assert.equal(env['TRURETURING_REPORT_' + key], undefined, key);
    assert.equal(env.TRURETURING_REPORT_TARGETS, join(dir, 'compiler'));
    assert.equal(env.TRURETURING_REPORT_COMPILER, reply.compiler ? join(dir, 'pin') : undefined);
    assert.equal(env.TRURETURING_REPORT_SCRIBE, reply.scribe ? join(dir, 'scribe') : undefined);
    if (command === worker) {
      const plans = join(dir, 'report-progress');
      const task = env.INPUT_OPERATION === 'publish'
        ? ['work', '--plan', join(plans, 'report-plan.json'), '--compiler-plan', join(plans, 'module-plan.json'),
          '--lane', '0', '--parent-run', '57', '--parent-attempt', '2']
        : ['cache-final-lane', '--plan', join(dir, 'module-plan.json'), '--lane', '2'];
      assert.deepEqual(args, ['--host-root', dir, 'report-worker', 'run',
        fileURLToPath(new URL('../../scripts/report_progress.py', import.meta.url)), ...task]);
      calls.push('pinned report worker');
      args = args.slice(4);
    } else {
      assert.equal(command, 'python3');
      assert.equal(args[0], '-B');
      args = args.slice(1);
    }
    calls.push([basename(args[0]), ...args.slice(1, 2)].join(' '));
    const child = new EventEmitter();
    child.stdout = Readable.from([]);
    queueMicrotask(() => child.emit('close', 0));
    return child;
  });
  syncBuiltinESMExports();
  t.after(() => {
    t.mock.restoreAll();
    syncBuiltinESMExports();
  });

  let sequence = 0;
  const error = t.mock.method(console, 'error', () => {});
  async function invoke(environment, response, failure, help = installed) {
    words = help;
    reply = response;
    execute.mock.resetCalls();
    childProcess.spawn.mock.resetCalls();
    const {argv, env, exitCode} = process;
    calls.length = 0;
    error.mock.resetCalls();
    try {
      process.argv = [process.execPath, script];
      process.env = environment;
      process.exitCode = 0;
      await import('./run.mjs?publisher=' + ++sequence);
      const message = error.mock.calls[0]?.arguments[0] ?? '';
      assert.equal(process.exitCode, failure ? 1 : 0, message);
      if (failure) {
        assert.match(message, failure);
        assert.equal(childProcess.spawn.mock.callCount(), 0);
      }
      const probes = execute.mock.calls.filter(call => call.arguments[0] === runtime);
      assert.deepEqual(probes.map(call => call.arguments[1]), response === undefined
        ? [] : [['--help'], ['report-publisher-bindings']]);
      return calls.join('\n');
    } finally {
      Object.assign(process, {argv, env, exitCode});
    }
  }

  const env = {...process.env, RUNNER_TEMP: dir, GITHUB_WORKSPACE: dir, PARENT_RUN: '57', PARENT_ATTEMPT: '2',
    LANE: '0', MODULE_LANE: '2', RUNTIME: runtime, TRURETURING_REPORT_WORKER_RUNTIME: worker,
    TARGETS: join(dir, 'compiler'), COMPILER: join(dir, 'pin'), SCRIBE: join(dir, 'scribe')};
  const roles = ['UNIT_ROW', 'UNIT_WRITES', 'BACKFILL_UNITS', 'LANES', 'OWNER_LANES', 'PUBLICATION', 'REPAIR',
    'FACT_INPUTS', 'ARCHIVE', 'SHARD', 'CONFLICTS', 'TRACE', 'FINGERPRINT', 'SOURCE', 'INSTALL', 'ROW',
    'PAIRED_SHARD', 'HASH_STREAM', 'INDEX', 'OWNERS', 'PROJECTIONS', 'DISPATCH', 'PHASE', 'PLAN', 'SESSION',
    'WORKER_OWNER', 'WAVE', 'READY_WAVE', 'ASSIGNED_FACTS', 'COMPOSER'];
  for (const key of [...roles, 'TARGETS', 'COMPILER', 'SCRIBE']) env['TRURETURING_REPORT_' + key] = 'ambient';

  function fixture(keys, compiler = false, scribe = false) {
    const set = keys.split(' ');
    return {set, clear: roles.filter(key => !set.includes(key)), compiler, scribe};
  }
  const facts = 'PUBLICATION FACT_INPUTS ARCHIVE SHARD CONFLICTS TRACE FINGERPRINT SOURCE INSTALL ROW';
  const index = 'HASH_STREAM INDEX OWNERS PROJECTIONS';
  const paired = `${facts} PAIRED_SHARD ${index}`;
  const backfill = fixture(`UNIT_ROW BACKFILL_UNITS LANES OWNER_LANES ${paired} COMPOSER`, true, true);
  const publish = fixture(`UNIT_ROW UNIT_WRITES LANES ${paired} WORKER_OWNER WAVE COMPOSER`);
  const final = fixture('UNIT_ROW PUBLICATION REPAIR');
  for (const [op, owner, response, expected] of [
    ['coordinate', '', fixture(`UNIT_ROW LANES OWNER_LANES ${paired} DISPATCH PHASE PLAN SESSION READY_WAVE`, true),
      'report_coordinator.py coordinate'],
    ['finalize-lane', '', final, 'pinned report worker\nreport_progress.py cache-final-lane'],
    ['backfill', '', backfill, 'report_cache_backfill.py --source'],
    ['reuse', '41', fixture(`UNIT_ROW UNIT_WRITES ${facts} ${index} WORKER_OWNER ASSIGNED_FACTS COMPOSER`),
      'report_coordinator.py verify\nreport_progress_reuse.py'],
    ['publish', '41', publish, 'report_coordinator.py verify\npinned report worker\nreport_progress.py work'],
  ]) {
    const invocation = {...env, INPUT_OPERATION: op, OWNER_RUN: owner, REPORT_PUBLISHED_BACKFILL: 'false'};
    assert.equal(await invoke(invocation, response), expected);
    if (owner) {
      await invoke({...invocation, OWNER_RUN: ''}, undefined, /requires an owner run/);
      assert.equal(execute.mock.callCount(), 0);
    }
    if (op === 'publish' || op === 'finalize-lane') {
      await invoke({...invocation, TRURETURING_REPORT_WORKER_RUNTIME: ''}, undefined,
        /requires TRURETURING_REPORT_WORKER_RUNTIME/);
      assert.equal(execute.mock.callCount(), 0);
    }
  }
  const unpaired = fixture(`UNIT_ROW LANES OWNER_LANES ${facts} ${index} DISPATCH PHASE PLAN SESSION READY_WAVE`, true);
  assert.equal(await invoke({...env, INPUT_OPERATION: 'coordinate'}, unpaired, undefined,
    [...without('report-paired-shard'), 'report-unit-row']), 'report_coordinator.py coordinate');
  const withoutCompiler = {...env, INPUT_OPERATION: 'backfill', REPORT_PUBLISHED_BACKFILL: 'false', COMPILER: ''};
  await invoke(withoutCompiler, backfill, /compiler-pin/);
  assert.equal(await invoke({...withoutCompiler, REPORT_PUBLISHED_BACKFILL: 'true'}, {...backfill, compiler: false}),
    'report_cache_backfill.py --source');
  await invoke({...env, INPUT_OPERATION: 'coordinate', RUNTIME: ''}, undefined, /Missing publisher facts runtime/);
  const workerEnv = {...env, INPUT_OPERATION: 'publish', OWNER_RUN: '41'};
  await invoke({...workerEnv, GITHUB_REF_PROTECTED: 'false'}, undefined, /protected report publisher/);
  assert.equal(execute.mock.callCount(), 0);
  await invoke({...env, INPUT_OPERATION: 'coordinate'}, {missing: 'report-plan-job'},
    /Report publisher coordinate requires report-plan-job$/, without('report-plan-job'));
  await invoke(workerEnv, {missing: 'report-worker-owner'},
    /Report publisher publish requires report-worker-owner$/, without('report-worker-owner'));
  await invoke(workerEnv, new Error('binding command failed'), /binding command failed/);
  for (const bad of ['{', null, {}, {...publish, missing: 'report-unit-row'}, {...publish, compiler: 1},
    {...publish, scribe: 'false'}, {...publish, set: [], clear: roles},
    {...publish, set: 'UNIT_ROW'}, {...publish, clear: publish.clear.slice(1)},
    {...publish, clear: [...publish.clear, 'UNIT_ROW']}, {...publish, set: ['WORKER_RUNTIME', ...publish.set.slice(1)]}]) {
    await invoke(workerEnv, bad, /Invalid Report publisher bindings/);
  }
});

test('report restore streams complete worker output through a backpressured runner pipe', {timeout: 10_000}, async t => {
  const root = reportRoot, runtime = 'trureturing-compiled-judge-runtime';
  const names = Array.from({length: 65_536}, (_, i) => 'D5.Module' + String(i).padStart(5, '0'));
  const output = Buffer.from(JSON.stringify({restored_module_names: names}) + '\n');
  const expected = Buffer.concat([Buffer.from('worker started\n'), output, Buffer.from('worker finished\n')]);
  const fetch = t.mock.method(globalThis, 'fetch', () => assert.fail('unexpected network access'));
  let worker;
  mockCommands(t, (command, args, {env, stdio}) => {
    assert.equal(command, 'mise');
    assert.deepEqual(args, ['-C', join(root, 'Meta/pr-report-restore'), 'exec', 'http:' + runtime,
      '--', '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-pr-reports', 'fixture']);
    assert.deepEqual(stdio, ['inherit', 'pipe', 'inherit']);
    assert.equal(env.LEAN_MODULE_ACTIONS_CACHE, '0');
    assert.equal(env.MISE_ACTIVATE_AGGRESSIVE, '1');
    return worker;
  });

  for (const [workerExit, actionExit] of [[0, 0], [7, 1]]) {
    const resume = Promise.withResolvers();
    const chunks = [], checkpoints = [];
    let produced = 0, closed = false;
    worker = new EventEmitter();
    worker.stdout = Readable.from((async function* () {
      yield Buffer.from('worker started\n');
      console.error('worker writing');
      // Wait for the runner to consume the greeting before writing the large result.
      await resume.promise;
      for (let i = 0; i < output.length; i += 32768) {
        const chunk = output.subarray(i, i + 32768);
        produced += chunk.length;
        yield chunk;
      }
      yield Buffer.from('worker finished\n');
    })(), {objectMode: false, highWaterMark: 16384});
    worker.stdout.once('end', () => {
      closed = true;
      worker.emit('close', workerExit);
    });
    const runner = new Writable({
      highWaterMark: 1,
      write(chunk, encoding, done) {
        chunks.push(chunk);
        if (chunks.length === 1) resume.resolve();
        if (chunks.length !== 2 && !chunk.toString().endsWith('worker finished\n')) return done();
        // Hold the write callback across an event loop turn, including after worker exit.
        setImmediate(() => {
          checkpoints.push({draining: runner.writableNeedDrain, paused: worker.stdout.isPaused(), produced, closed});
          done();
        });
      }
    });
    const restore = await runReport({...process.env, INPUT_OPERATION: 'restore-pr-reports',
      GITHUB_EVENT_NAME: 'pull_request', 'INPUT_REPORT-SELECTION': 'fixture'}, [], runner);
    assert.deepEqual(chunks[0], Buffer.from('worker started\n'));
    assert.equal(checkpoints.length, 2, 'action must wait for both blocked writes');
    const [body, tail] = checkpoints;
    assert.ok(body.draining && body.paused && !body.closed);
    assert.ok(body.produced > 0 && body.produced < output.length);
    assert.ok(tail.draining && tail.closed);
    assert.equal(tail.produced, output.length);
    const stdout = Buffer.concat(chunks);
    assert.equal(restore.status, actionExit, `${stdout.length} stdout bytes\n${restore.stderr}`);
    assert.equal(restore.stderr, 'worker writing\n' +
      (workerExit ? `Report cache operation failed: Report worker exited with ${workerExit}\n` : ''));
    assert.equal(stdout.length, expected.length);
    assert.ok(stdout.equals(expected), 'worker stdout bytes differ');
    assert.equal(runner.listenerCount('error'), 0);
  }
  assert.equal(childProcess.spawn.mock.callCount(), 2);
  assert.equal(childProcess.execFileSync.mock.callCount(), 0);
  assert.equal(fetch.mock.callCount(), 0);
});

test('report restore uses explicit business inputs and the fixed PR runtime', async t => {
  const root = reportRoot;
  const runtime = 'trureturing-compiled-judge-runtime';
  const inputs = await directory(t);
  const selection = join(inputs, 'PR selection.json');
  const targets = join(inputs, 'targets');
  const name = 'D5.S0.Asymptotics.FiniteProgramLevelSet';
  await writeFile(selection, JSON.stringify({roots: [name], members: [name]}));
  await writeFile(targets, name + '\n');
  const fetch = t.mock.method(globalThis, 'fetch', () => assert.fail('unexpected network access'));
  const calls = [];
  let unavailable = false, missing = false, killed = 0;
  mockCommands(t, (command, args, {env, stdio}) => {
    calls.push('worker');
    assert.deepEqual(stdio, ['inherit', 'pipe', 'inherit']);
    assert.equal(env.GITHUB_REPOSITORY, 'fork/trureturing');
    assert.equal(env.STRATALINT_CACHE_WRITES, 'false');
    const child = new EventEmitter();
    child.kill = () => { killed++; };
    const message = {args: [command, ...args], bridge: env.LEAN_REPORT_CACHE_BRIDGE,
      history: env.TRURETURING_REPORT_COMPILER, shardCache: env.LEAN_MODULE_ACTIONS_CACHE,
      aggressive: env.MISE_ACTIVATE_AGGRESSIVE};
    child.stdout = Readable.from(missing ? [] : [Buffer.from(JSON.stringify(message) + '\n')]);
    if (missing) queueMicrotask(() => child.emit('error', Object.assign(Error('spawn mise ENOENT'), {code: 'ENOENT'})));
    else queueMicrotask(() => child.emit('close', 0));
    return child;
  }, (command, args, {env, encoding, stdio}) => {
    calls.push(args[2]);
    const profile = join(root, 'Meta/compiler-pin');
    const publisher = 'trureturing-compiler-publication';
    assert.equal(command, 'mise');
    assert.equal(encoding, 'utf8');
    assert.equal(env.MISE_CEILING_PATHS, join(root, 'Meta'));
    assert.equal(env.MISE_TRUSTED_CONFIG_PATHS, profile);
    assert.equal(env.MISE_OVERRIDE_CONFIG_FILENAMES, 'mise.toml');
    assert.equal(env.TRURETURING_REPORT_COMPILER, undefined);
    if (args[2] === 'install') {
      assert.deepEqual(args, ['-C', profile, 'install', 'http:' + publisher]);
      assert.deepEqual(stdio, ['ignore', 'inherit', 'inherit']);
      if (unavailable) throw Object.assign(Error('install failed'), {status: 23});
      return '';
    }
    assert.deepEqual(args, ['-C', profile, 'which', publisher, '--tool', 'http:' + publisher]);
    assert.equal(stdio, undefined);
    return join(root, 'pin reader') + '\n';
  });
  const pr = ['mise', '-C', join(root, 'Meta/pr-report-restore'), 'exec', 'http:' + runtime,
    '--', '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-pr-reports', selection];
  const compiler = ['mise', '-C', join(root, 'Meta/hosted-compiler-restore'), 'exec', 'http:' + runtime,
    '--', '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-compilers', targets];
  const pushReports = ['mise', '-C', join(root, 'Meta/hosted-push-report-restore'), 'exec', 'http:' + runtime,
    '--', '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-published-reports', targets];
  const cases = [
    ['restore-pr-reports', 'pull_request', selection, '', '', pr, '0'],
    ['restore-pr-reports', 'pull_request', selection, targets, 'invalid-profile', pr, '0'],
    ['restore-pr-reports', 'pull_request', '', targets, '', null, '0'],
    ['restore-pr-reports', 'push', selection, targets, '', null, '0'],
    ['restore', 'pull_request', selection, targets, '', null, '0'],
    ['restore', 'pull_request', '', targets, '', null, '0'],
    ['restore', 'pull_request', '', '', '', null, '0'],
    ['restore', 'push', selection, targets, '', pushReports, '0'],
    ['restore', 'push', '', targets, '', pushReports, '0'],
    ['restore', 'push', '', targets, 'unavailable', pushReports, '0'],
    ['restore', 'push', '', targets, '', pushReports, '0'],
    ['restore', 'push', '', '', '', null, '0'],
    ['restore-compilers', 'pull_request', selection, targets, '', compiler, process.env.LEAN_MODULE_ACTIONS_CACHE],
    ['restore-compilers', 'push', '', targets, '', compiler, process.env.LEAN_MODULE_ACTIONS_CACHE],
  ];
  for (const [op, event, report, target, profile, args, shardCache] of cases) {
    calls.length = 0;
    unavailable = profile === 'unavailable';
    const result = await runReport({
      ...process.env, TRURETURING_REPORT_COMPILER: 'ambient',
      INPUT_OPERATION: op, GITHUB_EVENT_NAME: event, GITHUB_JOB: 'current',
      GITHUB_REPOSITORY: 'fork/trureturing', STRATALINT_CACHE_WRITES: 'false',
      'INPUT_REPORT-SELECTION': report, 'INPUT_TARGETS-FILE': target, 'INPUT_REPORT-RUNTIME-PROFILE': profile,
    });
    assert.equal(result.status, args ? 0 : 1, result.stderr);
    const history = unavailable ? ['install'] : ['install', 'which'];
    assert.deepEqual(calls, !args ? [] : args === pushReports ? [...history, 'worker'] : ['worker']);
    if (unavailable) assert.match(result.stderr, /Published Report history unavailable: .*compiler-pin .*exit 23/);
    else assert.doesNotMatch(result.stderr, /Published Report history unavailable/);
    if (!args) {
      assert.equal(result.stdout.length, 0);
      assert.match(result.stderr, op === 'restore' && event === 'pull_request'
        ? /Pull requests must use restore-pr-reports/ : /requires/);
      continue;
    }
    const observed = JSON.parse(result.stdout);
    assert.deepEqual(observed.args, args);
    assert.equal(observed.history, args === pushReports && !unavailable ? join(root, 'pin reader') : undefined);
    assert.equal(observed.bridge, reportScript);
    assert.equal(observed.shardCache, shardCache);
    assert.equal(observed.aggressive, '1');
  }
  calls.length = 0;
  const env = {...process.env, INPUT_OPERATION: 'restore-pr-reports', GITHUB_EVENT_NAME: 'pull_request',
    GITHUB_REPOSITORY: 'fork/trureturing', STRATALINT_CACHE_WRITES: 'false',
    'INPUT_REPORT-SELECTION': selection, 'INPUT_TARGETS-FILE': targets};
  missing = true;
  const failure = await runReport(env);
  assert.equal(failure.status, 1);
  assert.equal(failure.stdout.length, 0);
  assert.match(failure.stderr, /ENOENT/);
  assert.equal(killed, 1);
  missing = false;
  const recovered = await runReport(env);
  assert.equal(recovered.status, 0, recovered.stderr);
  assert.deepEqual(JSON.parse(recovered.stdout).args, pr);
  assert.deepEqual(calls, ['worker', 'worker']);
  assert.equal(fetch.mock.callCount(), 0);
});
