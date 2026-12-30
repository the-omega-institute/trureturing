import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {chmod, copyFile, mkdtemp, readFile, readdir, realpath, rm, writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {get, put, unitCache, catalogCache, compilerUnit} from './run.mjs';
import {execFileSync, spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {format} from 'node:util';
import {zstdCompressSync} from 'node:zlib';
import {mkdir} from 'node:fs/promises';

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
        return request.key === unitKey(existing) ? json({ok: true, matched_key: unitKey(existing)}) : json({ok: false});
      case 'CreateCacheEntry':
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
  const row = {id, sha256: hash(payload), source, bytes: payload.length, path};
  const receipt = join(output, 'confirmed.json');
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
  const lines = logged.mock.calls.map(call => call.arguments[0]);
  assert.ok(lines.includes('Report Actions Cache reserve HTTP 409 for input ' + row.id));
  assert.ok(lines.includes('Report Actions Cache finalize HTTP 409 for input ' + row.id));
});

test('read the compiler SDK envelope without a compiler write or filesystem extraction', async t => {
  const root = await directory(t);
  const member = 'build/lean-cache/shards/compiler-checkpoints/unit';
  const id = hash('unit-id'), sha = hash(payload), size = String(payload.length);
  const key = ['lean-compiler-unit-v1', id, sha, size].join('-');
  const destination = join(root, 'verified');
  await mkdir(join(root, 'build/lean-cache/shards/compiler-checkpoints'), {recursive: true});
  await writeFile(join(root, member), payload);
  let archive = zstdCompressSync(Buffer.concat([
    execFileSync('tar', ['--posix', '-cf', '-', member], {cwd: root}), Buffer.alloc(1024 * 1024)
  ]));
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
  assert.deepEqual(await readFile(destination), payload);
  matchedKey = key + '-retry-0123456789abcdef';
  assert.equal(await compilerUnit(id, sha, size, destination), true);
  assert.deepEqual(await readFile(destination), payload);
  matchedKey = key + '-retry-invalid';
  assert.equal(await compilerUnit(id, sha, size, destination), false);
  matchedKey = key;
  await writeFile(join(root, member), Buffer.from('broken'));
  archive = zstdCompressSync(execFileSync('tar', ['--posix', '-cf', '-', member], {cwd: root}));
  await assert.rejects(compilerUnit(id, sha, size, destination), /digest or size/);
  assert.equal(downloads, 5);
  assert.deepEqual(await readFile(destination), payload);
  present = false;
  assert.equal(await compilerUnit(id, sha, size, destination), false);
  assert.equal(lookups, 6);
  assert.equal(downloads, 5);
  const cli = fileURLToPath(new URL('./run.mjs', import.meta.url));
  const hit = JSON.stringify({ok: true, matched_key: key, signed_download_url: 'https://blob.test/unit'});
  const corrupt = `url => url.host === 'blob.test' ? new Response(Buffer.from('${archive.toString('base64')}', 'base64')) :
    Response.json(${hit})`;
  for (const [fetch, status] of [
    [corrupt, 65], ['() => Response.json({ok: false})', 4],
    ["() => new Response(null, {status: 429, headers: {'retry-after': '121'}})", 2],
    ["() => { process.nextTick(() => { throw Error('interrupted runtime'); }); return new Promise(() => {}); }", 1]
  ]) {
    const fixture = 'data:text/javascript,' + encodeURIComponent('globalThis.fetch = ' + fetch);
    const read = spawnSync(process.execPath, ['--import', fixture, cli, 'compiler-unit', id, sha, size, destination]);
    assert.equal(read.status, status, read.stderr?.toString());
    assert.deepEqual(await readFile(destination), payload);
  }
  process.env.GITHUB_REF = 'refs/pull/1/merge';
  await assert.rejects(compilerUnit(id, sha, size, destination), /protected report publisher/);
});

test('report action requires and rechecks the owner of bounded work', async t => {
  environment(t, () => { throw Error('unexpected network access'); });
  const dir = await directory(t);
  const python = join(dir, 'python3');
  const calls = join(dir, 'calls');
  const runtime = join(dir, 'runtime');
  const finalWorker = join(dir, 'final-worker');
  const mise = join(dir, 'mise');
  await writeFile(mise, '#!/bin/sh\n' +
    'test "$2" = "$MISE_TRUSTED_CONFIG_PATHS" || exit 1\n' +
    'if test "$2" = "$MISE_CEILING_PATHS/ci-unit-definition"; then\n' +
    '  test -n "$SCRIBE" || exit 1\n' +
    '  case "$3 $4" in "install http:trureturing-scribe-lean-inputs") exit 0;; "which trureturing-scribe") echo "$SCRIBE"; exit 0;; *) exit 1;; esac\n' +
    'fi\n' +
    'if test "$2" = "$MISE_CEILING_PATHS/compiler-pin"; then\n' +
    '  test -n "$COMPILER" || exit 1\n' +
    '  case "$3 $4" in "install http:trureturing-compiler-publication") exit 0;; "which trureturing-compiler-publication") echo "$COMPILER"; exit 0;; *) exit 1;; esac\n' +
    'fi\n' +
    'if test "$2" = "$MISE_CEILING_PATHS/module-report-plan"; then\n' +
    '  test "$TARGETS" != "" || exit 1\n' +
    '  case "$3 $4" in "install http:trureturing-compiler-cache") exit 0;; "which trureturing-compiler-publication") echo "$TARGETS"; exit 0;; *) exit 1;; esac\n' +
    'fi\n' +
    'test "$2" = "$MISE_CEILING_PATHS/report-publisher-facts" || exit 1\n' +
    'case "$3" in install) exit 0;; which) echo "$RUNTIME";; *) exit 1;; esac\n');
  await writeFile(runtime, '#!/bin/sh\ntest "$1" = --help || exit 1\necho "$COMMANDS"\n');
  await chmod(mise, 0o755);
  await chmod(runtime, 0o755);
  await writeFile(python, '#!/bin/sh\n' +
    'test "$ACTIONS_RUNTIME_TOKEN" = test-runtime && test -n "$LEAN_REPORT_CACHE_BRIDGE" || exit 1\n' +
    'test "$TRURETURING_REPORT_FACT_INPUTS" = "$FACT_INPUTS" && test "$TRURETURING_REPORT_ASSIGNED_FACTS" = "$ASSIGNED" || exit 1\n' +
    'test "$TRURETURING_REPORT_COMPOSER" = "$COMPOSER" || exit 1\n' +
    'test "$TRURETURING_REPORT_ARCHIVE" = "$ARCHIVE" || exit 1\n' +
    'test "$TRURETURING_REPORT_SHARD" = "$SHARD" || exit 1\n' +
    'test "$TRURETURING_REPORT_CONFLICTS" = "$CONFLICTS" || exit 1\n' +
    'test "$TRURETURING_REPORT_TRACE" = "$TRACE" || exit 1\n' +
    'test "$TRURETURING_REPORT_FINGERPRINT" = "$FINGERPRINT" || exit 1\n' +
    'test "$TRURETURING_REPORT_SOURCE" = "$SOURCE_READER" || exit 1\n' +
    'test "$TRURETURING_REPORT_INSTALL" = "$INSTALL" || exit 1\n' +
    'test "$TRURETURING_REPORT_ROW" = "$ROW" || exit 1\n' +
    'test "$TRURETURING_REPORT_PAIRED_SHARD" = "$PAIRED_SHARD" || exit 1\n' +
    'test "$TRURETURING_REPORT_UNIT_ROW" = "$UNIT_ROW" || exit 1\n' +
    'test "$TRURETURING_REPORT_UNIT_WRITES" = "$UNIT_WRITES" || exit 1\n' +
    'test "$TRURETURING_REPORT_BACKFILL_UNITS" = "$BACKFILL_UNITS" || exit 1\n' +
    'test "$TRURETURING_REPORT_LANES" = "$LANES" || exit 1\n' +
    'test "$TRURETURING_REPORT_OWNER_LANES" = "$OWNER_LANES" || exit 1\n' +
    'test "$TRURETURING_REPORT_PUBLICATION" = "$PUBLICATION" || exit 1\n' +
    'test "$TRURETURING_REPORT_REPAIR" = "$REPAIR" || exit 1\n' +
    'test "$TRURETURING_REPORT_COMPILER" = "$COMPILER" || exit 1\n' +
    'test "$TRURETURING_REPORT_TARGETS" = "$TARGETS" || exit 1\n' +
    'test "$TRURETURING_REPORT_SCRIBE" = "$SCRIBE" || exit 1\n' +
    'test "$TRURETURING_REPORT_DISPATCH" = "$DISPATCH" || exit 1\n' +
    'test "$TRURETURING_REPORT_WAVE" = "$WAVE" || exit 1\n' +
    'test "$TRURETURING_REPORT_READY_WAVE" = "$PLAN" || exit 1\n' +
    'test "$TRURETURING_REPORT_PHASE" = "$PLAN" || exit 1\n' +
    'test "$TRURETURING_REPORT_PLAN" = "$PLAN" || exit 1\n' +
    'test "$TRURETURING_REPORT_SESSION" = "$PLAN" || exit 1\n' +
    'test "$TRURETURING_REPORT_WORKER_OWNER" = "$WORKER_OWNER" || exit 1\n' +
    'test "$TRURETURING_REPORT_HASH_STREAM" = "$HASH_STREAM" || exit 1\n' +
    'test "$TRURETURING_REPORT_INDEX" = "$INDEX_READER" || exit 1\n' +
    'test "$TRURETURING_REPORT_OWNERS" = "$OWNERS_READER" || exit 1\n' +
    'test "$TRURETURING_REPORT_PROJECTIONS" = "$PROJECTIONS" || exit 1\n' +
    'printf "%s %s\\n" "\${2##*/}" "$3" >> "$LOG"\n');
  await chmod(python, 0o755);
  await writeFile(finalWorker, '#!/bin/sh\n' +
    'test "$#" = 10 && test "$1" = --host-root && test "$2" = "$GITHUB_WORKSPACE" || exit 1\n' +
    'test "$3 $4" = "report-worker run" && test "$6" = cache-final-lane || exit 1\n' +
    'test "$7" = --plan && test "$8" = "$RUNNER_TEMP/module-plan.json" || exit 1\n' +
    'test "$9" = --lane && test "${10}" = "$MODULE_LANE" || exit 1\n' +
    'shift 4\n' +
    'echo "pinned report worker" >> "$LOG"\n' +
    'exec python3 -B "$@"\n');
  await chmod(finalWorker, 0o755);
  const script = fileURLToPath(new URL('./run.mjs', import.meta.url));
  const env = {...process.env, PATH: dir + ':' + process.env.PATH, RUNNER_TEMP: dir, PARENT_RUN: '57',
    GITHUB_WORKSPACE: dir, TRURETURING_REPORT_TARGETS: 'ambient', TRURETURING_REPORT_COMPILER: 'ambient',
    PARENT_ATTEMPT: '2', LANE: '0', LOG: calls, RUNTIME: runtime, TRURETURING_REPORT_ASSIGNED_FACTS: 'ambient',
    TRURETURING_REPORT_COMPOSER: 'ambient', TRURETURING_REPORT_ARCHIVE: 'ambient', TRURETURING_REPORT_SHARD: 'ambient',
    TRURETURING_REPORT_SOURCE: 'ambient', TRURETURING_REPORT_INSTALL: 'ambient',
    TRURETURING_REPORT_UNIT_ROW: 'ambient', TRURETURING_REPORT_FACT_INPUTS: 'ambient',
    TRURETURING_REPORT_UNIT_WRITES: 'ambient',
    TRURETURING_REPORT_BACKFILL_UNITS: 'ambient',
    TRURETURING_REPORT_LANES: 'ambient',
    TRURETURING_REPORT_OWNER_LANES: 'ambient',
    TRURETURING_REPORT_PUBLICATION: 'ambient', TRURETURING_REPORT_DISPATCH: 'ambient', TRURETURING_REPORT_WAVE: 'ambient',
    TRURETURING_REPORT_REPAIR: 'ambient',
    TRURETURING_REPORT_PHASE: 'ambient', TRURETURING_REPORT_PLAN: 'ambient', TRURETURING_REPORT_SESSION: 'ambient',
    TRURETURING_REPORT_WORKER_OWNER: 'ambient',
    TRURETURING_REPORT_READY_WAVE: 'ambient',
    TRURETURING_REPORT_ROW: 'ambient', TRURETURING_REPORT_HASH_STREAM: 'ambient', TRURETURING_REPORT_INDEX: 'ambient',
    TRURETURING_REPORT_PAIRED_SHARD: 'ambient',
    TRURETURING_REPORT_OWNERS: 'ambient', TRURETURING_REPORT_PROJECTIONS: 'ambient'};
  const final = ['report-unit-row', 'report-publication'];
  const facts = [...final, 'report-fact-inputs', 'report-archive-checks', 'report-shard', 'report-conflicts',
    'report-traces', 'report-fingerprint', 'report-source', 'report-install', 'report-row', 'report-hash-stream',
    'report-index', 'report-owners', 'report-projections'];
  const compose = [...facts, 'report-compose-facts'];
  const required = {
    coordinate: [...facts, 'report-dispatch', 'report-workers', 'report-phase', 'report-plan-job', 'report-plan-source',
      'report-session', 'report-writer', 'report-plan-artifact', 'report-ready-wave', 'report-group-reads'],
    'finalize-lane': final,
    backfill: compose,
    publish: [...compose, 'report-worker-owner', 'report-wave'],
    reuse: [...compose, 'report-worker-owner', 'report-assigned-facts'],
  };
  const current = [...new Set(Object.values(required).flat()), 'report-unit-writes',
    'report-backfill-units', 'report-lanes', 'report-owner-lanes', 'report-paired-shard',
    'report-repair-missing', 'report-repair-members'];
  for (const [op, owner, expected] of [
    ['coordinate', '', 'report_coordinator.py coordinate'],
    ['finalize-lane', '', 'report_progress.py cache-final-lane'],
    ['backfill', '', 'report_cache_backfill.py --source'],
    ['reuse', '41', 'report_coordinator.py verify\nreport_progress_reuse.py'],
    ['publish', '41', 'report_coordinator.py verify\nreport_progress.py work'],
  ]) {
    const reader = op === 'finalize-lane' ? '' : runtime;
    const versions = [current, required[op]];
    if (op === 'backfill') versions.push([...required[op], 'report-unit-writes']);
    if (op === 'finalize-lane') versions.push([...required[op], 'report-repair-missing']);
    for (const commands of versions) {
      await writeFile(calls, '');
      const invocation = {...env, INPUT_OPERATION: op, OWNER_RUN: owner, REPORT_PUBLISHED_BACKFILL: 'false',
        GITHUB_WORKSPACE: dir,
        MODULE_LANE: '2',
        TRURETURING_REPORT_WORKER_RUNTIME: op === 'finalize-lane' && commands === current ? finalWorker : '',
        TARGETS: join(dir, 'compiler'), COMPILER: ['coordinate', 'backfill'].includes(op) ? join(dir, 'pin') : '',
        TRURETURING_REPORT_SCRIBE: 'ambient',
        SCRIBE: op === 'backfill' ? join(dir, 'scribe') : '',
        COMMANDS: commands.join(' '), ASSIGNED: op === 'reuse' ? runtime : '',
        FACT_INPUTS: reader, UNIT_ROW: runtime, PUBLICATION: runtime,
        REPAIR: commands === current && op === 'finalize-lane' ? runtime : '',
        UNIT_WRITES: commands.includes('report-unit-writes') && ['publish', 'reuse', 'backfill'].includes(op) ? runtime : '',
        BACKFILL_UNITS: commands === current && op === 'backfill' ? runtime : '',
        LANES: commands === current && ['coordinate', 'publish', 'backfill'].includes(op) ? runtime : '',
        OWNER_LANES: commands === current && ['coordinate', 'backfill'].includes(op) ? runtime : '',
        DISPATCH: op === 'coordinate' ? runtime : '', PLAN: op === 'coordinate' ? runtime : '',
        WORKER_OWNER: owner ? runtime : '',
        WAVE: op === 'publish' ? runtime : '', COMPOSER: op === 'coordinate' ? '' : reader,
        ARCHIVE: reader, SHARD: reader, CONFLICTS: reader, TRACE: reader, FINGERPRINT: reader,
        SOURCE_READER: reader, INSTALL: reader, ROW: reader, HASH_STREAM: reader,
        PAIRED_SHARD: commands === current && ['coordinate', 'publish', 'backfill'].includes(op) ? runtime : '',
        INDEX_READER: reader, OWNERS_READER: reader, PROJECTIONS: reader};
      if (op === 'backfill' && commands === current) {
        const withoutCompiler = {...invocation, COMPILER: '', REPORT_PUBLISHED_BACKFILL: 'false'};
        const missing = spawnSync(process.execPath, [script], {env: withoutCompiler});
        assert.equal(missing.status, 1);
        assert.match(missing.stderr.toString(), /compiler-pin/);
        assert.equal(await readFile(calls, 'utf8'), '');
        execFileSync(process.execPath, [script], {env: {...withoutCompiler, REPORT_PUBLISHED_BACKFILL: 'true'}});
        assert.equal((await readFile(calls, 'utf8')).trim(), expected);
        await writeFile(calls, '');
      }
      if (owner && commands === current) {
        const denied = spawnSync(process.execPath, [script], {env: {...invocation, OWNER_RUN: ''}});
        assert.equal(denied.status, 1);
        assert.equal(await readFile(calls, 'utf8'), '');
      }
      execFileSync(process.execPath, [script], {env: invocation});
      const hostedFinal = op === 'finalize-lane' && commands === current;
      assert.equal((await readFile(calls, 'utf8')).trim(), hostedFinal ? 'pinned report worker\n' + expected : expected);
    }
  }
  await writeFile(calls, '');
  for (const [op, missing] of [
    ...required.coordinate.map(name => ['coordinate', name]),
    ['publish', 'report-worker-owner'], ['reuse', 'report-worker-owner'],
    ['publish', 'report-wave'], ['backfill', 'report-compose-facts'], ['reuse', 'report-assigned-facts'],
    ['finalize-lane', 'report-publication'], ['finalize-lane', 'report-unit-row'],
  ]) {
    const commands = current.filter(name => name !== missing);
    const result = spawnSync(process.execPath, [script], {env: {...env, INPUT_OPERATION: op,
      OWNER_RUN: op === 'publish' || op === 'reuse' ? '41' : '',
      COMMANDS: [...commands, missing + '-old'].join(' ')}});
    assert.equal(result.status, 1);
    assert.ok(result.stderr.toString().includes(`Report publisher ${op} requires ${missing}`));
  }
  assert.equal(await readFile(calls, 'utf8'), '');
  const failed = spawnSync(process.execPath, [script], {env: {...env, INPUT_OPERATION: 'coordinate', RUNTIME: ''}});
  assert.equal(failed.status, 1);
  assert.match(failed.stderr.toString(), /Missing publisher facts runtime/);
});

test('report restore streams complete worker output through a backpressured runner pipe', async t => {
  const root = await realpath(await directory(t));
  const actionDir = join(root, '.github/actions/lean-report-cache');
  const scripts = join(root, '.github/scripts');
  await mkdir(actionDir, {recursive: true});
  await mkdir(scripts, {recursive: true});
  const action = join(actionDir, 'run.mjs');
  await copyFile(new URL('./run.mjs', import.meta.url), action);
  await writeFile(join(scripts, 'restore_report_progress.py'), `
import json
import os
import sys

root = sys.argv[1]
runtime = "trureturing-compiled-judge-runtime"
assert sys.argv[2:] == ["-C", root + "/Meta/pr-report-restore", "exec", "http:" + runtime,
                      "--", "/usr/bin/env", "-C", root, runtime, "--host-root", root,
                      "restore-pr-reports", "fixture"]
assert os.environ["LEAN_MODULE_ACTIONS_CACHE"] == "0"
assert os.environ["MISE_ACTIVATE_AGGRESSIVE"] == "1"
result = {"restored_module_names": [f"D5.Module{i:05d}" for i in range(65_536)]}
print("worker started", flush=True)
print("worker writing", file=sys.stderr, flush=True)
sys.stdin.buffer.read(1)
print(json.dumps(result, separators=(",", ":")), flush=True)
print("worker finished", flush=True)
sys.exit(int(os.environ["FIXTURE_WORKER_EXIT"]))
`);
  const mise = join(root, 'mise');
  await writeFile(mise, '#!/bin/sh\n' +
    'exec python3 -B "$FIXTURE_WORKER" "$FIXTURE_ROOT" "$@"\n');
  await chmod(mise, 0o755);
  const runner = `
import os
import shutil
import subprocess
import sys

read_fd, write_fd = os.pipe()
action = subprocess.Popen(sys.argv[1:], stdin=subprocess.PIPE, stdout=write_fd, stderr=subprocess.PIPE)
sys.stderr.buffer.write(action.stderr.readline())
# Set the runner descriptor after the worker has inherited its stdio.
os.set_blocking(write_fd, False)
os.close(write_fd)
action.stdin.write(b"1")
action.stdin.close()
# Begin reading only after the worker has tried to write its large result.
try:
    action.wait(timeout=0.5)
except subprocess.TimeoutExpired:
    pass
with os.fdopen(read_fd, "rb") as reader:
    shutil.copyfileobj(reader, sys.stdout.buffer)
sys.stderr.buffer.write(action.stderr.read())
sys.exit(action.wait())
`;
  const names = Array.from({length: 65_536}, (_, i) => 'D5.Module' + String(i).padStart(5, '0'));
  const expected = Buffer.from('worker started\n' + JSON.stringify({restored_module_names: names}) + '\nworker finished\n');
  for (const [workerExit, actionExit] of [[0, 0], [7, 1]]) {
    const restore = spawnSync('python3', ['-c', runner, process.execPath, action], {
      env: {...process.env, PATH: root + ':' + process.env.PATH, INPUT_OPERATION: 'restore-pr-reports',
        GITHUB_EVENT_NAME: 'pull_request', 'INPUT_REPORT-SELECTION': 'fixture',
        FIXTURE_ROOT: root, FIXTURE_WORKER: join(scripts, 'restore_report_progress.py'),
        FIXTURE_WORKER_EXIT: String(workerExit)},
      timeout: 10_000,
      maxBuffer: 2 * 1024 * 1024,
    });
    assert.ifError(restore.error);
    assert.equal(restore.status, actionExit, `${restore.stdout.length} stdout bytes\n${restore.stderr}`);
    assert.equal(restore.stderr.toString(), 'worker writing\n' +
      (workerExit ? `Report cache operation failed: Report worker exited with ${workerExit}\n` : ''));
    assert.equal(restore.stdout.length, expected.length);
    assert.ok(restore.stdout.equals(expected), 'worker stdout bytes differ');
  }
});

test('report restore uses explicit business inputs and the fixed PR runtime', async t => {
  const root = await realpath(await directory(t));
  const actionDir = join(root, '.github/actions/lean-report-cache');
  await mkdir(actionDir, {recursive: true});
  const action = join(actionDir, 'run.mjs');
  await copyFile(new URL('./run.mjs', import.meta.url), action);
  const fixture = join(root, 'worker.mjs');
  await writeFile(fixture, `
import assert from 'node:assert/strict';
import {appendFileSync} from 'node:fs';
const args = process.argv.slice(2);
const profile = process.env.FIXTURE_ROOT + '/Meta/compiler-pin';
if (args[2] === profile) {
  const publisher = 'trureturing-compiler-publication';
  assert.equal(process.env.MISE_CEILING_PATHS, process.env.FIXTURE_ROOT + '/Meta');
  assert.equal(process.env.MISE_TRUSTED_CONFIG_PATHS, profile);
  assert.equal(process.env.MISE_OVERRIDE_CONFIG_FILENAMES, 'mise.toml');
  assert.equal(process.env.TRURETURING_REPORT_COMPILER, undefined);
  appendFileSync(process.env.FIXTURE_LOG, args[3] + ' ');
  if (args[3] === 'install') {
    assert.deepEqual(args, ['mise', '-C', profile, 'install', 'http:' + publisher]);
    if (process.env.FIXTURE_FAIL) process.exit(23);
  } else {
    assert.deepEqual(args, ['mise', '-C', profile, 'which', publisher, '--tool', 'http:' + publisher]);
    console.log(process.env.FIXTURE_ROOT + '/pin reader');
  }
} else {
  console.log(JSON.stringify({args, bridge: process.env.LEAN_REPORT_CACHE_BRIDGE,
    history: process.env.TRURETURING_REPORT_COMPILER,
    shardCache: process.env.LEAN_MODULE_ACTIONS_CACHE, aggressive: process.env.MISE_ACTIVATE_AGGRESSIVE}));
}
`);
  const mise = join(root, 'mise');
  await writeFile(mise, '#!/bin/sh\nexec "$FIXTURE_NODE" "$FIXTURE_WORKER" mise "$@"\n');
  await chmod(mise, 0o755);
  const runtime = 'trureturing-compiled-judge-runtime';
  const selection = join(root, 'PR selection.json');
  const targets = join(root, 'targets');
  const name = 'D5.S0.Asymptotics.FiniteProgramLevelSet';
  await writeFile(selection, JSON.stringify({roots: [name], members: [name]}));
  await writeFile(targets, name + '\n');
  const noIO = 'data:text/javascript,' + encodeURIComponent(`
    import childProcess from 'node:child_process';
    import {syncBuiltinESMExports} from 'node:module';
    childProcess.spawn = childProcess.execFileSync = globalThis.fetch = () => process.exit(99);
    syncBuiltinESMExports();
  `);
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
    ['restore', 'push', '', '', '', null, '0'],
    ['restore-compilers', 'pull_request', selection, targets, '', compiler, process.env.LEAN_MODULE_ACTIONS_CACHE],
    ['restore-compilers', 'push', '', targets, '', compiler, process.env.LEAN_MODULE_ACTIONS_CACHE],
  ];
  for (const [op, event, report, target, profile, args, shardCache] of cases) {
    const log = join(root, 'history.log');
    await writeFile(log, '');
    const unavailable = profile === 'unavailable';
    const result = spawnSync(process.execPath, args ? [action] : ['--import', noIO, action], {encoding: 'utf8', env: {
      ...process.env, PATH: root, FIXTURE_NODE: process.execPath, FIXTURE_WORKER: fixture,
      FIXTURE_ROOT: root, FIXTURE_LOG: log, FIXTURE_FAIL: unavailable ? 'yes' : '',
      TRURETURING_REPORT_COMPILER: 'ambient',
      INPUT_OPERATION: op, GITHUB_EVENT_NAME: event, GITHUB_JOB: 'current',
      GITHUB_REPOSITORY: 'fork/trureturing', STRATALINT_CACHE_WRITES: 'false',
      'INPUT_REPORT-SELECTION': report, 'INPUT_TARGETS-FILE': target, 'INPUT_REPORT-RUNTIME-PROFILE': profile,
    }});
    assert.ifError(result.error);
    assert.equal(result.status, args ? 0 : 1, result.stderr);
    assert.equal(await readFile(log, 'utf8'), args !== pushReports ? '' : unavailable ? 'install ' : 'install which ');
    if (unavailable) assert.match(result.stderr, /Published Report history unavailable: .*compiler-pin .*exit 23/);
    else assert.doesNotMatch(result.stderr, /Published Report history unavailable/);
    if (!args) {
      assert.equal(result.stdout, '');
      assert.match(result.stderr, op === 'restore' && event === 'pull_request'
        ? /Pull requests must use restore-pr-reports/ : /requires/);
      continue;
    }
    const observed = JSON.parse(result.stdout);
    assert.deepEqual(observed.args, args);
    assert.equal(observed.history, args === pushReports && !unavailable ? join(root, 'pin reader') : undefined);
    assert.equal(observed.bridge, action);
    assert.equal(observed.shardCache, shardCache);
    assert.equal(observed.aggressive, '1');
  }
  await rm(mise);
  const unavailable = spawnSync(process.execPath, [action], {encoding: 'utf8', env: {
    ...process.env, PATH: root, FIXTURE_NODE: process.execPath, FIXTURE_WORKER: fixture,
    INPUT_OPERATION: 'restore-pr-reports', GITHUB_EVENT_NAME: 'pull_request',
    'INPUT_REPORT-SELECTION': selection, 'INPUT_TARGETS-FILE': targets,
  }});
  assert.ifError(unavailable.error);
  assert.equal(unavailable.status, 1);
  assert.equal(unavailable.stdout, '');
  assert.match(unavailable.stderr, /ENOENT/);
});
