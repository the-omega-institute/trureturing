import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdir, mkdtemp, readdir, readFile, rm, symlink, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { gzipSync } from 'node:zlib';

const action = fileURLToPath(new URL('run.mjs', import.meta.url));
const bytes = '{"target":"A","complete":true}';
const digest = createHash('sha256').update(bytes).digest('hex');

async function fixture(t) {
  const root = await mkdtemp(join(tmpdir(), 'generation-transport-'));
  t.after(() => rm(root, { recursive: true, force: true }));
  const bin = join(root, 'bin');
  const sdk = join(bin, 'sdk');
  await mkdir(join(sdk, 'internal'), { recursive: true });
  // Install a recording cache SDK at exactly the path resolved by the action.
  await writeFile(join(bin, 'npm'), `#!/bin/sh
set -eu
echo install >> "$(dirname "$0")/installs"
mkdir -p node_modules/@actions/cache node_modules/@actions/core
echo "exports.warning = console.warn; exports.error = console.error;" > node_modules/@actions/core/index.js
cp -R "$(dirname "$0")/sdk" node_modules/@actions/cache/lib
`, { mode: 0o755 });
  await writeFile(join(sdk, 'internal/cacheUtils.js'),
    'exports.getCompressionMethod = async () => "zstd"; exports.getCacheVersion = () => "sdk-version";\n');
  await writeFile(join(sdk, 'cache.js'), `
const fs = require("node:fs");
const assert = require("node:assert/strict");
const wire = 'build/lean-cache/generation/index.json';
function checkpointStorage(paths, key) {
  const kind = key.split("-")[2];
  assert.deepEqual(paths, ["build/lean-cache/shards/compiler-checkpoints/" + kind]);
  assert.equal(fs.realpathSync(process.env.GITHUB_WORKSPACE), fs.realpathSync("."));
  return require("node:path").join(process.env.CHECKPOINT_STORE, key);
}
function throttleOnce(storage, op) {
  const marker = storage + "." + op + "-429";
  if (!fs.existsSync(marker)) return false;
  fs.unlinkSync(marker);
  const core = require("@actions/core");
  core.warning("You've hit a rate limit, your rate limit will reset in 1 seconds");
  core.warning("Failed request: (429) Too Many Requests: rate limit exceeded");
  return true;
}
exports.restoreCache = async function(paths, key, prefixes, options) {
  if (key.startsWith("lean-compiler-")) {
    const storage = checkpointStorage(paths, key);
    assert.deepEqual(prefixes, options?.lookupOnly ? [key] : key.includes("-retry-") ? [] : [key + "-retry-"]);
    const trace = process.env.CHECKPOINT_RESTORE_TRACE;
    if (trace) {
      const count = fs.readFileSync(trace, "utf8").split("\\n").length - 1;
      fs.appendFileSync(trace, key + "\\n");
      const diagnostics = JSON.parse(process.env.CHECKPOINT_RESTORE_REPLAY)[count];
      if (diagnostics) {
        for (const [level, message, statusCode] of diagnostics) {
          if (level === "throw") throw Object.assign(new Error(message), { statusCode });
          require("@actions/core")[level](message);
        }
        return undefined;
      }
    }
    if (options?.lookupOnly) {
      if (process.env.LOOKUP_SERVICE_FAILURE) throw new Error('HTTP 503 Service Unavailable');
      return process.env.LOOKUP_RESULT || fs.readdirSync(process.env.CHECKPOINT_STORE).find(candidate => !candidate.includes(".") && candidate.startsWith(key));
    }
    if (throttleOnce(storage, "get")) return undefined;
    if (process.env.RESTORE_DIAGNOSTIC) {
      require("@actions/core")[process.env.RESTORE_DIAGNOSTIC]("cache service failure");
      return undefined;
    }
    if (process.env.THROTTLE_ONCE && !fs.existsSync(storage + ".throttled")) {
      fs.writeFileSync(storage + ".throttled", "");
      require("@actions/core").warning("Failed to GetCacheEntryDownloadURL: Rate limited: Failed request: (429) Too Many Requests: rate limit exceeded");
      return undefined;
    }
    if (fs.existsSync(storage + ".reserved")) {
      fs.renameSync(storage + ".reserved", storage);
      return undefined;
    }
    const matched = fs.existsSync(storage) ? key : fs.readdirSync(process.env.CHECKPOINT_STORE)
      .find(candidate => prefixes.some(prefix => candidate.startsWith(prefix)));
    if (!matched) return undefined;
    fs.copyFileSync(checkpointStorage(paths, matched), paths[0]);
    return matched;
  }
  if (paths[0].startsWith("build/lean-cache/modules/")) {
    const storage = key + "." + paths[0].split("/")[3];
    fs.appendFileSync("requests", "get " + key + "\\n");
    if (throttleOnce(storage, options?.lookupOnly ? "lookup" : "get")) return undefined;
    if (process.env.CACHE_UPLOAD_VISIBILITY_DELAY && !options?.lookupOnly) return undefined;
    if (!fs.existsSync(storage)) return undefined;
    if (!options?.lookupOnly) fs.copyFileSync(storage, paths[0]);
    return key;
  }
  const path = key.startsWith("lean-shard-index-")
    ? (key.includes("-snapshot-") ? "build/lean-cache/shards/index.json"
      : "build/lean-cache/shards/payload/" + key.split("-").pop() + ".tar.gz") : wire;
  assert.deepEqual(paths, [path]);
  assert.deepEqual(prefixes, []);
  fs.appendFileSync("requests", "get " + key + "\\n");
  if (throttleOnce(key, "get")) return undefined;
  if (fs.existsSync(key + ".offline")) {
    fs.unlinkSync(key + ".offline");
    throw new Error("HTTP 503 Service Unavailable");
  }
  if (fs.existsSync(key + ".diagnostic")) {
    require("@actions/core").warning(fs.readFileSync(key + ".diagnostic", "utf8"));
    return undefined;
  }
  if (fs.existsSync(key + ".pending")) {
    fs.renameSync(key + ".pending", key);
    return undefined;
  }
  if (!fs.existsSync(key)) return undefined;
  if (!options?.lookupOnly) { fs.mkdirSync(require("node:path").dirname(path), {recursive: true}); fs.copyFileSync(key, path); }
  return key;
};
exports.saveCache = async function(paths, key) {
  if (key.startsWith("lean-compiler-")) {
    const storage = checkpointStorage(paths, key);
    if (key === process.env.ORPHAN_KEY) {
      const core = require("@actions/core");
      if (!fs.existsSync(storage + ".busy")) {
        fs.writeFileSync(storage + ".busy", "");
        core.warning("uploadCacheArchiveSDK: internal error uploading cache archive: The server is busy.");
      } else {
        core.warning("Unable to reserve cache: another job may be creating this cache.");
      }
      return -1;
    }
    if (throttleOnce(storage, "put")) return -1;
    if (fs.existsSync(storage) || fs.existsSync(storage + ".reserved")) return -1;
    fs.copyFileSync(paths[0], storage, fs.constants.COPYFILE_EXCL);
    return 1;
  }
  if (paths[0].startsWith("build/lean-cache/modules/")) {
    fs.appendFileSync("requests", "put " + key + "\\n");
    const storage = key + "." + paths[0].split("/")[3];
    if (throttleOnce(storage, "put")) {
      require("@actions/core").warning("Failed to save: another job may be creating this cache.");
      return -1;
    }
    if (process.env.MODULE_CACHE_WRITE_DENIED) {
      fs.copyFileSync(paths[0], storage, fs.constants.COPYFILE_EXCL);
      require("@actions/core").warning("Cache write denied: your cache is now read-only");
      return -1;
    }
    fs.copyFileSync(paths[0], storage, fs.constants.COPYFILE_EXCL);
    return 1;
  }
  assert.deepEqual(paths, [wire]);
  fs.appendFileSync("requests", "put " + key + "\\n");
  if (throttleOnce(key, "put")) return -1;
  if (fs.existsSync(key + ".reserved")) {
    fs.renameSync(key + ".reserved", key + ".pending");
    return -1;
  }
  fs.copyFileSync(wire, key, fs.constants.COPYFILE_EXCL);
  return 1;
};`);
  const env = {
    ...process.env,
    PATH: bin + ':' + process.env.PATH,
    GITHUB_WORKSPACE: root,
    RUNNER_TEMP: root,
    GITHUB_OUTPUT: join(root, 'outputs'),
    GITHUB_SHA: 'b'.repeat(40),
    GH_TOKEN: 'test',
    PYTHONPATH: process.env.LEAN_GENERATION_TEST_TOOLS || fileURLToPath(new URL('../../../tools/scripts/worktree', import.meta.url)),
    GITHUB_REF: 'refs/heads/dev',
    GITHUB_REF_PROTECTED: 'true',
    GITHUB_REPOSITORY: 'owner/repo',
    GITHUB_WORKFLOW_REF: 'owner/repo/.github/workflows/cache-release-publish.yml@refs/heads/dev',
    STRATALINT_CACHE_WRITES: 'true',
  };
  await writeFile(join(root, 'input.json'), bytes);
  await writeFile(join(root, 'requests'), '');
  const requests = () => readFile(join(root, 'requests'), 'utf8');
  const run = (event, operation, sha = digest, file = 'output.json') =>
    spawnSync(process.execPath, [action, operation, sha, file], {
      encoding: 'utf8', cwd: root, env: { ...env, GITHUB_EVENT_NAME: event },
    });
  return { root, requests, run, env };
}

async function compilerUnitFixture(t) {
  const workspace = await fixture(t);
  await writeFile(join(workspace.root, 'bin', 'mise'), `#!/usr/bin/env node
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const args = process.argv.slice(2);
const root = process.cwd();
const profile = require('node:path').join(root, 'Meta/module-plan');
const matrix = require('node:path').join(root, 'Meta/compiler-matrix');
if (args[1] === matrix) {
  const fs = require('node:fs');
  const temp = name => require('node:path').join(process.env.RUNNER_TEMP, name);
  assert.deepEqual(args, ['-C', matrix, 'exec', 'http:trureturing-compiler-cache',
    '--', '/usr/bin/env', '-C', root, 'trureturing-compiler-publication', 'select-compiler-matrix',
    temp('module-plan.json'), temp('compiler-bundle.json'), temp('compiler-receipts.json')]);
  assert.equal(process.env.MISE_OVERRIDE_CONFIG_FILENAMES, 'mise.toml');
  assert.equal(process.env.MISE_TRUSTED_CONFIG_PATHS, matrix + '/mise.toml');
  assert.equal(process.env.MISE_CEILING_PATHS, root + '/Meta');
  const bundle = JSON.parse(fs.readFileSync(args[11]));
  assert.equal(JSON.parse(fs.readFileSync(args[10])).source, process.env.COMPILER_SOURCE);
  assert.equal(bundle.receipts['a'.repeat(64)].version, 'verified');
  const id = process.env.COMPILER_BATCH;
  fs.appendFileSync('selector', id + '\\n');
  if (process.env.REJECT_MATRIX) process.exit(7);
  const { phase, assignment } = bundle.batches[id];
  fs.writeFileSync(args[12], JSON.stringify(id === '10' ? bundle.receipts : {}));
  process.stdout.write(JSON.stringify({ phase, assignment }));
  process.exit(0);
}
const shards = require('node:path').join(root, 'Meta/compiler-shard-worker');
if (args[1] === shards) {
  const fromTemp = file => require('node:path').join(process.env.RUNNER_TEMP, file);
  assert.deepEqual(args, ['-C', shards, 'exec', 'http:trureturing-compiler-cache',
    '--', '/usr/bin/env', '-C', root, 'trureturing-compiler-publication', 'run-compiler-shard-batch',
    fromTemp('module-plan.json'), fromTemp('compiler-assignment.json'),
    fromTemp('compiler-receipts.json'), fromTemp('compiler-result/result.json')]);
  assert.equal(process.env.LEAN_MODULE_ACTIONS_CACHE, '1');
  assert.equal(process.env.MISE_OVERRIDE_CONFIG_FILENAMES, 'mise.toml');
  assert.equal(process.env.MISE_TRUSTED_CONFIG_PATHS, shards + '/mise.toml');
  assert.equal(process.env.MISE_CEILING_PATHS, root + '/Meta');
  const fs = require('node:fs');
  assert.deepEqual(JSON.parse(fs.readFileSync(args[12])), {});
  const lanes = JSON.parse(fs.readFileSync(args[11]));
  fs.appendFileSync('native-batches', JSON.stringify(lanes) + '\\n');
  if (process.env.FAIL_BATCH) process.exit(7);
  fs.writeFileSync(args[13], JSON.stringify({ lanes }));
  process.exit(0);
}
if (args[1] === profile) {
  assert.deepEqual(args, ['-C', profile, 'exec', 'http:trureturing-compiler-cache',
    '--', '/usr/bin/env', '-C', root, 'trureturing-compiler-publication', 'compiler-receipts',
    require('node:path').join(process.env.RUNNER_TEMP, 'module-plan.json')]);
  assert.equal(process.env.LEAN_MODULE_ACTIONS_CACHE, '1');
  assert.equal(process.env.MISE_OVERRIDE_CONFIG_FILENAMES, 'mise.toml');
  assert.equal(process.env.MISE_TRUSTED_CONFIG_PATHS, profile + '/mise.toml');
  assert.equal(process.env.MISE_CEILING_PATHS, root + '/Meta');
  require('node:fs').appendFileSync('receipt-reader', 'read\\n');
  if (process.env.READER_FAILURE) {
    process.stdout.write('{');
    process.exit(7);
  }
  process.stdout.write('{}');
  process.exit(0);
}
assert.deepEqual(args.slice(0, -4), [
  '-C', 'Meta/compiler-assigned-units', 'exec', 'http:trureturing-compiled-judge-runtime',
  '--', '/usr/bin/env', '-C', root, 'trureturing-compiled-judge-runtime', '--host-root', root, 'compiler-units',
]);
const [plan, assignment, receipts, output] = args.slice(-4);
const child = spawnSync('python3', ['-B', 'tools/scripts/worktree/lean_module_cache.py', 'compiler-units',
  '--plan', plan, '--assignment', assignment, '--receipts', receipts, '--output', output], { stdio: 'inherit' });
if (child.error) throw child.error;
process.exit(child.status ?? 1);
`, { mode: 0o755 });
  return workspace;
}

test('protected dev CI receives its Omega upload receipt before the bytes become visible to a PR', async t => {
  const { root, env, requests } = await fixture(t);
  const key = 'omega-overlay-' + digest;
  const normal = { ...env, STRATALINT_CACHE_WRITES: '', GITHUB_EVENT_NAME: 'push',
    GITHUB_WORKFLOW_REF: 'owner/repo/.github/workflows/ci-current.yml@refs/heads/dev' };
  const invoke = (operation, key, changes, file) => spawnSync(process.execPath,
    [action, operation, key, digest, join(root, file)], { cwd: root, encoding: 'utf8', env: { ...normal, ...changes } });
  for (const overrides of [{ GITHUB_EVENT_NAME: 'pull_request' }, { GITHUB_REF_PROTECTED: 'false' },
      { GITHUB_REF: 'refs/heads/feature' }]) {
    assert.match(invoke('module-put', key, overrides, 'input.json').stderr, /protected dev Release publisher/);
  }
  assert.match(invoke('module-put', 'regular-shard', {}, 'input.json').stderr, /protected dev Release publisher/);
  const put = invoke('module-put', key, { CACHE_UPLOAD_VISIBILITY_DELAY: '1' }, 'input.json');
  assert.equal(put.status, 0, put.stderr);
  const get = invoke('module-get', key, { GITHUB_EVENT_NAME: 'pull_request' }, 'restored');
  assert.equal(get.status, 0, get.stderr);
  assert.equal(await readFile(join(root, 'restored'), 'utf8'), bytes);
  assert.deepEqual((await requests()).trim().split('\n'), ['get ' + key, 'put ' + key, 'get ' + key]);
  await writeFile(join(root, key + '.' + digest), 'damaged');
  assert.equal(invoke('module-get', key, { GITHUB_EVENT_NAME: 'pull_request' }, 'restored').status, 5);
});

test('a refused module write can still verify an exact cache entry', async t => {
  const { root, env, requests } = await fixture(t);
  const key = 'compiler-module-' + digest;
  const result = spawnSync(process.execPath,
    [action, 'module-put', key, digest, join(root, 'input.json')], {
      cwd: root, encoding: 'utf8',
      env: { ...env, GITHUB_EVENT_NAME: 'push', MODULE_CACHE_WRITE_DENIED: '1' },
    });
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual((await requests()).trim().split('\n'), [
    'get ' + key, 'put ' + key, 'get ' + key,
  ]);
});

test('Omega unit worker runs the budgeted assignment with action runtime and propagates child status', async t => {
  const { root, env } = await fixture(t);
  const githubEnv = join(root, 'github-env');
  await writeFile(githubEnv, '');
  await writeFile(join(root, 'bin', 'bash'), `#!/usr/bin/env node
const assert = require('node:assert/strict');
assert.deepEqual(process.argv.slice(2), ['.github/actions/lean-compile-layer/measure.sh', '--compile',
  'python3', '-B', 'src/D5Checks/unit_worker.py', '--ci',
  'plan.json', 'assignment.json', 'receipts.json', 'result.json']);
const env = process.env;
assert.equal(env.CI, 'true');
assert.equal(env.LEAN_NUM_THREADS, '1');
assert.equal(env.ACTIONS_RUNTIME_TOKEN, 'test-only');
if (env.TEST_CHILD_STATUS === 'SIGTERM') process.kill(process.pid, 'SIGTERM');
else process.exitCode = Number(env.TEST_CHILD_STATUS);
`, { mode: 0o755 });
  const child = status => spawnSync(process.execPath, [action], {
    cwd: root, encoding: 'utf8', env: { ...env, INPUT_OPERATION: 'omega-unit-worker', CI: 'true',
      LEAN_NUM_THREADS: '1', OMEGA_UNIT_PLAN: 'plan.json', OMEGA_UNIT_ASSIGNMENT: 'assignment.json',
      OMEGA_UNIT_RECEIPTS: 'receipts.json', OMEGA_UNIT_RESULT: 'result.json', GITHUB_ENV: githubEnv,
      ACTIONS_RUNTIME_TOKEN: 'test-only', TEST_CHILD_STATUS: status },
  });
  for (const code of [0, 42]) {
    const result = child(String(code));
    assert.equal(result.status, code, result.stderr);
  }
  assert.equal(child('SIGTERM').signal, 'SIGTERM');
  assert.equal(await readFile(githubEnv, 'utf8'), '');
});

test('Omega workers exchange content addressed within their exact CI run and candidate', async t => {
  const { root, env } = await fixture(t);
  const candidate = 'a'.repeat(40);
  const ref = 'refs/pull/12/merge';
  const key = 'omega-run-32-' + candidate + '-' + digest;
  const environment = { ...env, GITHUB_SHA: candidate, GITHUB_RUN_ID: '32', GITHUB_REF: ref,
    GITHUB_EVENT_NAME: 'pull_request', GITHUB_REF_PROTECTED: 'false',
    GITHUB_WORKFLOW_REF: env.GITHUB_REPOSITORY + '/.github/workflows/ci-current.yml@' + ref };
  const call = (operation, address, overrides = {}) => spawnSync(process.execPath,
    [action, operation, address, digest, join(root, operation === 'module-put' ? 'input.json' : 'output')],
    { cwd: root, encoding: 'utf8', env: { ...environment, ...overrides } });
  for (const altered of [{ GITHUB_RUN_ID: '31' }, { GITHUB_SHA: 'b'.repeat(40) }, { GITHUB_WORKFLOW_REF: 'other' }]) {
    assert.equal(call('module-put', key, altered).status, 1);
  }
  assert.equal(call('module-put', 'omega-overlay-' + digest).status, 1);
  const storage = join(root, key + '.' + digest);
  await writeFile(storage + '.lookup-429', '');
  await writeFile(storage + '.put-429', '');
  const put = call('module-put', key);
  assert.equal(put.status, 0, put.stderr);
  assert.equal(put.stdout.match(/Retrying Actions Cache request/g)?.length, 2);
  await writeFile(storage + '.get-429', '');
  const get = call('module-get', key);
  assert.equal(get.status, 0, get.stderr);
  assert.match(get.stdout, /Retrying Actions Cache request/);
  assert.equal(await readFile(join(root, 'output'), 'utf8'), bytes);
});

for (const event of ['push', 'pull_request']) {
  test(event + ' hit and miss perform zero cache writes', async t => {
    const { root, requests, run } = await fixture(t);
    const published = 'lean-generation-v1-' + digest;
    await writeFile(join(root, published), bytes);
    const hit = run(event, 'generation-get');
    assert.equal(hit.status, 0, hit.stderr);
    assert.equal(await readFile(join(root, 'output.json'), 'utf8'), bytes);
    const miss = run(event, 'generation-get', '0'.repeat(64));
    assert.equal(miss.status, 4);
    assert.match(miss.stderr, /missing Actions generation index/);
    const forbidden = run(event, 'generation-put', digest, 'input.json');
    assert.equal(forbidden.status, 1);
    assert.match(forbidden.stderr, /require the protected dev Release publisher/);
    assert.deepEqual((await requests()).trim().split('\n'), [
      'get ' + published,
      'get lean-generation-v1-' + '0'.repeat(64),
    ]);
  });
}

test('publisher retries verify existing bytes and conflicting contents fail', async t => {
  const { root, requests, run } = await fixture(t);
  for (const event of ['schedule', 'workflow_dispatch']) {
    const result = run(event, 'generation-put', digest, 'input.json');
    assert.equal(result.status, 0, result.stderr);
  }
  assert.equal((await requests()).split('\n').filter(line => line.startsWith('put ')).length, 1);
  assert.equal(await readFile(join(root, 'bin/installs'), 'utf8'), 'install\n');
  await writeFile(join(root, 'lean-generation-v1-' + digest), 'different');
  const corruptRead = run('push', 'generation-get');
  assert.equal(corruptRead.status, 5);
  const conflict = run('schedule', 'generation-put', digest, 'input.json');
  assert.equal(conflict.status, 1);
  assert.match(conflict.stderr, /corrupt Actions generation index/);
  assert.equal((await requests()).split('\n').filter(line => line.startsWith('put ')).length, 1);
});

test('publisher verifies compiler receipts once and waits for cache throttling or a concurrent upload', async t => {
  const { root, requests, run } = await fixture(t);
  const key = 'lean-generation-v1-' + digest;
  const publish = () => run('push', 'compiler-receipts-put', digest, 'input.json');
  await writeFile(join(root, key + '.get-429'), '');
  await writeFile(join(root, key + '.put-429'), '');
  const stored = publish();
  assert.equal(stored.status, 0, stored.stderr);
  assert.equal(await readFile(join(root, key), 'utf8'), bytes);
  assert.deepEqual((await requests()).trim().split('\n'), ['get ' + key, 'get ' + key, 'put ' + key, 'put ' + key]);
  await writeFile(join(root, 'requests'), '');
  const existing = publish();
  assert.equal(existing.status, 0, existing.stderr);
  assert.equal(await requests(), 'get ' + key + '\n');
  await rm(join(root, key));
  await writeFile(join(root, key + '.reserved'), bytes);
  const race = publish();
  assert.equal(race.status, 0, race.stderr);
  assert.equal((await requests()).split('\n').filter(line => line.startsWith('put ')).length, 1);
  await writeFile(join(root, key), 'different');
  assert.match(publish().stderr, /corrupt Actions generation index/);
  await writeFile(join(root, 'input.json'), 'changed');
  assert.match(publish().stderr, /generation index digest mismatch/);
  assert.equal(run('pull_request', 'compiler-receipts-put', digest, 'input.json').status, 1);
});

test('assigned compiler workers read parent receipts and legacy workers discover their own', async t => {
  const { root, env } = await compilerUnitFixture(t);
  const key = '1'.repeat(64);
  const receipts = JSON.stringify({ [key]: { sha256: digest, bytes: 16, version: 'test-checkpoint' } });
  env.GITHUB_EVENT_PATH = join(root, 'dispatch-event.json');
  await writeFile(env.GITHUB_EVENT_PATH, JSON.stringify({ repository: { default_branch: 'dev' } }));
  await writeFile(join(root, 'bin', 'python3'), `#!/bin/sh
set -eu
printf '%s\\n' "$3" >> compiler-calls
case "$3" in
  compiler-receipts) exit 91 ;;
  compiler-units) cp "$9" received-receipts.json; echo "$LEAN_COMPILER_UNIT_LOOKUP" > lookup-enabled ;;
esac
`, { mode: 0o755 });
  function assigned(receiptInput, receiptDigest = '') {
    return spawnSync(process.execPath, [action, 'compiler-assigned'], {
      encoding: 'utf8', cwd: root, env: {
        ...env,
        GITHUB_EVENT_NAME: 'workflow_dispatch',
        GITHUB_WORKFLOW_REF: 'owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev',
        COMPILER_PHASE: 'units',
        COMPILER_ASSIGNMENT: JSON.stringify([key]),
        COMPILER_RECEIPTS: receiptInput,
        COMPILER_RECEIPT_DIGEST: receiptDigest,
      },
    });
  }
  const fromParent = assigned(gzipSync(receipts).toString('base64'));
  assert.equal(fromParent.status, 0, fromParent.stderr);
  assert.equal((await readFile(join(root, 'lookup-enabled'), 'utf8')).trim(), '1');
  await writeFile(env.GITHUB_EVENT_PATH, JSON.stringify({ repository: { default_branch: 'main' } }));
  assert.equal(await readFile(join(root, 'received-receipts.json'), 'utf8'), receipts);
  assert.equal(await readFile(join(root, 'compiler-calls'), 'utf8'), 'compiler-units\n');
  const legacy = assigned('');
  assert.equal(legacy.status, 0, legacy.stderr);
  assert.equal((await readFile(join(root, 'lookup-enabled'), 'utf8')).trim(), '0');
  assert.equal(await readFile(join(root, 'received-receipts.json'), 'utf8'), '{}');
  assert.equal(await readFile(join(root, 'compiler-calls'), 'utf8'), 'compiler-units\ncompiler-units\n');
  assert.equal(await readFile(join(root, 'receipt-reader'), 'utf8'), 'read\n');
  env.READER_FAILURE = '1';
  assert.notEqual(assigned('').status, 0);
  assert.equal(await readFile(join(root, 'compiler-receipts.json'), 'utf8'), '{}');
  assert.equal(await readFile(join(root, 'compiler-calls'), 'utf8'), 'compiler-units\ncompiler-units\n');
  const receiptDigest = createHash('sha256').update(receipts).digest('hex');
  const cacheKey = join(root, 'lean-generation-v1-' + receiptDigest);
  await writeFile(cacheKey + '.pending', receipts);
  await writeFile(cacheKey + '.get-429', '');
  await writeFile(cacheKey + '.offline', '');
  const fromCache = assigned('', receiptDigest);
  assert.equal(fromCache.status, 0, fromCache.stderr);
  assert.equal(await readFile(join(root, 'receipt-reader'), 'utf8'), 'read\nread\n');
  assert.equal(await readFile(join(root, 'received-receipts.json'), 'utf8'), receipts);
  await rm(join(root, 'received-receipts.json'));
  await rm(cacheKey);
  for (const warning of ['HTTP 403 Forbidden', "You've hit a rate limit, your rate limit will reset in 180 seconds"]) {
    await writeFile(cacheKey + '.diagnostic', warning);
    const failed = assigned('', receiptDigest);
    assert.equal(failed.status, 1, failed.stderr);
    assert.ok(failed.stderr.includes(warning));
  }
  await assert.rejects(readFile(join(root, 'received-receipts.json')), { code: 'ENOENT' });
});

test('publication tools follow the source pin and only overlay a separately pinned transport', async t => {
  const script = await readFile(new URL('../../scripts/install-release-tools.sh', import.meta.url));
  for (const [source, publisher] of [['', ''], ['', 'current'], ['old', ''], ['old', 'old'], ['old', 'current']]) {
    const root = await mkdtemp(join(tmpdir(), 'release-tools-'));
    t.after(() => rm(root, { recursive: true, force: true }));
    const controller = join(root, 'release-workflow');
    const install = join(controller, '.github/scripts/install-release-tools.sh');
    const transport = 'tools/scripts/worktree';
    const sourceEntry = join(root, '.github/actions/lean-cache-shards/run.mjs');
    for (const [dir, pin] of [[root, source], [controller, publisher]]) {
      for (const path of ['.github/scripts', '.github/actions/lean-cache-shards', 'Meta', transport]) {
        await mkdir(join(dir, path), { recursive: true });
      }
      await writeFile(join(dir, '.github/actions/lean-cache-shards/run.mjs'), dir);
      if (pin) await writeFile(join(dir, 'Meta/tools-release.json'), pin);
    }
    await writeFile(install, script);
    await writeFile(join(root, 'python3'), `#!/bin/sh
set -eu
base=$(dirname "$1")/../..
pin=$(cat "$base/Meta/tools-release.json")
printf '%s\\n' "$pin"
if [ "$pin" = old ]; then
  test "$#" = 1
else
  test "$2" = --archive-only && test "$3" = --cache-from && test "$4" = "$PWD"
fi
if [ "$pin" = "$FAIL" ]; then exit 27; fi
for file in lean_module_remote.py lean_generation_objects.py; do
  printf '%s' "$pin" > "$base/${transport}/$file"
done
`, { mode: 0o755 });
    const run = (args, fail = '') => spawnSync('bash', [install, ...args], {
      cwd: root, encoding: 'utf8', env: { PATH: root + ':/usr/bin:/bin', FAIL: fail },
    });
    const overlay = source && publisher && source !== publisher;
    const result = run([]);
    assert.equal(result.status, 0, source + '/' + publisher + ': ' + result.stderr);
    assert.equal(result.stdout, (source ? 'old\n' : '') + (overlay ? 'current\n' : ''));
    const only = run(['--transport-only']);
    assert.equal(only.status, 0, only.stderr);
    assert.equal(only.stdout, overlay ? 'current\n' : '');
    if (!source) {
      assert.equal(await readFile(sourceEntry, 'utf8'), root);
      assert.deepEqual(await readdir(join(root, transport)), []);
      continue;
    }
    for (const name of ['lean_module_remote.py', 'lean_generation_objects.py']) {
      assert.equal(await readFile(join(root, transport, name), 'utf8'), overlay ? publisher : source);
    }
    assert.equal(run([], source).status, 27);
    if (overlay) assert.equal(run(['--transport-only'], publisher).status, 27);
  }
});

test('historical compiler jobs use the protected checkpoint CLI and the pinned assignment action', async t => {
  const { root, env } = await fixture(t);
  const dir = join(root, '.github/actions/lean-cache-shards');
  await mkdir(dir, { recursive: true });
  const entry = join(dir, 'run.mjs');
  await writeFile(entry, "console.log('historical assignment');");
  const install = fileURLToPath(new URL('../../scripts/install-release-tools.sh', import.meta.url));
  for (let attempt = 0; attempt < 2; attempt++) {
    const setup = spawnSync('bash', [install, '--compiler-checkpoints-only'], { cwd: root, encoding: 'utf8' });
    assert.equal(setup.status, 0, setup.stderr);
  }
  const invoke = args => spawnSync(process.execPath, [entry, ...args], {
    cwd: root, env: { ...env, GITHUB_EVENT_NAME: 'pull_request' }, encoding: 'utf8',
  });
  assert.equal(invoke(['compiler-assigned']).stdout.trim(), 'historical assignment');
  const denied = invoke(['compiler-cache-get']);
  assert.equal(denied.status, 1);
  assert.match(denied.stderr, /protected dev Release publisher/);
});

test('compiler checkpoints cross runners, verify reserved entries and rebuild only on eviction', async t => {
  const publisher = await fixture(t);
  const worker = await fixture(t);
  const storage = join(publisher.root, 'cache');
  await mkdir(storage);
  const env = { CHECKPOINT_STORE: storage, GITHUB_EVENT_NAME: 'push' };
  const invoke = (runner, args, overrides = {}) => spawnSync(process.execPath, [action, ...args], {
    cwd: runner.root, env: { ...runner.env, ...env, ...overrides }, encoding: 'utf8',
  });
  const size = Buffer.byteLength(bytes);
  const input = join(publisher.root, 'input.json');
  const output = join(worker.root, 'restored');
  await writeFile(join(worker.root, 'bin/gh'), `#!/bin/sh
case "$*" in
  *actions/caches*key=lean-compiler-*)
    if [ -f limited ]; then
      rm limited
      printf 'HTTP/2.0 403 Forbidden\\r\\nRetry-After: 0\\r\\n\\r\\n{}'
      echo 'gh: API rate limit exceeded (HTTP 403)' >&2
      exit 1
    fi
    printf 'HTTP/2.0 200 OK\\r\\n\\r\\n'
    cat inventory ;;
  *) exit 2 ;;
esac
`, { mode: 0o755 });
  for (const kind of ['unit', 'catalog']) {
    const id = kind === 'catalog' ? digest : 'a'.repeat(64);
    const address = [kind, id, digest, String(size)];
    const key = ['lean-compiler', kind, 'v1', id, digest, size].join('-');
    const put = ['compiler-cache-put', ...address, input];
    const child = { GITHUB_WORKFLOW_REF: 'owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev',
      GITHUB_EVENT_NAME: 'workflow_dispatch' };
    const childRead = invoke(worker, ['compiler-cache-get', ...address, output], child);
    assert.equal(childRead.status, kind === 'unit' ? 4 : 1);
    assert.equal(invoke(publisher, put, { ...child, GITHUB_REF_PROTECTED: 'false' }).status, 1);
    const get = ['compiler-cache-get', ...address, output];
    assert.equal(invoke(publisher, put, { GITHUB_EVENT_NAME: 'pull_request' }).status, 1);
    if (kind === 'unit') await writeFile(join(storage, key + '.put-429'), '');
    const stored = invoke(publisher, put);
    if (kind === 'unit') assert.match(stored.stdout, /Retrying Actions Cache request/);
    assert.equal(stored.status, 0, stored.stderr);
    if (kind === 'unit') {
      const event = join(worker.root, 'event.json');
      const result = join(worker.root, 'lookup.json');
      const lookup = (overrides = {}) => invoke(worker, ['compiler-cache-lookup', kind, id, result],
        { ...child, GITHUB_EVENT_PATH: event, ...overrides });
      await writeFile(event, JSON.stringify({ repository: { default_branch: 'main' } }));
      assert.equal(lookup().status, 4);
      await writeFile(event, JSON.stringify({ repository: { default_branch: 'dev' } }));
      const found = lookup();
      assert.equal(found.status, 0, found.stderr);
      assert.deepEqual(JSON.parse(await readFile(result)), { sha256: digest, bytes: size });
      const miss = invoke(worker, ['compiler-cache-lookup', 'unit', 'b'.repeat(64), result],
        { ...child, GITHUB_EVENT_PATH: event });
      assert.equal(miss.status, 4);
      assert.match(lookup({ LOOKUP_RESULT: key.replace(id, 'c'.repeat(64)) }).stderr, /unexpected compiler checkpoint/);
      assert.match(lookup({ LOOKUP_SERVICE_FAILURE: '1' }).stderr, /503/);
      assert.match(lookup({ GITHUB_REF_PROTECTED: 'false' }).stderr, /protected dev/);
    }
    const row = { key, version: 'sdk-version', ref: 'refs/heads/dev' };
    const inventory = [row, { ...row, ref: 'refs/heads/pr' }, { ...row, version: 'different' },
      { ...row, key: key + 'x' }, { ...row, key: key.replace(digest, 'bad') }];
    await writeFile(join(worker.root, 'inventory'), JSON.stringify({ actions_caches: inventory }));
    if (kind === 'unit') await writeFile(join(worker.root, 'limited'), '');
    const listFile = join(worker.root, 'listed.json');
    const listed = invoke(worker, ['compiler-cache-list', kind, listFile]);
    assert.equal(listed.status, 0, listed.stderr);
    if (kind === 'unit') assert.match(listed.stdout, /inventory page 1 rate limited/);
    assert.deepEqual(JSON.parse(await readFile(listFile)), [{ id, sha256: digest, bytes: size }]);
    if (kind === 'unit') await writeFile(join(storage, key + '.get-429'), '');
    const restored = invoke(worker, get);
    if (kind === 'unit') assert.match(restored.stdout, /Retrying Actions Cache request/);
    assert.equal(restored.status, 0, restored.stderr);
    assert.equal(await readFile(output, 'utf8'), bytes);
    await rm(output);
    const cacheFile = join(storage, key);
    if (kind === 'unit') {
      const throttled = invoke(worker, get, { THROTTLE_ONCE: 'true' });
      assert.equal(throttled.status, 0, throttled.stderr);
      assert.match(throttled.stderr, /429.*Too Many Requests/);
      assert.equal(await readFile(output, 'utf8'), bytes);
      await rm(output);
    }
    await writeFile(cacheFile, 'x'.repeat(size));
    assert.match(invoke(worker, get).stderr, /checksum or length mismatch/);
    assert.match(invoke(publisher, put).stderr, /checksum or length mismatch/);
    await assert.rejects(readFile(output), { code: 'ENOENT' });
    await rm(cacheFile);
    assert.equal(invoke(worker, get).status, 4);
    for (const level of ['warning', 'error']) {
      const outage = invoke(worker, get, { RESTORE_DIAGNOSTIC: level });
      assert.equal(outage.status, 1, outage.stderr);
      assert.match(outage.stderr, /cache service failure/);
    }
    await writeFile(cacheFile + '.reserved', bytes);
    const race = invoke(publisher, put);
    assert.equal(race.status, 0, race.stderr);
    if (kind === 'unit') {
      await rm(cacheFile);
      const recover = invoke(publisher, put, { ORPHAN_KEY: key });
      assert.equal(recover.status, 0, recover.stderr);
      assert.match(recover.stdout, /Retrying Actions Cache request/);
      await rm(cacheFile + '.busy');
      const retryKeys = (await readdir(storage)).filter(candidate => candidate.startsWith(key + '-retry-'));
      assert.equal(retryKeys.length, 1);
      assert.match(retryKeys[0].slice(key.length), /^-retry-[0-9a-f]{16}$/);
      const retried = invoke(worker, get, child);
      assert.equal(retried.status, 0, retried.stderr);
      assert.equal(await readFile(output, 'utf8'), bytes);
      const lookup = invoke(worker, ['compiler-cache-lookup', kind, id, join(worker.root, 'lookup.json')],
        { ...child, GITHUB_EVENT_PATH: join(worker.root, 'event.json') });
      assert.equal(lookup.status, 0, lookup.stderr);
      assert.deepEqual(JSON.parse(await readFile(join(worker.root, 'lookup.json'))), { sha256: digest, bytes: size });
      await writeFile(join(worker.root, 'inventory'), JSON.stringify({ actions_caches: [{ ...row, key: retryKeys[0] }] }));
      assert.equal(invoke(worker, ['compiler-cache-list', kind, listFile]).status, 0);
      assert.deepEqual(JSON.parse(await readFile(listFile)), [{ id, sha256: digest, bytes: size }]);
      assert.equal(invoke(publisher, put, { ORPHAN_KEY: key }).status, 0);
      assert.equal((await readdir(storage)).filter(candidate => candidate.startsWith(key + '-retry-')).length, 1);
    }
  }
  const invalidCatalog = invoke(publisher, ['compiler-cache-put', 'catalog', 'a'.repeat(64), digest, String(size), input]);
  assert.match(invalidCatalog.stderr, /invalid compiler checkpoint address/);
});

test('compiler catalog payload restores recover from a sole bare SDK diagnostic and verify the bytes', async t => {
  const { root, env } = await fixture(t);
  const storage = join(root, 'cache');
  await mkdir(storage);
  const size = String(Buffer.byteLength(bytes));
  const address = ['catalog', digest, digest, size];
  const key = ['lean-compiler', 'catalog', 'v1', digest, digest, size].join('-');
  const entry = join(storage, key);
  const input = join(root, 'input.json');
  const output = join(root, 'restored');
  const trace = join(root, 'requests');
  const warning = ['warning', 'Failed to restore: '];
  const error = ['error', warning[1]];
  const denied = ['error', 'Failed to restore: HTTP 403 Forbidden'];
  const unavailable = ['warning', 'HTTP 503 Service Unavailable'];
  const throttled = ['warning', 'Failed to GetCacheEntryDownloadURL: Rate limited: ' +
    'Failed request: (429) Too Many Requests: previous response was HTTP 403'];
  const invoke = async (args, replay, overrides = {}) => {
    await writeFile(trace, '');
    const result = spawnSync(process.execPath, [action, ...args], {
      cwd: root, encoding: 'utf8', timeout: 40000, env: {
        ...env, GITHUB_EVENT_NAME: 'push', CHECKPOINT_STORE: storage,
        CHECKPOINT_RESTORE_TRACE: trace, CHECKPOINT_RESTORE_REPLAY: JSON.stringify(replay), ...overrides,
      },
    });
    assert.ifError(result.error);
    return { ...result, keys: (await readFile(trace, 'utf8')).trim().split('\n').filter(Boolean) };
  };
  const get = ['compiler-cache-get', ...address, output];
  const put = ['compiler-cache-put', ...address, input];
  await writeFile(entry, bytes);
  const restored = await invoke(get, [[warning]]);
  assert.equal(restored.status, 0, restored.stderr);
  assert.deepEqual(restored.keys, [key, key]);
  assert.equal(await readFile(output, 'utf8'), bytes);
  await rm(output);

  await t.test('named transient backoff continues after the bare retry', async () => {
    const recovered = await invoke(get, [[warning], [unavailable], [throttled]]);
    assert.equal(recovered.status, 0, recovered.stderr);
    assert.deepEqual(recovered.keys, [key, key, key, key]);
    assert.equal(recovered.stdout.match(/Retrying Actions Cache request in/g)?.length, 2);
    assert.equal(await readFile(output, 'utf8'), bytes);
    await rm(output);
  });

  await t.test('bare and named diagnostics in one request fail before a later hit', async () => {
    const mixed = await invoke(get, [[warning, unavailable]]);
    assert.equal(mixed.status, 1, mixed.stderr);
    assert.match(mixed.stderr, /compiler-cache-get catalog restore: HTTP 503 Service Unavailable/);
    assert.deepEqual(mixed.keys, [key]);
    await assert.rejects(readFile(output), { code: 'ENOENT' });
  });

  const readback = await invoke(put, [[error]]);
  assert.equal(readback.status, 0, readback.stderr);
  assert.deepEqual(readback.keys, [key, key]);
  assert.equal(await readFile(entry, 'utf8'), bytes);
  const missedReadback = await invoke(put, [[warning], []]);
  assert.equal(missedReadback.status, 1, missedReadback.stderr);
  assert.match(missedReadback.stderr, /compiler-cache-put catalog readback: cache miss/);
  assert.deepEqual(missedReadback.keys, [key, key]);

  for (const [args, context] of [[get, 'restore'], [put, 'readback']]) {
    await t.test(`${args[0]} stops on catalog read denial despite transient diagnostics`, async denialTest => {
      denialTest.after(() => rm(output, { force: true }));
      const policyDenial = 'Failed to restore: cache read denied: scope lookup returned 503';
      const authResponse = 'Failed to restore: Failed to GetCacheEntryDownloadURL: ' +
        'Received non-retryable error: Failed request: (403) Forbidden: scope lookup returned 503';
      for (const [replay, detail] of [
        [[[warning], [['warning', policyDenial]]], policyDenial],
        [[[unavailable, ['warning', authResponse], throttled]], authResponse],
        [[[['throw', 'scope lookup returned 503', 401]]], 'HTTP 401: scope lookup returned 503'],
      ]) {
        const failed = await invoke(args, replay);
        assert.equal(failed.status, 1, failed.stderr || failed.stdout);
        assert.ok(failed.stderr.includes(`${args[0]} catalog ${context}: ${detail}`), failed.stderr);
        assert.deepEqual(failed.keys, replay.map(() => key));
        await assert.rejects(readFile(output), { code: 'ENOENT' });
        assert.equal(await readFile(entry, 'utf8'), bytes);
      }
    });
  }

  for (const [replay, diagnostic] of [
    [[[warning], [warning]], /compiler-cache-get catalog restore: Failed to restore: /],
    [[[warning], []], /compiler-cache-get catalog restore: cache miss/],
    [[[error], [unavailable], []], /compiler-cache-get catalog restore: cache miss/],
    [[[error], [unavailable], [warning]], /compiler-cache-get catalog restore: Failed to restore: /],
    [[[denied, warning]], /compiler-cache-get catalog restore: Failed to restore: HTTP 403 Forbidden/],
    [[[warning, denied, unavailable]], /compiler-cache-get catalog restore: Failed to restore: HTTP 403 Forbidden/],
    [[[warning], [denied, unavailable]], /compiler-cache-get catalog restore: Failed to restore: HTTP 403 Forbidden/],
    [[[warning, error]], /compiler-cache-get catalog restore: Failed to restore: /],
    [[[['warning', 'Failed to restore:']]], /Failed to restore:/],
  ]) {
    const failed = await invoke(get, replay);
    assert.equal(failed.status, 1, failed.stderr);
    assert.match(failed.stderr, diagnostic);
    assert.deepEqual(failed.keys, replay.map(() => key));
    await assert.rejects(readFile(output), { code: 'ENOENT' });
  }

  await writeFile(entry, 'x'.repeat(Number(size)));
  const corrupt = await invoke(get, [[warning]]);
  assert.equal(corrupt.status, 1, corrupt.stderr);
  assert.match(corrupt.stderr, /checksum or length mismatch/);
  assert.deepEqual(corrupt.keys, [key, key]);
  await assert.rejects(readFile(output), { code: 'ENOENT' });
  await rm(entry);
  await t.test('bare and named diagnostics in one request fail before a later miss', async () => {
    const mixed = await invoke(get, [[unavailable, error]]);
    assert.equal(mixed.status, 1, mixed.stderr);
    assert.match(mixed.stderr, /compiler-cache-get catalog restore: HTTP 503 Service Unavailable/);
    assert.deepEqual(mixed.keys, [key]);
    await assert.rejects(readFile(output), { code: 'ENOENT' });
  });
  const miss = await invoke(get, []);
  assert.equal(miss.status, 4, miss.stderr);
  assert.deepEqual(miss.keys, [key]);

  const unitKey = key.replace('-catalog-', '-unit-');
  const unit = await invoke(['compiler-cache-get', 'unit', ...address.slice(1), output], [[warning]]);
  assert.equal(unit.status, 1, unit.stderr);
  assert.deepEqual(unit.keys, [unitKey]);
  const event = join(root, 'event.json');
  await writeFile(event, JSON.stringify({ repository: { default_branch: 'dev' } }));
  const lookup = await invoke(['compiler-cache-lookup', 'unit', digest, output], [[warning]], { GITHUB_EVENT_PATH: event });
  assert.equal(lookup.status, 1, lookup.stderr);
  assert.match(lookup.stderr, /Failed to restore: /);
  assert.deepEqual(lookup.keys, ['lean-compiler-unit-v1-' + digest + '-']);

  await writeFile(entry + '.reserved', bytes);
  // The original reservation stays invisible for the existing publication window.
  const fallback = await invoke(put, [[], [], [], [], [], [], [warning]]);
  assert.equal(fallback.status, 0, fallback.stderr);
  assert.deepEqual(fallback.keys.slice(0, 6), Array(6).fill(key));
  const retryKey = fallback.keys[6];
  assert.equal(retryKey.slice(0, key.length), key);
  assert.match(retryKey.slice(key.length), /^-retry-[0-9a-f]{16}$/);
  assert.deepEqual(fallback.keys.slice(6), [retryKey, retryKey]);
  assert.equal(await readFile(join(storage, retryKey), 'utf8'), bytes);
});

test('publisher pins dev directly and recovers the original source on retry', async t => {
  const { root } = await fixture(t);
  const tip = 'b'.repeat(40);
  const earlier = 'a'.repeat(40);
  await writeFile(join(root, 'bin/gh'), `#!/bin/sh
case "$*" in
  *actions/runs/7/artifacts*) if test "$GITHUB_RUN_ATTEMPT" = 1; then echo "unexpected artifact read on first attempt" >&2; exit 2; fi ;;
esac
case "$*" in
  *actions/runs/7/artifacts*page=2) echo '{"artifacts":[{"name":"generation-pin-7","expired":false}]}' ;;
  *actions/runs/7/artifacts*)
    if test -f pin-exists; then printf 'HTTP/2.0 200 OK\\r\\nLink: <next>; rel="next"\\r\\n\\r\\n'; fi
    echo '{"artifacts":[]}' ;;
  *actions/runs/7/jobs*) if test -f pin-was-successful; then echo '{"jobs":[{"name":"pin","conclusion":"success"}]}'; else echo '{"jobs":[{"name":"pin","conclusion":"failure"}]}'; fi ;;
  *branches/dev*) echo '{"protected":true,"commit":{"sha":"${tip}"}}' ;;
  'run download 7 '*) echo '${earlier}' > pin/source ;;
  *compare/*) echo '{"merge_base_commit":{"sha":"${earlier}"}}' ;;
  *) echo "Unexpected request $*" >&2; exit 2 ;;
esac
`, { mode: 0o755 });
  const command = fileURLToPath(new URL('pin-source.py', import.meta.url));
  const invoke = (attempt) => spawnSync('python3', ['-B', command], { cwd: root, encoding: 'utf8', env: {
    ...process.env, PATH: join(root, 'bin') + ':' + process.env.PATH,
    GITHUB_RUN_ID: '7', GITHUB_RUN_ATTEMPT: attempt, GITHUB_REPOSITORY: 'owner/repo',
    RUNNER_TEMP: root, GITHUB_OUTPUT: join(root, 'outputs'),
  }});
  const first = invoke('1');
  assert.equal(first.status, 0, first.stderr);
  assert.equal(await readFile(join(root, 'outputs'), 'utf8'), 'source=' + tip + '\nupload=true\n');
  await rm(join(root, 'outputs'));
  // A retry can pin dev if the previous attempt failed before saving its pin.
  const retry = invoke('2');
  assert.equal(retry.status, 0, retry.stderr);
  assert.equal(await readFile(join(root, 'outputs'), 'utf8'), 'source=' + tip + '\nupload=true\n');
  await writeFile(join(root, 'pin-was-successful'), '');
  assert.equal(invoke('2').status, 1);
  await writeFile(join(root, 'pin-exists'), '');
  const resume = invoke('2');
  assert.equal(resume.status, 0, resume.stderr);
  assert.match(await readFile(join(root, 'outputs'), 'utf8'), new RegExp('source=' + earlier + '\\nupload=false\\n$'));
});

test('protected publication retries rate-limited pin reads within its budget', async t => {
  const { root, env } = await fixture(t);
  const command = fileURLToPath(new URL('pin-source.py', import.meta.url));
  const harness = join(root, 'pin-clock.py');
  await writeFile(harness, `
import runpy
import sys
import time
from types import SimpleNamespace
def sleep(seconds):
    with open("sleeps", "a") as log:
        print(seconds, file=log)
pin = runpy.run_path(sys.argv[1])["pin"]
pin.__globals__["time"] = SimpleNamespace(time=lambda: 1000, monotonic=time.monotonic, sleep=sleep)
pin()
`);
  await writeFile(join(root, 'bin/gh'), `#!/bin/sh
set -eu
if test -f next && test "$1" = "$TEST_OPERATION"; then
  cat next
  if test "$TEST_PERSISTENT" = false; then rm next; fi
  echo "gh: $TEST_ERROR" >&2
  exit 1
fi
case "$*" in
  *branches/dev) printf 'HTTP/2.0 200 OK\\r\\n\\r\\n{"protected":true,"commit":{"sha":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"}}' ;;
  *actions/runs/7/artifacts*) echo '{"artifacts":[{"name":"generation-pin-7","expired":false}]}' ;;
  'run download '*) echo 'bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb' > pin/source ;;
  'api rate_limit '*) echo 1400 ;;
  *) exit 2 ;;
esac
`, { mode: 0o755 });
  const invoke = async (headers, error, operation = 'api', persistent = false) => {
    await rm(join(root, 'sleeps'), { force: true });
    await writeFile(join(root, 'next'), headers + '\r\n\r\n{}');
    return spawnSync('python3', ['-B', harness, command], { cwd: root, encoding: 'utf8', env: { ...env,
      GITHUB_RUN_ID: '7', GITHUB_RUN_ATTEMPT: operation === 'api' ? '1' : '2',
      TEST_ERROR: error, TEST_OPERATION: operation, TEST_PERSISTENT: String(persistent) } });
  };
  const primary = await invoke('HTTP/2.0 403 Forbidden\r\nX-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 1400',
    'API rate limit exceeded for installation (HTTP 403)');
  assert.equal(primary.status, 0, primary.stderr);
  assert.equal(await readFile(join(root, 'sleeps'), 'utf8'), '401\n');
  const secondary = await invoke('HTTP/2.0 429 Too Many Requests\r\nRetry-After: 7', 'HTTP 429');
  assert.equal(secondary.status, 0, secondary.stderr);
  assert.equal(await readFile(join(root, 'sleeps'), 'utf8'), '7\n');
  const denied = await invoke('HTTP/2.0 403 Forbidden', 'Resource not accessible by integration (HTTP 403)');
  assert.notEqual(denied.status, 0);
  await assert.rejects(readFile(join(root, 'sleeps')), { code: 'ENOENT' });
  const expired = await invoke('HTTP/2.0 403 Forbidden\r\nRetry-After: 3950', 'HTTP 403');
  assert.notEqual(expired.status, 0);
  await assert.rejects(readFile(join(root, 'sleeps')), { code: 'ENOENT' });
  const repeated = await invoke('HTTP/2.0 429 Too Many Requests', 'HTTP 429', 'api', true);
  assert.notEqual(repeated.status, 0);
  assert.equal(await readFile(join(root, 'sleeps'), 'utf8'), '60\n120\n240\n');
  const download = await invoke('', 'API rate limit exceeded for installation (HTTP 403)', 'run');
  assert.equal(download.status, 0, download.stderr);
  assert.equal(await readFile(join(root, 'sleeps'), 'utf8'), '401\n');
});

test('truth publication follows the completed release on protected dev and keeps its first pin', async t => {
  const { root, env } = await fixture(t);
  const pinned = 'b'.repeat(40);
  const marker = join(root, 'marker.json');
  const ref = 'refs/heads/lean-modules-published-report';
  const outputs = join(root, 'outputs');
  const version = 'lean-modules-' + pinned + '-report';
  const report = JSON.stringify({ schema: 'lean-module-shards-v1', version, source: pinned,
    kind: 'report', compiler_version: 'lean-modules-' + pinned });
  await writeFile(join(root, 'index.json'), report);
  await writeFile(join(root, 'release.json'), JSON.stringify({ tag_name: version, draft: false, prerelease: false,
    assets: [{ id: 123, state: 'uploaded', name: 'index.json', size: Buffer.byteLength(report),
      digest: 'sha256:' + createHash('sha256').update(report).digest('hex') }] }));
  await writeFile(join(root, 'bin/gh'), `#!/bin/sh
case "$*" in
  *actions/runs/7/artifacts*) cat artifacts.json ;;
  *git/matching-refs/heads/lean-modules-published-report) cat marker.json ;;
  *git/matching-refs/tags/lean-modules-*) cat tag-refs.json ;;
  *releases/tags/lean-modules-*) cat release.json ;;
  *releases/assets/123) cat index.json ;;
  *branches/dev*) echo '{"protected":true,"commit":{"sha":"${pinned}"}}' ;;
  'run download 7 '*) echo '${pinned}' > pin/source ;;
  *) exit 2 ;;
esac
`, { mode: 0o755 });
  const command = fileURLToPath(new URL('pin-source.py', import.meta.url));
  const invoke = (name, attempt = '1') => spawnSync('python3', ['-B', command, '--published', 'report'], {
    cwd: root, encoding: 'utf8', env: { ...env, GITHUB_EVENT_NAME: name,
      GITHUB_RUN_ID: '7', GITHUB_RUN_ATTEMPT: attempt, GITHUB_OUTPUT: outputs },
  });
  await writeFile(join(root, 'artifacts.json'), '{"artifacts":[]}');
  await writeFile(join(root, 'tag-refs.json'), '[]');
  await writeFile(marker, JSON.stringify([{ ref: ref + '-old', object: { sha: pinned } }]));
  const absent = invoke('schedule');
  assert.equal(absent.status, 0, absent.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=\nupload=false\n');
  await rm(outputs);
  await writeFile(join(root, 'tag-refs.json'), JSON.stringify([{ ref: 'refs/tags/' + version,
    object: { type: 'commit', sha: pinned } }]));
  await writeFile(marker, JSON.stringify([{ ref, object: { sha: pinned } }]));
  for (const name of ['schedule', 'workflow_run', 'workflow_dispatch']) {
    const result = invoke(name);
    assert.equal(result.status, 0, result.stderr);
    assert.equal(await readFile(outputs, 'utf8'), `source=${pinned}\nupload=true\n`);
    await rm(outputs);
  }
  await writeFile(marker, JSON.stringify([{ ref, object: { sha: 'bad-source' } }]));
  assert.match(invoke('schedule').stderr, /lowercase 40-hex string/);
  await rm(marker);
  await writeFile(join(root, 'artifacts.json'), '{"artifacts":[{"name":"generation-pin-7","expired":false}]}');
  const resume = invoke('schedule', '2');
  assert.equal(resume.status, 0, resume.stderr);
  assert.equal(await readFile(outputs, 'utf8'), `source=${pinned}\nupload=false\n`);
});

test('the report publisher pins the latest compatible compiler release and reuses its pin on retry', async t => {
  const { root, env } = await fixture(t);
  const first = 'a'.repeat(40);
  const latest = 'b'.repeat(40);
  const ref = 'refs/heads/lean-modules-published';
  const outputs = join(root, 'outputs');
  const json = (name, data) => writeFile(join(root, name), JSON.stringify(data));
  await writeFile(join(root, 'bin/gh'), `#!/bin/sh
set -eu
case "$*" in
  *actions/runs/*/artifacts*) cat artifacts.json ;;
  *git/matching-refs/heads/lean-modules-published) cat refs.json ;;
  *git/matching-refs/heads/lean-modules-published-report) cat report-refs.json ;;
  *branches/dev*) cat dev.json ;;
  *compare/${first}...${latest}*) echo '{"status":"ahead","merge_base_commit":{"sha":"${first}"}}' ;;
  *compare/${latest}...${first}*) cat retry-comparison.json ;;
  *git/matching-refs/tags/lean-modules-*) cat tag-refs.json ;;
  *releases/tags/lean-modules-*) cat release.json ;;
  *releases/assets/123) cat index.json ;;
  'run download '*) cp pinned-source pin/source ;;
  *) exit 2 ;;
esac
`, { mode: 0o755 });
  const command = fileURLToPath(new URL('pin-source.py', import.meta.url));
  const invoke = async (run = '7', attempt = '1', args = ['--published', 'compiler']) => {
    await rm(outputs, { force: true });
    return spawnSync('python3', ['-B', command, ...args], {
      cwd: root, encoding: 'utf8', env: { ...env, GITHUB_EVENT_NAME: 'workflow_run',
        GITHUB_RUN_ID: run, GITHUB_RUN_ATTEMPT: attempt, GITHUB_OUTPUT: outputs },
    });
  };
  const index = (source, fields) => ({
    source, version: 'lean-modules-' + source, schema: 'lean-module-shards-v1', ...fields,
  });
  const uploadIndex = async (source, fields) => {
    const version = 'lean-modules-' + source;
    const content = JSON.stringify(index(source, fields));
    await writeFile(join(root, 'index.json'), content);
    await json('release.json', {tag_name: version, draft: false, prerelease: false, assets: [{
      name: 'index.json', id: 123, size: Buffer.byteLength(content), state: 'uploaded',
      digest: 'sha256:' + createHash('sha256').update(content).digest('hex'),
    }]});
  };
  const publish = async source => {
    await json('refs.json', [{ ref, object: { sha: source } }]);
    await json('dev.json', { protected: true, commit: { sha: source } });
    await json('tag-refs.json', [{ref: 'refs/tags/lean-modules-' + source, object: {type: 'commit', sha: source}}]);
    await uploadIndex(source, {kind: 'compiler'});
  };
  await json('artifacts.json', { artifacts: [] });
  // GitHub's matching-refs endpoint can return only the sibling report marker.
  await json('refs.json', [{ ref: ref + '-report', object: { sha: first } }]);
  await json('tag-refs.json', []);
  let result = await invoke();
  assert.equal(result.status, 0, result.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=\nupload=false\n');

  await publish(first);
  await uploadIndex(first, {});
  result = await invoke();
  assert.equal(result.status, 0, result.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=\nupload=false\n');
  for (const [fields, error] of [
    [{ kind: 'report' }, /expected a compiler index/],
    [{ kind: 'compiler', schema: 'unexpected' }, /index differs from its source/],
    [{ kind: 'compiler', source: latest }, /index differs from its source/],
  ]) {
    await uploadIndex(first, fields);
    const invalid = await invoke();
    assert.notEqual(invalid.status, 0);
    assert.match(invalid.stderr, error);
    await assert.rejects(readFile(outputs), { code: 'ENOENT' });
  }
  await publish(first);
  result = await invoke();
  assert.equal(result.status, 0, result.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=' + first + '\nupload=true\n');
  const skipReport = ['--published', 'compiler', '--skip-published', 'report'];
  await json('report-refs.json', []);
  result = await invoke('7', '1', skipReport);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=' + first + '\nupload=true\n');
  await json('report-refs.json', [{ ref: ref + '-report', object: { sha: first } }]);
  result = await invoke('7', '1', skipReport);
  assert.equal(result.status, 0, result.stderr);
  assert.match(await readFile(outputs, 'utf8'), /^already_published=true$/m);
  await writeFile(join(root, 'pinned-source'), await readFile(join(root, 'pin/source')));
  await publish(latest);
  result = await invoke('8');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=' + latest + '\nupload=true\n');
  await json('artifacts.json', { artifacts: [{ name: 'generation-pin-7', expired: false }] });
  result = await invoke('8', '1', skipReport);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=' + latest + '\nupload=true\n');
  result = await invoke('8', '1', ['--skip-published', 'compiler']);
  assert.equal(result.status, 0, result.stderr);
  assert.match(await readFile(outputs, 'utf8'), /^already_published=true$/m);
  result = await invoke('7', '2');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(await readFile(outputs, 'utf8'), 'source=' + first + '\nupload=false\n');
  await json('report-refs.json', [{ ref: ref + '-report', object: { sha: latest } }]);
  await json('retry-comparison.json', { status: 'behind' });
  for (const args of [skipReport, ['--skip-published', 'compiler']]) {
    result = await invoke('7', '2', args);
    assert.equal(result.status, 0, result.stderr);
    assert.equal(await readFile(outputs, 'utf8'), 'source=' + first + '\nupload=false\nsuperseded=true\n');
    assert.equal((await readFile(join(root, 'pin/source'), 'utf8')).trim(), first);
  }
  await json('retry-comparison.json', { status: 'diverged' });
  result = await invoke('7', '2', skipReport);
  assert.notEqual(result.status, 0);
  assert.match(result.stderr, /incompatible histories/);
  await assert.rejects(readFile(outputs), { code: 'ENOENT' });
});

test('the truth reader copies only named report ZIPs from an inherited split Release', async t => {
  const root = await mkdtemp(join(tmpdir(), 'published reports '));
  t.after(() => rm(root, { recursive: true, force: true }));
  const source = 'b'.repeat(40);
  const compiler = 'lean-modules-' + source;
  const tag = compiler + '-report';
  const inherited = 'lean-modules-' + 'a'.repeat(40) + '-report-part-2';
  const asset = 'old-D5.Example.tar.gz-report';
  await mkdir(join(root, tag));
  await mkdir(join(root, inherited));
  const pack = spawnSync('python3', ['-c', `
import io, sys, tarfile, zipfile
report = io.BytesIO()
with zipfile.ZipFile(report, 'w') as z:
    z.writestr('report.json', '{}')
with tarfile.open(sys.argv[1], 'w:gz') as archive:
    for name, data in {
        'lean-inspector/modules/D5.Example.zip': report.getvalue(),
        'lean-inspector/modules/D5.Example.zip.hash': b'hash',
        'lean-inspector/modules/D5.Example.zip.trace': b'trace',
        'lean-inspector/modules/D5.Other.zip': b'outside shard membership',
        'lib/lean/D5/Example.olean': b'compiler output',
        '../outside.zip': b'traversal',
    }.items():
        member = tarfile.TarInfo(name)
        member.size = len(data)
        archive.addfile(member, io.BytesIO(data))
`, join(root, inherited, asset)], { encoding: 'utf8' });
  assert.equal(pack.status, 0, pack.stderr);
  const contents = await readFile(join(root, inherited, asset));
  await writeFile(join(root, tag, 'index.json'), JSON.stringify({
    schema: 'lean-module-shards-v1', mathlib: 'fixture', kind: 'report', compiler_version: compiler,
    source, version: tag,
    targets: { 'D5.Example': { key: digest, report_inputs: [], shard: 'split' } },
    shards: { split: { version: inherited, asset, key: asset, artifact_kind: 'report',
      members: ['D5.Example'], sha256: createHash('sha256').update(contents).digest('hex'), bytes: contents.length } },
  }));
  const reader = fileURLToPath(new URL('../../scripts/read-module-reports.py', import.meta.url));
  const destination = join(root, '.lake/build/lean-inspector/modules');
  const read = spawnSync('python3', ['-B', reader, pathToFileURL(root).href, tag, destination], { encoding: 'utf8' });
  assert.equal(read.status, 0, read.stderr);
  const verify = spawnSync('python3', ['-c', 'import sys, zipfile; print(zipfile.ZipFile(sys.argv[1]).read("report.json").decode())',
    join(destination, 'D5.Example.zip')], { encoding: 'utf8' });
  assert.equal(verify.status, 0, verify.stderr);
  assert.equal(verify.stdout.trim(), '{}');
  assert.deepEqual(await readdir(destination), ['D5.Example.zip']);
  assert.deepEqual((await readdir(root)).sort(), ['.lake', inherited, tag].sort());
});

test('the same readable module key retrieves either version and readers cannot publish', async t => {
  const { root, requests, env } = await fixture(t);
  const key = 'v4.35.0-D5.S0.tar.gz';
  const entry = (event, operation, hash, path) => spawnSync(process.execPath, [action, operation, key, hash, path], {
    cwd: root, encoding: 'utf8', env: { ...env, GITHUB_EVENT_NAME: event },
  });
  const versions = new Map();
  for (const body of ['first archive', 'updated archive']) {
    const hash = createHash('sha256').update(body).digest('hex');
    versions.set(hash, body);
    await writeFile(join(root, 'shard.tar.gz'), body);
    const saved = entry('workflow_dispatch', 'module-put', hash, 'shard.tar.gz');
    assert.equal(saved.status, 0, saved.stderr);
    const repeated = entry('workflow_dispatch', 'module-put', hash, 'shard.tar.gz');
    assert.equal(repeated.status, 0, repeated.stderr);
  }
  env.GITHUB_WORKFLOW_REF = 'owner/repo/.github/workflows/ci-current.yml@refs/heads/dev';
  for (const [hash, body] of versions) {
    const lookup = entry('pull_request', 'module-get', hash, 'restored');
    assert.equal(lookup.status, 0, lookup.stderr);
    assert.equal(await readFile(join(root, 'restored'), 'utf8'), body);
    assert.equal(entry('push', 'module-put', hash, 'restored').status, 1);
  }
  assert.equal(entry('push', 'module-get', '0'.repeat(64), 'restored').status, 4);
  assert.equal((await requests()).split('\n').filter(line => line.startsWith('put ')).length, 2);
  const [hash] = versions.keys();
  await writeFile(join(root, key + '.' + hash), 'damaged');
  assert.equal(entry('push', 'module-get', hash, 'restored').status, 5);
});

test('only fresh unbundled checkout plans register the source Inspector workspace', async t => {
  const { root, env, run } = await fixture(t);
  const profile = join(root, 'Meta/checkpoint-workspace');
  const manifest = join(root, 'bin/runtime-files.txt');
  const trace = join(root, 'plan-trace');
  await mkdir(profile, { recursive: true });
  await writeFile(join(profile, 'mise.toml'), '');
  await writeFile(manifest, 'tools/lean-inspector/A.lean\n');
  await writeFile(join(root, 'bin/mise'), `#!/usr/bin/env node
const assert = require('node:assert/strict');
const fs = require('node:fs');
const { join } = require('node:path');
const env = process.env;
const root = env.GITHUB_WORKSPACE;
const args = process.argv.slice(2);
const profile = join(root, 'Meta/checkpoint-workspace');
const runtime = 'trureturing-compiled-judge-runtime';
if (args.includes('trureturing-compiler-publication')) {
  console.log(join(root, 'bin/planner'));
  process.exit(0);
}
assert.equal(env.MISE_CEILING_PATHS, join(root, 'Meta'));
assert.equal(env.MISE_OVERRIDE_CONFIG_FILENAMES, 'mise.toml');
assert.equal(env.MISE_TRUSTED_CONFIG_PATHS, profile + ':' + join(root, '.config/mise/conf.d'));
assert.equal(env.TRURETURING_CACHE_RUNTIME_HOST, undefined);
if (args.includes('register-workspace')) {
  assert.deepEqual(args, ['-C', profile, 'exec', 'http:' + runtime, '--', runtime, '--host-root', root, 'register-workspace']);
  fs.appendFileSync('plan-trace', 'register ');
  if (env.FAIL_REGISTER) process.exit(1);
} else {
  assert.deepEqual(args, ['-q', '-C', profile, 'which', '--tool', 'http:' + runtime, runtime]);
  fs.appendFileSync('plan-trace', 'resolve ');
  console.log(join(root, 'bin', runtime));
}
`, { mode: 0o755 });
  await writeFile(join(root, 'bin/trureturing-compiled-judge-runtime'), '');
  await writeFile(join(root, 'bin/planner'), `#!/usr/bin/env node
const assert = require('node:assert/strict');
const fs = require('node:fs');
const env = process.env;
if (process.argv[2] === 'module-request') {
  console.log(JSON.stringify({ args: ['plan'], checkout: true }));
} else if (process.argv[2] === 'replay-compiler-plan') {
  if (!env.HIT) process.exit(3);
  console.log(JSON.stringify({ shards: {}, lanes: [] }));
} else {
  fs.appendFileSync('plan-trace', process.argv[2]);
  const legacy = fs.existsSync('Meta/tools-release.json');
  assert.equal(env.TRURETURING_CACHE_RUNTIME_HOST, legacy ? undefined : fs.realpathSync('.'));
  assert.equal(env.TRURETURING_CACHE_RUNTIME_PACKAGE, legacy ? undefined : fs.realpathSync('bin'));
  assert.equal(env.TRURETURING_CACHE_RUNTIME_FILES, legacy ? undefined : 'tools/lean-inspector/A.lean\\n');
}
`, { mode: 0o755 });
  for (const key of ['HOST', 'PACKAGE', 'FILES']) env['TRURETURING_CACHE_RUNTIME_' + key] = 'stale';
  env.INPUT_KIND = 'compiler';
  env.HIT = 'true';
  const hit = run('push', 'module-plan');
  assert.equal(hit.status, 0, hit.stderr);
  await assert.rejects(readFile(trace), { code: 'ENOENT' });
  delete env.HIT;
  for (const kind of ['compiler', 'report']) {
    env.INPUT_KIND = kind;
    env.LEAN_REPORT_PLAN_CHECKOUT = String(kind === 'report');
    const check = async (success, expected) => {
      await writeFile(trace, '');
      const result = run('push', 'module-plan');
      assert.equal(result.status === 0, success, result.stderr);
      assert.equal(await readFile(trace, 'utf8'), expected);
    };
    env.FAIL_REGISTER = 'true';
    await check(false, 'register ');
    delete env.FAIL_REGISTER;
    const command = 'plan-' + kind + '-checkout';
    await check(true, 'register resolve ' + command);
    const issuer = join(root, 'Meta/tools-release.json');
    await writeFile(issuer, '{}');
    await check(true, command);
    await rm(issuer);
    await symlink('missing', issuer);
    await check(false, '');
    await rm(issuer);
    await rm(manifest);
    await check(false, 'register resolve ');
    await writeFile(manifest, 'tools/lean-inspector/A.lean\n');
  }
});

test('the two protected publishers stage type-specific plans and reject retired workers', async t => {
  const { root, env, run } = await fixture(t);
  await mkdir(join(root, 'Meta'), { recursive: true });
  await writeFile(join(root, 'Meta/tools-release.json'), '{}');
  const dir = join(root, 'tools/scripts/worktree');
  await mkdir(dir, { recursive: true });
  await writeFile(join(dir, 'lean_module_cache.py'), `
import argparse, json, os
from pathlib import Path
parser = argparse.ArgumentParser()
parser.add_argument("command")
for option in ["kind", "capacity", "workers", "output", "version", "targets-file"]:
    parser.add_argument("--" + option)
parser.add_argument("--prepare-release", action="store_true")
parser.add_argument("--staged", action="store_true")
parser.add_argument("--legacy-checkpoints", action="store_true")
parser.add_argument("--compiler-dag", action="store_true")
args = parser.parse_args()
assert os.environ["LEAN_MODULE_ACTIONS_CACHE"] == "1"
kind = os.environ["INPUT_KIND"]
if args.command == "plan":
    assert args.kind == kind and args.prepare_release and int(args.capacity) == 32 * 1024**2
    assert args.compiler_dag == (kind == "compiler")
    assert args.workers == (os.environ.get("LEAN_COMPILER_WORKERS", "500") if kind == "compiler" else None)
    Path(args.output).write_text(kind)
elif args.command == "restore":
    assert args.staged == (os.environ.get("INPUT_STAGED") == "true")
    assert Path(args.targets_file).read_text() == "D5.A\\n"
    assert (args.kind or "") == kind
    if args.version is None or Path("missing-index").exists():
        raise SystemExit(3)
    assert args.version == "lean-modules-" + "b" * 40 + ("-report" if kind == "report" else "")
    print(json.dumps({"version": args.version, "status": os.getenv("PROMOTION_STATUS", "published")}))
    Path("pinned-restore").write_text(args.version)
else:
    raise AssertionError(args.command)
`);
  await writeFile(join(root, 'bin', 'mise'), `#!/usr/bin/env node
const assert = require('node:assert/strict');
const fs = require('node:fs');
const env = process.env;
const args = process.argv.slice(2);
if (args[3] === 'which' && env.INPUT_KIND === 'report') {
  assert.deepEqual(args, ['-q', '-C', require('node:path').join(env.GITHUB_WORKSPACE,
    'release-workflow/Meta/module-report-plan'), 'which', '--tool', 'http:trureturing-compiler-cache',
    'trureturing-compiler-publication']);
  if (env.REPORT_CASE === 'lookup-error') process.exit(3);
  console.log(require('node:path').join(env.GITHUB_WORKSPACE, 'bin',
    env.LEAN_REPORT_PLAN_CHECKOUT === 'true' ? 'report-plan-writer' : 'plan-reader'));
  process.exit(0);
}
if (args[3] === 'which') {
  assert.deepEqual(args, ['-q', '-C', require('node:path').join(env.GITHUB_WORKSPACE,
    'release-workflow/Meta/module-plan'), 'which', '--tool', 'http:trureturing-compiler-cache',
    'trureturing-compiler-publication']);
  if (env.REPLAY_CASE === 'lookup-error') process.exit(3);
  console.log(require('node:path').join(env.GITHUB_WORKSPACE, 'bin', 'plan-reader'));
  process.exit(0);
}
assert.deepEqual(args.slice(0, 10), ['-q', '-C', env.EXPECTED_PROFILE, 'exec', 'http:trureturing-compiler-cache',
  '--', '/usr/bin/env', '-C', env.GITHUB_WORKSPACE, 'trureturing-compiler-publication']);
if (args[10] === 'stage-module-index') {
  assert.deepEqual(args.slice(11), [require('node:path').join(env.RUNNER_TEMP, 'module-plan.json')]);
  assert.equal(env.LEAN_MODULE_ACTIONS_CACHE, '1');
  assert.equal(fs.readFileSync(args[11], 'utf8'), env.INPUT_KIND);
  assert.equal(fs.readFileSync('shard', 'utf8'), env.INPUT_KIND);
  process.stdout.write(env.INPUT_KIND);
  if (env.FAIL_TRANSFER) process.exit(1);
} else if (args[10] === 'promote-module-index') {
  assert.deepEqual(args.slice(11), [env.INPUT_KIND, env.INPUT_VERSION]);
  if (env.GITHUB_EVENT_NAME === 'pull_request' || env.FAIL_TRANSFER) process.exit(1);
  console.log(JSON.stringify({ version: env.INPUT_VERSION, status: env.PROMOTION_STATUS || 'published' }));
} else {
  assert.deepEqual(args.slice(10), ['module-result', 'module-promote', '0']);
  const output = fs.readFileSync(0, 'utf8');
  const result = JSON.parse(output);
  assert.equal(result.status, env.PROMOTION_STATUS || 'published');
  assert.equal(result.version, env.INPUT_VERSION);
  assert.equal(env.INPUT_KIND, 'compiler');
  fs.appendFileSync(env.GITHUB_STEP_SUMMARY, result.status === 'published' ? 'published and verified (100%)' : 'superseded');
  process.stdout.write(output);
}
`, { mode: 0o755 });
  env.EXPECTED_PROFILE = fileURLToPath(new URL('../../../Meta/module-promotion', import.meta.url));
  await writeFile(join(root, 'bin', 'plan-reader'), `#!/usr/bin/env node
const assert = require('node:assert/strict');
const env = process.env;
if (process.argv[2] === 'module-request') {
  assert.deepEqual(process.argv.slice(2), ['module-request', 'module-plan']);
  if (env.REPLAY_CASE === 'denied') process.exit(3);
  const compiler = env.INPUT_KIND === 'compiler';
  if (env.GITHUB_EVENT_NAME === 'pull_request' ||
      !env.GITHUB_WORKFLOW_REF.includes(compiler ? '/cache-release-' : '/report-release-')) process.exit(2);
  const args = ['plan', '--kind', env.INPUT_KIND, '--capacity', '33554432', '--output',
    require('node:path').join(env.RUNNER_TEMP, 'module-plan.json'), '--prepare-release'];
  if (compiler) {
    const workers = Number(env.LEAN_COMPILER_WORKERS || 500);
    if (!Number.isSafeInteger(workers) || workers < 1) {
      console.error('LEAN_COMPILER_WORKERS must be a positive safe integer');
      process.exit(2);
    }
    args.push('--compiler-dag', '--legacy-checkpoints', '--workers', String(workers));
  }
  const checkout = compiler && env.NATIVE_CHECKOUT === 'true' ? true : undefined;
  console.log(JSON.stringify({ args, checkout }));
  process.exit(0);
}
if (process.argv[2] === 'plan-compiler-checkout') {
  assert.deepEqual(process.argv.slice(2), ['plan-compiler-checkout']);
  assert.equal(env.INPUT_KIND, 'compiler');
  assert.equal(env.LEAN_MODULE_ACTIONS_CACHE, '1');
  if (env.FAIL_CHECKOUT) process.exit(3);
  require('node:fs').writeFileSync(require('node:path').join(env.RUNNER_TEMP, 'module-plan.json'), 'native-compiler');
  process.exit(0);
}
assert.deepEqual(process.argv.slice(2), ['replay-compiler-plan']);
assert.equal(process.env.INPUT_KIND, 'compiler');
if (process.env.REPLAY_CASE === 'missing') process.exit(3);
if (process.env.REPLAY_CASE === 'broken') process.exit(2);
process.stdout.write('{"shards":{},"lanes":[]}\\n');
`, { mode: 0o755 });
  await writeFile(join(root, 'bin', 'report-plan-writer'), `#!/usr/bin/env node
const assert = require('node:assert/strict');
assert.deepEqual(process.argv.slice(2), ['plan-report-checkout']);
assert.equal(process.env.INPUT_KIND, 'report');
assert.equal(process.env.LEAN_MODULE_ACTIONS_CACHE, '1');
if (process.env.REPORT_CASE === 'rejected') process.exit(3);
require('node:fs').writeFileSync(require('node:path').join(process.env.RUNNER_TEMP,'module-plan.json'), 'native-report');
`, { mode: 0o755 });
  env.SHARD_MIB = '32';
  const source = 'b'.repeat(40);
  await writeFile(join(root, 'target-list'), 'D5.A\n');
  env['INPUT_TARGETS-FILE'] = join(root, 'target-list');
  for (const [kind, workflow, event] of [
    ['compiler', 'cache-release-publish.yml', 'push'],
    ['report', 'report-release-publish.yml', 'workflow_run'],
  ]) {
    env.INPUT_KIND = kind;
    env.GITHUB_WORKFLOW_REF = 'owner/repo/.github/workflows/' + workflow + '@refs/heads/dev';
    if (kind === 'compiler') {
      delete env.LEAN_COMPILER_WORKERS;
      const planFile = join(root, 'module-plan.json');
      env.REPLAY_CASE = 'hit';
      env.NATIVE_CHECKOUT = 'true';
      const hit = run(event, 'module-plan');
      assert.equal(hit.status, 0, hit.stderr);
      assert.equal(await readFile(planFile, 'utf8'), '{"shards":{},"lanes":[]}\n');
      await rm(planFile);
      for (const failure of ['broken', 'lookup-error', 'denied']) {
        env.REPLAY_CASE = failure;
        assert.notEqual(run(event, 'module-plan').status, 0);
        await assert.rejects(readFile(planFile), { code: 'ENOENT' });
      }
      env.REPLAY_CASE = 'missing';
      env.FAIL_CHECKOUT = 'true';
      assert.notEqual(run(event, 'module-plan').status, 0);
      await assert.rejects(readFile(planFile), { code: 'ENOENT' });
      delete env.FAIL_CHECKOUT;
      const cold = run(event, 'module-plan');
      assert.equal(cold.status, 0, cold.stderr);
      assert.equal(await readFile(planFile, 'utf8'), 'native-compiler');
      await rm(planFile);
      delete env.NATIVE_CHECKOUT;
      const miss = run(event, 'module-plan');
      assert.equal(miss.status, 0, miss.stderr);
      assert.equal(await readFile(planFile, 'utf8'), 'compiler');
      const defaultPlan = run(event, 'module-plan');
      assert.equal(defaultPlan.status, 0, defaultPlan.stderr);
      for (const invalid of ['0', '-3', '8.5', '9007199254740992', 'unlimited']) {
        env.LEAN_COMPILER_WORKERS = invalid;
        assert.match(run(event, 'module-plan').stderr, /positive safe integer/);
      }
      for (const width of ['4', '501']) {
        env.LEAN_COMPILER_WORKERS = width;
        const planned = run(event, 'module-plan');
        assert.equal(planned.status, 0, planned.stderr);
      }
    }
    if (kind === 'report') {
      env.REPLAY_CASE = 'denied';
      assert.notEqual(run(event, 'module-plan').status, 0);
      delete env.REPLAY_CASE;
    }
    env.EXPECTED_PROFILE = fileURLToPath(new URL('../../../Meta/module-stage', import.meta.url));
    if (kind === 'report') {
      const planFile = join(root, 'module-plan.json');
      env.LEAN_REPORT_PLAN_CHECKOUT = 'true';
      const planned = run(event, 'module-plan');
      assert.equal(planned.status, 0, planned.stderr);
      assert.equal(await readFile(planFile, 'utf8'), 'native-report');
      await rm(planFile);
      for (const failure of ['lookup-error', 'rejected']) {
        env.REPORT_CASE = failure;
        assert.notEqual(run(event, 'module-plan').status, 0);
        await assert.rejects(readFile(planFile), { code: 'ENOENT' });
      }
      delete env.REPORT_CASE;
      delete env.LEAN_REPORT_PLAN_CHECKOUT;
    }
    const planned = run(event, 'module-plan');
    assert.equal(planned.status, 0, planned.stderr);
    delete env['INPUT_TARGETS-FILE'];
    env.MODULE_LANE = '2';
    const retired = run(event, 'module-worker');
    assert.equal(retired.status, 1);
    assert.match(retired.stderr, /invalid Actions shard operation/);
    delete env.MODULE_LANE;
    env['INPUT_TARGETS-FILE'] = join(root, 'target-list');
    await writeFile(join(root, 'shard'), kind);
    const stage = run(event, 'module-stage');
    assert.equal(stage.status, 0, stage.stderr);
    const output = join(root, 'module-index.json');
    assert.equal(await readFile(output, 'utf8'), kind);
    await rm(output);
    env.FAIL_TRANSFER = '1';
    assert.notEqual(run(event, 'module-stage').status, 0);
    delete env.FAIL_TRANSFER;
    await assert.rejects(readFile(output), { code: 'ENOENT' });
    assert.notEqual(run('pull_request', 'module-stage').status, 0);
    env.EXPECTED_PROFILE = fileURLToPath(new URL('../../../Meta/module-promotion', import.meta.url));
    assert.equal(run('pull_request', 'module-plan').status, 1);
    env.INPUT_KIND = kind === 'compiler' ? 'report' : 'compiler';
    assert.equal(run('schedule', 'module-plan').status, 1);
    env.INPUT_KIND = kind;
    env.INPUT_VERSION = 'lean-modules-' + source + (kind === 'report' ? '-report' : '');
    env.INPUT_STAGED = 'true';
    const staged = run('workflow_run', 'restore-published');
    assert.equal(staged.status, 0, staged.stderr);
    delete env.INPUT_STAGED;
    env.GITHUB_STEP_SUMMARY = join(root, 'promotion-summary');
    const oldTool = join(dir, 'lean_module_cache.py');
    const original = await readFile(oldTool);
    await rm(oldTool);
    const promoted = run(event, 'module-promote');
    assert.equal(promoted.status, 0, promoted.stderr);
    assert.deepEqual(JSON.parse(promoted.stdout), { version: env.INPUT_VERSION, status: 'published' });
    env.FAIL_TRANSFER = '1';
    assert.notEqual(run(event, 'module-promote').status, 0);
    delete env.FAIL_TRANSFER;
    if (kind === 'compiler') {
      assert.match(await readFile(env.GITHUB_STEP_SUMMARY, 'utf8'), /published and verified \(100%\)/);
      await writeFile(env.GITHUB_STEP_SUMMARY, '');
      env.PROMOTION_STATUS = 'superseded';
      const superseded = run(event, 'module-promote');
      assert.equal(superseded.status, 0, superseded.stderr);
      const summary = await readFile(env.GITHUB_STEP_SUMMARY, 'utf8');
      assert.match(summary, /superseded/);
      assert.doesNotMatch(summary, /100%/);
      delete env.PROMOTION_STATUS;
    }
    assert.notEqual(run('pull_request', 'module-promote').status, 0);
    await writeFile(oldTool, original);
    const pinned = run('pull_request', 'restore-published');
    assert.equal(pinned.status, 0, pinned.stderr);
    assert.equal(await readFile(join(root, 'pinned-restore'), 'utf8'), env.INPUT_VERSION);
    await writeFile(join(root, 'missing-index'), '');
    assert.notEqual(run('pull_request', 'restore-published').status, 0);
    await rm(join(root, 'missing-index'));
  }
  env.INPUT_KIND = '';
  delete env.INPUT_VERSION;
  const empty = run('push', 'restore-published');
  assert.equal(empty.status, 0, empty.stderr);
  assert.match(empty.stdout, /No published module cache yet/);
});

test('Omega restores a nonempty fixed assignment through the scoped publication profile', async t => {
  const { root, env, run } = await fixture(t);
  const file = join(root, 'batch targets.txt');
  const version = 'lean-modules-' + 'b'.repeat(40);
  const profile = join(root, 'Meta/omega-published-restore');
  const checkpoint = join(root, 'Meta/checkpoint-workspace');
  const issuer = join(root, 'Meta/tools-release.json');
  const calls = join(root, 'invocation');
  Object.assign(env, { GITHUB_JOB: 'omega-batch', INPUT_VERSION: version, 'INPUT_TARGETS-FILE': file });
  await writeFile(join(root, 'bin', 'mise'), `#!/usr/bin/env node
const fs = require('node:fs');
fs.appendFileSync('invocation', JSON.stringify([process.argv.slice(2), process.env.MISE_OVERRIDE_CONFIG_FILENAMES,
  process.env.MISE_CEILING_PATHS, process.env.MISE_TRUSTED_CONFIG_PATHS]) + '\\n');
if (process.argv.at(-1) === 'register-workspace') {
  if (process.env.FAIL_REGISTER || process.env.MISE_ACTIVATE_AGGRESSIVE !== '1') process.exit(8);
} else if (process.env.FAIL_RESTORE) process.exit(9);
`, { mode: 0o755 });
  await writeFile(file, '  \n');
  assert.equal(run('pull_request', 'restore-published').status, 0);
  await assert.rejects(readFile(join(root, 'invocation')), { code: 'ENOENT' });
  await writeFile(file, 'D5.S0.Foo.Root\n');
  assert.notEqual(run('pull_request', 'restore-published').status, 0);
  await assert.rejects(readFile(calls), { code: 'ENOENT' });
  await mkdir(checkpoint, { recursive: true });
  for (const pin of [issuer, join(checkpoint, 'mise.toml')]) {
    await symlink('absent-profile', pin);
    assert.notEqual(run('pull_request', 'restore-published').status, 0);
    await assert.rejects(readFile(calls), { code: 'ENOENT' });
    await rm(pin);
  }
  await writeFile(join(checkpoint, 'mise.toml'), '');
  const registration = [['-C', checkpoint, 'exec', 'http:trureturing-compiled-judge-runtime', '--',
    'trureturing-compiled-judge-runtime', '--host-root', root, 'register-workspace'],
    'mise.toml', join(root, 'Meta'), checkpoint + ':' + join(root, '.config/mise/conf.d')];
  const invocations = async () => (await readFile(calls, 'utf8')).trim().split('\n').map(line => JSON.parse(line));
  env.FAIL_REGISTER = '1';
  assert.notEqual(run('pull_request', 'restore-published').status, 0);
  assert.deepEqual(await invocations(), [registration]);
  delete env.FAIL_REGISTER;
  for (const [event, flag, seeded] of [['pull_request', 'true', true], ['push', 'true', false],
    ['pull_request', 'false', false]]) {
    await rm(calls);
    env['INPUT_LAKE-SEED'] = flag;
    const result = run(event, 'restore-published');
    assert.equal(result.status, 0, result.stderr);
    const args = ['-C', profile, 'exec', 'http:trureturing-compiler-cache', 'http:trureturing-compiled-judge-runtime',
      '--', '/usr/bin/env', '-C', root, 'trureturing-compiler-publication', 'restore-published-compiler', version, file];
    if (seeded) args.push('--lake-seed');
    args.push('--reports', 'trureturing-compiled-judge-runtime');
    const restore = [args, 'mise.toml', join(root, 'Meta'), join(profile, 'mise.toml')];
    assert.deepEqual(await invocations(), [registration, restore]);
    await rm(calls);
    await writeFile(issuer, '{}');
    assert.equal(run(event, 'restore-published').status, 0);
    assert.deepEqual(await invocations(), [restore]);
    await rm(issuer);
  }
  env.FAIL_RESTORE = '1';
  assert.notEqual(run('push', 'restore-published').status, 0);
});

test('Lake seeds require PR opt-in and admit the Omega plan’s pinned compiler version', async t => {
  const { root, env, run } = await fixture(t);
  const directory = join(root, 'tools/scripts/worktree');
  await mkdir(directory, { recursive: true });
  await writeFile(join(directory, 'lean_module_cache.py'), `
import json, sys
from pathlib import Path
Path("arguments").write_text(json.dumps(sys.argv[1:]))
`);
  env.GITHUB_WORKFLOW_REF = 'owner/repo/.github/workflows/ci-current.yml@refs/heads/dev';
  env.GITHUB_JOB = 'current';
  for (const [event, job, optIn, kind, version, staged, forwards] of [
    ['pull_request', 'current', '', '', '', 'false', false],
    ['pull_request', 'current', 'false', '', '', 'false', false],
    ['pull_request', 'current', 'true', '', '', 'false', true],
    ['pull_request', 'current', 'true', 'compiler', '', 'false', true],
    ['pull_request', 'current', 'true', 'report', '', 'false', false],
    ['pull_request', 'current', 'true', '', 'lean-modules-' + 'b'.repeat(40), 'false', false],
    ['pull_request', 'current', 'true', 'compiler', 'lean-modules-' + 'b'.repeat(40), 'false', false],
    ['pull_request', 'current', 'true', 'compiler', 'lean-modules-' + 'b'.repeat(40), 'true', false],
    ['pull_request', 'current', 'true', 'compiler', '', 'true', false],
    ['pull_request', 'omega-batch', 'true', '', '', 'false', true],
    ['pull_request', 'omega-batch', 'true', '', 'lean-modules-' + 'b'.repeat(40), 'false', true],
    ['pull_request', 'omega-batch', 'true', '', 'lean-modules-' + 'b'.repeat(40), 'true', false],
    ['pull_request', 'omega-batch', 'false', '', 'lean-modules-' + 'b'.repeat(40), 'false', false],
    ['pull_request', 'omega-batch', 'true', 'report', 'lean-modules-' + 'b'.repeat(40) + '-report', 'false', false],
    ['pull_request', 'omega-batch', 'false', '', '', 'false', false],
    ['pull_request', 'omega-batch', 'true', 'report', '', 'false', false],
    ['pull_request', 'omega-worker', 'true', '', '', 'false', false],
    ['pull_request', 'omega-deferred-worker', 'true', '', '', 'false', false],
    ['pull_request', 'omega-consumer', 'true', '', '', 'false', false],
    ['push', 'omega-batch', 'true', '', '', 'false', false],
    ['push', 'current', 'true', '', '', 'false', false],
    ['workflow_run', 'current', 'true', '', '', 'false', false],
  ]) {
    Object.assign(env, { GITHUB_JOB: job, 'INPUT_LAKE-SEED': optIn, INPUT_KIND: kind,
      INPUT_VERSION: version, INPUT_STAGED: staged });
    const result = run(event, 'restore-published');
    assert.equal(result.status, 0, result.stderr);
    const args = ['restore'];
    if (kind) args.push('--kind', kind);
    if (staged === 'true') args.push('--staged');
    if (version) args.push('--version', version);
    if (forwards) args.push('--lake-seed');
    assert.deepEqual(JSON.parse(await readFile(join(root, 'arguments'), 'utf8')), args);
  }
});

test('the compiler preparation binds its reader and negotiates dispatch with the protected parent', async t => {
  const { root, env, run } = await fixture(t);
  const scripts = join(root, '.github/scripts');
  const resume = join(root, 'compiler-resume');
  await mkdir(scripts, { recursive: true });
  await mkdir(resume);
  await mkdir(join(root, 'compiler-producer'));
  await writeFile(join(scripts, 'compiler-release-coordinator.py'), `
from pathlib import Path
import json, sys
Path("compiler-arguments.json").write_text(json.dumps(sys.argv[1:]))
`);
  env.INPUT_KIND = 'compiler';
  env.GITHUB_RUN_ATTEMPT = '2';
  const prepare = run('workflow_dispatch', 'compiler-coordinate-prepare');
  assert.equal(prepare.status, 0, prepare.stderr);
  assert.equal(await readFile(join(resume, 'compiler-producer/parent-attempt'), 'utf8'), '2\n');
  for (const supported of [false, true]) {
    if (supported) env.COMPILER_DISPATCH_MATRICES = 'true';
    const coordinate = run('workflow_dispatch', 'compiler-coordinate');
    assert.equal(coordinate.status, 0, coordinate.stderr);
    const args = JSON.parse(await readFile(join(root, 'compiler-arguments.json')));
    assert.equal(args.includes('--matrix'), supported);
  }
});

test('matrix runners build only the pinned batch and its scoped receipts', async t => {
  const {root, env, run} = await compilerUnitFixture(t);
  const directory = join(root, 'tools/scripts/worktree');
  await mkdir(directory, { recursive: true });
  await writeFile(join(directory, 'lean_module_cache.py'), `
import json, sys
from pathlib import Path
op, *args = sys.argv[1:]
arg = lambda name: Path(args[args.index(name) + 1])
assert op in ("worker", "compiler-units")
if op == "compiler-units":
    assert json.loads(arg("--receipts").read_bytes()) == {"a" * 64: {"version":"verified"}}
    arg("--output").write_text(arg("--assignment").read_text())
else:
    assert json.loads(arg("--receipts").read_bytes()) == {} and str(arg("--lane")) == "0"
`);
  env.GITHUB_WORKFLOW_REF = 'owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev';
  const source = 'b'.repeat(40);
  env.COMPILER_SOURCE = source;
  env.COMPILER_PHASE = 'matrix';
  env.COMPILER_ASSIGNMENT = JSON.stringify([{ batch: 10, phase: 'units' }, { batch: 11, phase: 'shards' }]);
  const key = 'a'.repeat(64);
  const plan = {source, kind: 'compiler', compiler_dag: {units: {[digest]: {}}}, lanes: [[]]};
  await writeFile(join(root, 'module-plan.json'), JSON.stringify(plan));
  const bundle = {receipts: {[key]: {version: 'verified'}}, batches: {
    10: {phase: 'units', assignment: [digest], receipts: [key]},
    11: {phase: 'shards', assignment: [0], receipts: []},
  }};
  const encode = value => gzipSync(JSON.stringify(value)).toString('base64');
  const result = join(root, 'compiler-result/result.json');
  env.COMPILER_BATCH = '10';
  env.COMPILER_BATCH_PHASE = 'units';
  env.COMPILER_BUNDLE = encode(bundle);
  const execute = () => run('workflow_dispatch', 'compiler-assigned');
  const unit = execute();
  assert.equal(unit.status, 0, unit.stderr);
  assert.deepEqual(JSON.parse(await readFile(result)), [digest]);
  env.COMPILER_BATCH = '11';
  env.COMPILER_BATCH_PHASE = 'shards';
  const bytes = JSON.stringify(bundle);
  const address = createHash('sha256').update(bytes).digest('hex');
  await writeFile(join(root, 'lean-generation-v1-' + address), bytes);
  env.COMPILER_BUNDLE = 'sha256:' + address;
  const shard = execute();
  assert.equal(shard.status, 0, shard.stderr);
  assert.deepEqual(JSON.parse(await readFile(result)), {lanes: [0]});
  plan.compiler_dag.coherent = true;
  await writeFile(join(root, 'module-plan.json'), JSON.stringify(plan));
  const native = execute();
  assert.equal(native.status, 0, native.stderr);
  assert.equal(await readFile(join(root, 'native-batches'), 'utf8'), '[0]\n[0]\n');
  await writeFile(join(root, 'lean-generation-v1-' + address), 'tampered');
  assert.match(execute().stderr, /corrupt Actions generation index/);
  env.COMPILER_BUNDLE = encode(bundle);
  assert.equal(await readFile(join(root, 'selector'), 'utf8'), '10\n11\n11\n');
  env.REJECT_MATRIX = '1';
  const rejected = execute();
  assert.notEqual(rejected.status, 0);
  assert.equal(await readFile(join(root, 'selector'), 'utf8'), '10\n11\n11\n11\n');
  assert.equal(await readFile(join(root, 'native-batches'), 'utf8'), '[0]\n[0]\n');
});


test('a dispatched compiler child builds only its units or final shard lanes', async t => {
  const { root, env, run } = await compilerUnitFixture(t);
  await writeFile(join(root, 'module-plan.json'), JSON.stringify({kind: 'compiler'}));
  const directory = join(root, 'tools/scripts/worktree');
  await mkdir(directory, { recursive: true });
  await writeFile(join(directory, 'lean_module_cache.py'), `
import json, os, sys
from pathlib import Path
op, *args = sys.argv[1:]
assert os.environ["LEAN_MODULE_ACTIONS_CACHE"] == "1"
assert Path(args[args.index("--plan")+1]).name == "module-plan.json"
dest = Path(args[args.index("--output")+1])
with open("commands", "a") as out:
    print(op, file=out)
if op == "compiler-units":
    assert json.loads(Path(args[args.index("--receipts")+1]).read_text()) == {}
    keys = json.loads(Path(args[args.index("--assignment")+1]).read_text())
    dest.write_text(json.dumps(dict.fromkeys(keys, "receipt")))
elif op == "worker":
    assert "--receipts" in args and args[args.index("--lane")+1] in ["0", "3"]
else:
    raise ValueError(op)
`);
  env.GITHUB_WORKFLOW_REF = 'owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev';
  env.COMPILER_PHASE = 'units';
  env.COMPILER_ASSIGNMENT = JSON.stringify([digest]);
  const result = join(root, 'compiler-result/result.json');
  assert.equal(run('push', 'compiler-assigned').status, 1);
  const unit = run('workflow_dispatch', 'compiler-assigned');
  assert.equal(unit.status, 0, unit.stderr);
  assert.deepEqual(JSON.parse(await readFile(result)), { [digest]: 'receipt' });
  env.COMPILER_PHASE = 'shards';
  env.COMPILER_ASSIGNMENT = '[0,3]';
  const shard = run('workflow_dispatch', 'compiler-assigned');
  assert.equal(shard.status, 0, shard.stderr);
  assert.deepEqual(JSON.parse(await readFile(result)), { lanes: [0, 3] });
  env.COMPILER_RECEIPTS = gzipSync('{}').toString('base64');
  env.COMPILER_PHASE = 'units';
  env.COMPILER_ASSIGNMENT = JSON.stringify([digest]);
  assert.equal(run('workflow_dispatch', 'compiler-assigned').status, 0);
  const metadata = '{}';
  const receiptDigest = createHash('sha256').update(metadata).digest('hex');
  const published = join(root, 'lean-generation-v1-' + receiptDigest);
  await writeFile(published, metadata);
  env.COMPILER_RECEIPT_DIGEST = receiptDigest;
  assert.match(run('workflow_dispatch', 'compiler-assigned').stderr, /multiple compiler receipt inputs/);
  delete env.COMPILER_RECEIPTS;
  env.COMPILER_PHASE = 'shards';
  env.COMPILER_ASSIGNMENT = '[0]';
  assert.equal(run('workflow_dispatch', 'compiler-assigned').status, 0);
  await writeFile(published, 'corrupt');
  const corrupt = run('workflow_dispatch', 'compiler-assigned');
  assert.equal(corrupt.status, 5);
  assert.match(corrupt.stderr, /corrupt Actions generation index/);
  await rm(published);
  const missing = run('workflow_dispatch', 'compiler-assigned');
  assert.equal(missing.status, 4);
  assert.match(missing.stderr, /missing Actions generation index/);
  env.COMPILER_ASSIGNMENT = '[3,3]';
  assert.match(run('workflow_dispatch', 'compiler-assigned').stderr, /invalid compiler assignment/);
  assert.equal(run('workflow_dispatch', 'module-promote').status, 1);
  assert.equal(await readFile(join(root, 'commands'), 'utf8'), 'compiler-units\ncompiler-units\n');
  assert.equal(await readFile(join(root, 'native-batches'), 'utf8'), '[0,3]\n[0]\n');
  assert.equal(await readFile(join(root, 'receipt-reader'), 'utf8'), 'read\nread\n');
});

test('a failed native compiler batch leaves no success receipt', async t => {
  const { root, env, run } = await compilerUnitFixture(t);
  await writeFile(join(root, 'module-plan.json'), JSON.stringify({kind: 'compiler', compiler_dag: {coherent: true}}));
  env.GITHUB_WORKFLOW_REF = 'owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev';
  env.COMPILER_PHASE = 'shards';
  env.COMPILER_ASSIGNMENT = '[0,3,5]';
  env.COMPILER_RECEIPTS = gzipSync('{}').toString('base64');
  env.FAIL_BATCH = '1';
  const child = run('workflow_dispatch', 'compiler-assigned');
  assert.notEqual(child.status, 0);
  assert.equal(await readFile(join(root, 'native-batches'), 'utf8'), '[0,3,5]\n');
  await assert.rejects(readFile(join(root, 'compiler-result/result.json')), {code: 'ENOENT'});
  delete env.FAIL_BATCH;
  const retried = run('workflow_dispatch', 'compiler-assigned');
  assert.equal(retried.status, 0, retried.stderr);
  assert.deepEqual(JSON.parse(await readFile(join(root, 'compiler-result/result.json'))), {lanes: [0,3,5]});
});

test('release deployments follow the pinned source through cancellation, retry and completion', async t => {
  const { default: track } = await import('../../scripts/release-deployment.cjs');
  const owner = 'the-omega-institute', repo = 'trureturing', fullName = owner + '/' + repo;
  const workflows = [
    ['Cache Release Publish', 'cache-release-publish', 'cache-release', 'push'],
    ['DAG and truth release', 'truth-release-publish', 'truth-release', 'workflow_run'],
  ];
  const envKeys = ['GITHUB_RUN_ATTEMPT', 'GITHUB_REF_PROTECTED', 'GITHUB_WORKFLOW_REF'];
  const saved = Object.fromEntries(envKeys.map(k => [k, process.env[k]]));
  t.after(() => { for (const [k, v] of Object.entries(saved)) {
    if (v === undefined) delete process.env[k]; else process.env[k] = v;
  } });
  // Report Release has its own observer for activation, live progress and completion.
  await track({}, { repo: { owner, repo }, payload: { workflow_run: { name: 'Report Release Publish' } } });
  for (const [name, file, environment, event] of workflows) {
    const source = 'a'.repeat(40), id = 42, created_at = '2026-01-01T00:00:00Z';
    const path = '.github/workflows/' + file + '.yml';
    const context = { repo: { owner, repo }, ref: 'refs/heads/dev', workflow: name, eventName: event, runId: id };
    const run = { id, run_attempt: 1, name, path, event, head_branch: 'dev',
      head_repository: { full_name: fullName }, created_at };
    const rows = [], statuses = [];
    const attempts = new Map();
    let recoveryJob = environment === 'cache-release' ? 'publish / coordinate' : 'publish';
    const writerDescription = environment === 'cache-release' ? name + ' (writer v2)' : name;
    let loseResponse = environment === 'cache-release';
    const api = {
      listJobsForWorkflowRunAttempt() {},
      listDeployments() {},
      async getWorkflowRunAttempt({ run_id, attempt_number }) { return { data: attempts.get(run_id + '/' + attempt_number) }; },
      async createDeployment(input) {
        assert.equal(input.environment, environment);
        assert.equal(input.ref, source);
        assert.equal(input.task ?? 'deploy', 'deploy');
        assert.equal(input.auto_merge, false);
        assert.deepEqual(input.required_contexts, []);
        const row = { ...input, id: rows.length + 1, node_id: 'D' + (rows.length + 1), creator: { login: 'github-actions[bot]' }, sha: input.ref, created_at };
        rows.unshift(row);
        if (loseResponse) {
          loseResponse = false;
          throw Object.assign(new Error('connection lost after create'), { status: 502 });
        }
        return { data: row };
      },
      async listDeploymentStatuses({ deployment_id }) {
        return { data: statuses.filter(s => s.deployment_id === deployment_id).reverse() };
      },
      async createDeploymentStatus(input) {
        assert.equal(input.auto_inactive, false);
        assert.match(input.log_url, /the-omega-institute\/trureturing\/actions\/runs\/\d+\/attempts\/\d+$/);
        assert.ok(input.description.startsWith(name + ' '));
        statuses.push(input);
      },
    };
    const github = {
      rest: { repos: api, actions: api },
      async graphql(query) {
        const snapshot = {};
        for (const row of rows) {
          const ownerId = row.payload.workflow_run_id;
          const versions = [...attempts.values()].filter(r => r.id === ownerId).map(r => r.run_attempt);
          if (query.includes('r' + ownerId + ':resource')) {
            snapshot['r' + ownerId] = { databaseId: ownerId, runAttempt: Math.max(row.payload.run_attempt, ...versions) };
          }
          if (query.includes('d' + row.id + ':node')) {
            const state = statuses.findLast(s => s.deployment_id === row.id)?.state;
            snapshot['d' + row.id] = { latestStatus: state && { state: state.toUpperCase() } };
          }
        }
        return snapshot;
      },
      paginate: { async *iterator(method, args) {
        if (method === api.listJobsForWorkflowRunAttempt) {
          yield { data: [{ name: recoveryJob, run_attempt: args.attempt_number, runner_id: 1 }] };
        } else {
          assert.equal(method, api.listDeployments);
          assert.deepEqual(args, { owner, repo, environment, task: 'deploy', per_page: 100 });
          yield { data: [...rows] };
        }
      } },
    };
    Object.assign(process.env, { GITHUB_RUN_ATTEMPT: '1', GITHUB_REF_PROTECTED: 'true',
      GITHUB_WORKFLOW_REF: fullName + '/' + path + '@refs/heads/dev' });
    const write = (result, sha = source) => track(github, context, sha, result && {
      pin: { result: 'success' }, publish: { result },
      ...(environment === 'truth-release' && { build: { result: 'success' } }),
    });
    await write();
    await write();
    assert.deepEqual(rows[0].payload, { workflow_run_id: id, run_attempt: 1 });
    assert.equal(rows[0].description, writerDescription);
    assert.deepEqual(statuses.map(s => s.state), ['in_progress']);
    // Force cancellation can prevent the owning run from executing its last job.
    attempts.set(id + '/1', { ...run, status: 'completed', conclusion: 'cancelled' });
    process.env.GITHUB_RUN_ATTEMPT = '2';
    await write();
    assert.deepEqual(statuses.map(s => s.state), ['in_progress', 'in_progress', 'error']);
    assert.match(statuses[2].description, /cancelled/);
    assert.match(statuses[2].log_url, /runs\/42\/attempts\/1$/);
    await write('success');
    await write('success');
    await write();
    assert.deepEqual(statuses.map(s => s.state), ['in_progress', 'in_progress', 'error', 'success']);
    await assert.rejects(write('success', 'b'.repeat(40)), /inconsistent/);
    // A failed-jobs-only rerun can reuse a successful pin from the prior attempt.
    process.env.GITHUB_RUN_ATTEMPT = '3';
    await write('failure');
    assert.equal(statuses.at(-1).state, 'failure');
    assert.deepEqual(rows[0].payload, { workflow_run_id: id, run_attempt: 3 });
    process.env.GITHUB_RUN_ATTEMPT = '4';
    await write('cancelled');
    assert.match(statuses.at(-1).description, /cancelled/);
    // An older run's failed-jobs-only retry can end before its finalizer gets a runner.
    attempts.set(id + '/5', { ...run, run_attempt: 5, status: 'completed', conclusion: 'cancelled' });
    context.runId++;
    process.env.GITHUB_RUN_ATTEMPT = '1';
    await write();
    const missed = rows.find(row => row.payload.workflow_run_id === id && row.payload.run_attempt === 5);
    assert.equal(statuses.findLast(s => s.deployment_id === missed.id).state, 'error');
    assert.equal(missed.description, writerDescription);
    await write();
    assert.equal(rows.length, 6);
    if (environment === 'truth-release') {
      const jobs = { pin: { result: 'success' }, build: { result: 'success', outputs: { existing: 'release' } },
        publish: { result: 'skipped' } };
      await track(github, context, source, jobs);
      assert.equal(statuses.at(-1).state, 'success');
    }
    if (environment === 'cache-release') {
      attempts.set(id + '/6', { ...run, run_attempt: 6, status: 'completed', conclusion: 'failure' });
      for (const name of ['publish / pin', 'publish / deployment / status']) {
        recoveryJob = name;
        await write();
        assert.equal(rows.some(row => row.payload.workflow_run_id === id && row.payload.run_attempt === 6), false);
      }
      // The first deployment fixes the observer generation for every attempt of that run.
      for (const [oldId, creator, description] of [[80, 'github-actions[bot]', name], [90, 'loning', 'Lean 编译缓存发布']]) {
        const old = { ...rows[0], id: oldId, node_id: 'D' + oldId, creator: { login: creator }, description,
          payload: { workflow_run_id: oldId, run_attempt: 1 } };
        rows.push(old);
        statuses.push({ deployment_id: old.id, state: 'success' });
        attempts.set(oldId + '/2', { ...run, id: oldId, run_attempt: 2, status: 'completed', conclusion: 'success' });
      }
      // These are valid strings on their own, but not a supported creator/description pair.
      rows.push({ ...rows[0], id: 100, node_id: 'D100', creator: { login: 'loning' }, description: writerDescription,
        payload: { workflow_run_id: 100, run_attempt: 1 } });
      attempts.set('100/2', { ...run, id: 100, run_attempt: 2, status: 'completed', conclusion: 'success' });
      recoveryJob = 'publish / coordinate';
      attempts.delete(id + '/6');
      await write();
      for (const oldId of [80, 90]) {
        const restored = rows.filter(row => row.payload.workflow_run_id === oldId && row.payload.run_attempt === 2);
        assert.equal(restored.length, 1);
        assert.equal(restored[0].description, name);
        assert.equal(statuses.findLast(s => s.deployment_id === restored[0].id).state, 'success');
      }
      assert.equal(rows.some(row => row.payload.workflow_run_id === 100 && row.payload.run_attempt === 2), false);
      for (const [coordinate, finish, expected, prepare] of [
        ['skipped', 'success', 'success'], ['success', 'failure', 'failure'],
        ['cancelled', 'skipped', 'error'], ['failure', 'skipped', 'failure'],
        ['skipped', 'skipped', 'error', 'cancelled'],
      ]) {
        context.runId++;
        await track(github, context, source, { pin: { result: 'success' }, plan: { result: 'skipped' },
          ...(prepare && { prepare: { result: prepare } }),
          coordinate: { result: coordinate }, finish: { result: finish } });
        assert.equal(statuses.at(-1).state, expected);
      }
    }
    process.env.GITHUB_REF_PROTECTED = 'false';
    await assert.rejects(write(), /protected publisher/);
    assert.equal(rows.length, environment === 'cache-release' ? 16 : 6);
  }
});
