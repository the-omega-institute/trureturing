import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {test} from 'node:test';
import {fileURLToPath} from 'node:url';

const script = fileURLToPath(new URL('./bootstrap.mjs', import.meta.url));
const root = resolve(fileURLToPath(new URL('../../../', import.meta.url)));
const runtime = 'trureturing-compiled-judge-runtime';
const tool = 'http:' + runtime;

// Exercise the actual process replacement. No dependency on the runner's
// installed mise, environment, network or credentials.
function fixture(t) {
  const dir = mkdtempSync(join(tmpdir(), 'report bootstrap '));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const log = join(dir, 'calls');
  const program = join(dir, 'pinned publisher');
  const record = `#!${process.execPath}
    const fs = require('node:fs');
    const env = process.env;
    const args = process.argv.slice(2);
    fs.appendFileSync(env.LOG, JSON.stringify({args, env, pid: process.pid}) + '\\n');
  `;
  writeFileSync(join(dir, 'mise'), record + `
    if (args[2] === 'which') console.log(env.REPLY);
    if (args[2] === env.FAIL) process.exit(23);
  `, {mode: 0o700});
  writeFileSync(program, record + `
    process.stdout.write(Buffer.alloc(300001, 42));
    process.exitCode = Number(env.STATUS || 0);
  `, {mode: 0o700});
  return (operation, extra = {}, args = []) => {
    rmSync(log, {force: true});
    const result = spawnSync(process.execPath, [script, ...args], {cwd: dir, env: {
      LOG: log, PATH: dir, INPUT_OPERATION: operation, REPLY: program,
      ACTIONS_RUNTIME_TOKEN: 'runner token', ACTIONS_RESULTS_URL: 'https://results.test/',
      TRURETURING_REPORT_CACHE: 'inherited cache', TRURETURING_REPORT_COMPILER: 'inherited compiler',
      GITHUB_REPOSITORY: 'the-omega-institute/trureturing', GITHUB_REF: 'refs/heads/dev',
      GITHUB_REF_PROTECTED: 'true', STRATALINT_CACHE_WRITES: 'true', GITHUB_EVENT_NAME: 'schedule',
      GITHUB_WORKFLOW_REF: 'the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev',
      TRURETURING_REPORT_WORKER_RUNTIME: '/worker', 'INPUT_TARGETS-FILE': 'targets.json',
      GITHUB_WORKSPACE: dir, ...extra,
    }});
    assert.ifError(result.error);
    assert.equal(result.signal, null);
    const calls = existsSync(log) ? readFileSync(log, 'utf8').trim().split('\n').map(JSON.parse) : [];
    return {...result, calls};
  };
}

test('bootstrap installs the owner pin and hands the original process to the action', t => {
  const run = fixture(t);
  for (const op of ['restore', 'restore-compilers', 'restore-pr-reports', 'publish']) {
    const profile = join(root, 'Meta', op === 'restore-compilers'
      ? 'hosted-compiler-restore' : op === 'restore' ? 'hosted-push-report-restore' : 'report-publisher-facts');
    const status = op === 'publish' ? 27 : 0;
    const result = run(op, {STATUS: String(status), 'INPUT_REPORT-SELECTION': 'PR selection.json',
      GITHUB_EVENT_NAME: op === 'restore-pr-reports' ? 'pull_request' : 'schedule'});
    assert.equal(result.status, status, result.stderr.toString());
    assert.deepEqual(result.stdout, Buffer.alloc(300001, 42));
    const [install, which, action] = result.calls;
    assert.deepEqual(result.calls.map(c => c.args), [
      ['-C', profile, 'install', tool],
      ['-C', profile, 'which', runtime, '--tool', tool],
      ['report-action'],
    ]);
    for (const call of [install, which]) {
      assert.equal(call.env.MISE_OVERRIDE_CONFIG_FILENAMES, 'mise.toml');
      assert.equal(call.env.MISE_CEILING_PATHS, join(root, 'Meta'));
      assert.equal(call.env.MISE_TRUSTED_CONFIG_PATHS, profile);
    }
    assert.equal(action.pid, result.pid);
    assert.equal(action.env.LEAN_REPORT_CACHE_BRIDGE, script);
    assert.equal(action.env.ACTIONS_RUNTIME_TOKEN, 'runner token');
    assert.equal(action.env.ACTIONS_RESULTS_URL, 'https://results.test/');
    assert.equal(action.env['INPUT_REPORT-SELECTION'], 'PR selection.json');
    assert.equal(action.env.TRURETURING_REPORT_CACHE, undefined);
    assert.equal(action.env.TRURETURING_REPORT_COMPILER, undefined);
    assert.equal(action.env.MISE_TRUSTED_CONFIG_PATHS, undefined);
  }
});

test('a failed compiler pin never falls through to a Report install', t => {
  const result = fixture(t)('restore-compilers', {FAIL: 'install'});
  assert.equal(result.status, 1);
  assert.deepEqual(result.calls.map(c => c.args), [[
    '-C', join(root, 'Meta/hosted-compiler-restore'), 'install', tool,
  ]]);
});

test('bad arguments and tool failures stop before the first worker', t => {
  const run = fixture(t);
  const args = run('publish', {}, ['unexpected']);
  assert.equal(args.status, 1);
  assert.deepEqual(args.calls, []);
  for (const extra of [{FAIL: 'install'}, {FAIL: 'which'}, {REPLY: 'relative'}, {REPLY: '/a\n/b'}]) {
    const result = run('publish', extra);
    assert.equal(result.status, 1, result.stderr.toString());
    assert.equal(result.calls.length, extra.FAIL === 'install' ? 1 : 2);
    assert.doesNotMatch(result.stderr.toString(), /runner token/);
  }
});

test('untrusted writer jobs stop before bootstrap installs', t => {
  const run = fixture(t);
  for (const [op, key] of [
    ['backfill', 'GITHUB_REF_PROTECTED'], ['publish', 'GITHUB_REPOSITORY'],
    ['coordinate', 'GITHUB_REF'], ['finalize-lane', 'STRATALINT_CACHE_WRITES'],
    ['reuse', 'GITHUB_WORKFLOW_REF'], ['publish', 'GITHUB_EVENT_NAME'],
  ]) {
    const result = run(op, {[key]: 'false'});
    assert.equal(result.status, 1);
    assert.match(result.stderr.toString(), /require the protected report publisher/);
    assert.deepEqual(result.calls, []);
  }
});

test('missing inputs and wrong read events never install a runtime', t => {
  const run = fixture(t);
  for (const [op, overrides] of [
    ['restore', {GITHUB_EVENT_NAME: 'pull_request'}],
    ['restore', {'INPUT_TARGETS-FILE': ''}],
    ['restore-compilers', {'INPUT_TARGETS-FILE': ''}],
    ['restore-pr-reports', {GITHUB_EVENT_NAME: 'pull_request'}],
    ['restore-pr-reports', {'INPUT_REPORT-SELECTION': 'pr.json'}],
    ['finalize-lane', {TRURETURING_REPORT_WORKER_RUNTIME: ''}],
  ]) {
    const result = run(op, overrides);
    assert.equal(result.status, 1);
    assert.deepEqual(result.calls, []);
  }
});
