import {spawnSync} from 'node:child_process';
import {resolve} from 'node:path';

const operation = process.env.INPUT_OPERATION;
if (!['restore', 'restore-compilers'].includes(operation) || process.env.STRATALINT_CACHE_WRITES !== 'false') {
  throw new Error('The diagnostic accepts read operations only');
}
const original = resolve('.github/actions/lean-report-cache/run.mjs');
const result = spawnSync(process.execPath, [original], {
  stdio: 'inherit',
  env: {...process.env, GITHUB_EVENT_NAME: 'pull_request', GITHUB_JOB: 'current'},
});
if (result.error) throw result.error;
process.exitCode = result.status ?? 1;
