// The dispatch fixture needs the PR reader's explicit selection form.
// Use the fixed checkout's reader and unchanged Node cache transport.
import {spawnSync} from 'node:child_process';
import {mkdirSync, existsSync, readdirSync} from 'node:fs';
import {join, dirname, delimiter} from 'node:path';

const root = process.env.GITHUB_WORKSPACE;
const area = join(process.env.RUNNER_TEMP, 'emission-comparison');
const selection = join(area, 'cache-plan', 'report-selection.json');
const facts = join(area, 'protected-report-facts.json');
if (process.env.STRATALINT_CACHE_WRITES !== 'false' || existsSync(facts) ||
    ['report-facts', 'report-candidates', 'modules'].some(name => {
      const directory = join(root, '.lake/build/lean-inspector', name);
      return existsSync(directory) && readdirSync(directory).length > 0;
    })) {
  throw Error('Expected a clean read-only fact restore');
}
mkdirSync(area, {recursive: true});
const result = spawnSync('python3', [
  join(root, '.github/scripts/restore_report_progress.py'),
  '--report-selection', selection, '--actions-only',
], {
  cwd: root,
  env: {
    ...process.env,
    PATH: dirname(process.execPath) + delimiter + process.env.PATH,
    LEAN_REPORT_CACHE_BRIDGE: join(root, '.github/actions/lean-report-cache/run.mjs'),
    LEAN_MODULE_ACTIONS_CACHE: '0',
    STRATALINT_REPORT_FACT_SELECTION: facts,
  },
  stdio: 'inherit',
});
if (result.error) throw result.error;
if (result.status !== 0 || !existsSync(facts)) {
  throw Error('Protected reader did not produce a selection');
}
