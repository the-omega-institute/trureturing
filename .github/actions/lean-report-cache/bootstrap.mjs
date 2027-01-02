// Node actions receive the runner's cache credentials. Replace the bootstrap
// process so signals and the runner's output pipes belong to the selected tool.
import {execFileSync} from 'node:child_process';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

const root = fileURLToPath(new URL('../../../', import.meta.url)).slice(0, -1);
const runtime = 'trureturing-compiled-judge-runtime';
const tool = 'http:' + runtime;
const env = {...process.env, LEAN_REPORT_CACHE_BRIDGE: fileURLToPath(import.meta.url)};
delete env.TRURETURING_REPORT_CACHE;
delete env.TRURETURING_REPORT_COMPILER;

try {
  if (process.argv.length !== 2) throw Error('Unexpected Report action arguments');
  // Check the runner's trust boundary before installing anything. The native
  // command also authenticates its own caller, including direct invocations.
  const op = env.INPUT_OPERATION;
  const repo = 'the-omega-institute/trureturing';
  const pr = env.GITHUB_EVENT_NAME === 'pull_request';
  if (op === 'restore-pr-reports') {
    if (!pr || !env['INPUT_REPORT-SELECTION']) throw Error('restore-pr-reports requires a PR report-selection');
  } else if (op === 'restore' || op === 'restore-compilers') {
    if (op === 'restore' && pr) throw Error('Pull requests must use restore-pr-reports');
    if (!env['INPUT_TARGETS-FILE']) throw Error(op + ' requires targets-file');
  } else if (env.GITHUB_REPOSITORY !== repo || env.GITHUB_REF !== 'refs/heads/dev' ||
       env.GITHUB_REF_PROTECTED !== 'true' || env.STRATALINT_CACHE_WRITES !== 'true' ||
       env.GITHUB_WORKFLOW_REF !== repo + '/.github/workflows/report-release-publish.yml@refs/heads/dev' ||
       !['workflow_run', 'schedule', 'workflow_dispatch'].includes(env.GITHUB_EVENT_NAME)) {
    throw Error('Report cache writes require the protected report publisher');
  } else if (['publish', 'reuse', 'finalize-lane'].includes(op) && !env.TRURETURING_REPORT_WORKER_RUNTIME) {
    throw Error('Report ' + op + ' requires TRURETURING_REPORT_WORKER_RUNTIME');
  }
  // Compiler-only restore keeps its own pin and works without a Report install.
  const profile = join(root, 'Meta', op === 'restore-compilers'
    ? 'hosted-compiler-restore'
    : op === 'restore' ? 'hosted-push-report-restore' : 'report-publisher-facts');
  const options = {encoding: 'utf8', env: {...env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml',
    MISE_CEILING_PATHS: join(root, 'Meta'), MISE_TRUSTED_CONFIG_PATHS: profile}};
  execFileSync('mise', ['-C', profile, 'install', tool], {...options, stdio: ['ignore', 'inherit', 'inherit']});
  const program = execFileSync('mise', ['-C', profile, 'which', runtime, '--tool', tool], options).trim();
  if (!program.startsWith('/') || /[\r\n]/.test(program)) throw Error('Invalid Report action runtime');
  process.execve(program, [program, 'report-action'], env);
} catch (error) {
  console.error('Report cache operation failed: ' + String(error.message).split('?')[0].slice(0, 220));
  process.exitCode = 1;
}
