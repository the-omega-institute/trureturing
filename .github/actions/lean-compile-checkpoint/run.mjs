import { compilerProgress } from './progress.mjs';
import { DefaultArtifactClient } from '@actions/artifact';
import { execFileSync, spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync } from 'node:fs';
import { join } from 'node:path';

const env = process.env;
const stage = env.STAGE;
if (!['common', '0', '1', '2', '3'].includes(stage)) throw new Error('unknown compiler stage');
const targets = (env.LEAN_LAYER_TARGETS || '').trim().split(/\s+/).filter(Boolean);
const tmp = mkdtempSync(join(env.RUNNER_TEMP, 'layer-progress-'));
const archiveDir = join(env.RUNNER_TEMP, 'lean-compile');
const workspace = env.GITHUB_WORKSPACE || process.cwd();
const buildSelector = join(workspace, 'Meta', 'compile-layer-build-selector');
const progress = compilerProgress(process.cwd());
const options = ['--stage', stage, '--artifacts', archiveDir, ...(targets.length ? ['--target', ...targets] : [])];
const checkout = execFileSync('git', ['rev-parse', 'HEAD'], {encoding: 'utf8'}).trim();
env.PROJECT_SEED = createHash('sha256').update(JSON.stringify([checkout, stage, targets])).digest('hex');
const dependencyPins = execFileSync('git', ['ls-tree', 'HEAD', '--', 'lean-toolchain', 'lake-manifest.json']);
env.DEPENDENCY_SEED = createHash('sha256').update(dependencyPins).digest('hex');
mkdirSync(archiveDir, {recursive: true});

const supervisorTool = 'http:trureturing-report-supervisor';
const supervisorProfile = env['INPUT_SUPERVISOR-PROFILE'];
execFileSync('mise', ['-C', supervisorProfile, 'install', supervisorTool], {stdio: 'inherit'});
const supervisor = execFileSync('mise', ['-C', supervisorProfile, 'which',
  'trureturing-report-supervisor', '--tool', supervisorTool], {encoding: 'utf8'}).trim();

function compiler(seconds) {
  const command = ['--host-root', env.GITHUB_WORKSPACE,
    '--role', 'lean-layer-' + stage, '--', 'env', 'MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml',
    'MISE_CEILING_PATHS=' + join(workspace, 'Meta'), 'MISE_TRUSTED_CONFIG_PATHS=' + buildSelector,
    'mise', '-C', buildSelector, 'exec', 'http:trureturing-compiled-judge-runtime', '--',
    'trureturing-compiled-judge-runtime', '--host-root', workspace, 'checkpoint-stage-build', ...options];
  return new Promise((resolve, reject) => {
    // The supervisor owns the compiler's process group and reaps it before packing.
    const proc = spawn('bash', ['.github/actions/lean-compile-layer/measure.sh', supervisor, ...command], {
      env: {...env, STRATALINT_BUILD_TIMEOUT_SECONDS: String(seconds)}, stdio: 'inherit'
    });
    proc.once('error', reject);
    proc.once('exit', resolve);
  });
}

const [repositoryOwner, repositoryName] = env.GITHUB_REPOSITORY.split('/');
const findBy = {token: env.GH_TOKEN, repositoryOwner, repositoryName, workflowRunId: Number(env.GITHUB_RUN_ID)};
const prefix = 'lean-compile-progress-' + env.GITHUB_RUN_ID + '-' + stage + '-';
const client = new DefaultArtifactClient();
const endpoint = 'repos/' + env.GITHUB_REPOSITORY + '/actions/runs/' + env.GITHUB_RUN_ID + '/artifacts?per_page=100';
const pages = JSON.parse(execFileSync('gh', ['api', '--paginate', '--slurp', endpoint], {encoding: 'utf8'}));
const previous = pages.flatMap(page => page.artifacts)
  .filter(a => !a.expired && a.name.startsWith(prefix))
  .map(a => {
    const suffix = a.name.slice(prefix.length).match(/^([1-9]\d*)-([1-9]\d*)$/);
    if (!suffix || !/^sha256:[0-9a-f]{64}$/.test(a.digest || '')) throw new Error('invalid progress artifact');
    return {...a, attempt: Number(suffix[1]), round: Number(suffix[2])};
  }).filter(a => a.attempt < Number(env.GITHUB_RUN_ATTEMPT))
  .sort((a,b) => a.attempt - b.attempt || a.round - b.round);
for (const a of previous) {
  const dir = join(tmp, 'input-' + a.id);
  const response = await client.downloadArtifact(a.id, {findBy, path: dir, expectedHash: a.digest});
  if (response.digestMismatch) throw new Error('progress artifact digest mismatch: ' + a.id);
  console.log('LEAN_LAYER_PROGRESS restoring=' + a.id + ' bytes=' + a.size_in_bytes + ' stage=' + stage);
  progress('restore', dir);
  rmSync(dir, {recursive: true});
}
let seconds = 900;
for (let round = 1; ; ++round) {
  const out = join(tmp, 'round-' + round);
  progress('mark', out);
  const status = await compiler(seconds);
  if (status === 0) break;
  if (status !== 124) throw new Error('layer compilation failed: ' + status);
  progress('save', out);
  const manifest = join(out, 'manifest.json');
  if (!existsSync(manifest)) {
    seconds = Math.min(21600, seconds * 2);
    continue;
  }
  const payload = join(out, 'outputs.tar.gz');
  const name = prefix + env.GITHUB_RUN_ATTEMPT + '-' + round;
  const artifact = await client.uploadArtifact(name, [manifest, payload], out, {compressionLevel: 0, retentionDays: 7});
  if (!artifact.id) throw new Error('progress artifact was not confirmed');
  console.log('LEAN_LAYER_PROGRESS saved=' + artifact.id + ' bytes=' + statSync(payload).size
    + ' stage=' + stage + ' groups=' + JSON.parse(readFileSync(manifest)).groups);
  rmSync(out, {recursive: true});
  seconds = 900;
}
