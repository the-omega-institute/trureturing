import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join } from 'node:path';

export function compilerProgress(root) {
  const profile = join(root, 'Meta/compile-progress');
  const tool = 'http:trureturing-compiler-cache';
  const options = {
    env: {...process.env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml',
      MISE_CEILING_PATHS: dirname(profile), MISE_TRUSTED_CONFIG_PATHS: profile},
    encoding: 'utf8'
  };
  const mise = (...args) => execFileSync('mise', ['-C', profile, ...args], options).trim();
  mise('install', tool);
  const binary = mise('which', 'trureturing-compiler-publication', '--tool', tool);
  const previous = mise('current', tool) === '0.1.0-alpha.16.pr.207';
  const scripts = join(dirname(dirname(binary)), 'lib/checkpoint/tools/scripts/worktree');
  const helper = join(root, '.github/actions/lean-report-compile-checkpoint/progress.py');
  // The preceding compiler-cache package already ships these fixed wire modules.
  const legacy = 'import runpy,sys; sys.path.insert(0,sys.argv.pop(1)); '
    + 'import lean_actions_shards,lean_cache_release,lean_release_index; '
    + 'sys.argv=sys.argv[1:]; runpy.run_path(sys.argv[0],run_name="__main__")';

  return (command, directory) => {
    const program = previous ? 'python3' : binary;
    const args = previous ? ['-I', '-B', '-c', legacy, scripts, helper, command, directory]
      : ['compiler-progress', command, root, directory];
    if (command === 'changed') {
      const result = spawnSync(program, args, {stdio: 'ignore'});
      if (result.error) throw result.error;
      return result.status;
    }
    execFileSync(program, args, {stdio: 'inherit'});
  };
}
