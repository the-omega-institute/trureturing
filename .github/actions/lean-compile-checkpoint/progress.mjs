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

  return (command, directory) => {
    const args = ['compiler-progress', command, root, directory];
    if (command === 'changed') {
      const result = spawnSync(binary, args, {stdio: 'ignore'});
      if (result.error) throw result.error;
      return result.status;
    }
    execFileSync(binary, args, {stdio: 'inherit'});
  };
}
