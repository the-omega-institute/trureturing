import { execFileSync } from 'node:child_process';
import { copyFileSync, mkdtempSync, rmSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const { HOME, PATH, RUNNER_TEMP } = process.env;
const source = dirname(fileURLToPath(import.meta.url));
const profile = join(process.cwd(), 'Meta', 'compile-progress');
const tool = 'http:trureturing-compiler-publication';
const env = {
  ...process.env, MISE_OVERRIDE_CONFIG_FILENAMES: 'mise.toml',
  MISE_CEILING_PATHS: dirname(profile), MISE_TRUSTED_CONFIG_PATHS: profile
};
execFileSync('mise', ['-C', profile, 'install', tool], { env, stdio: 'inherit' });
const publisher = execFileSync('mise', [
  '-C', profile, 'which', 'trureturing-compiler-publication', '--tool', tool
], { env, encoding: 'utf8' }).trim();
console.error('Compiler layer publisher selected', {
  publisher, operation: process.env.INPUT_OPERATION, stage: process.env.STAGE,
  run: process.env.GITHUB_RUN_ID, attempt: process.env.GITHUB_RUN_ATTEMPT
});

const client = mkdtempSync(join(RUNNER_TEMP, 'layer-sdk-'));
try {
  for (const name of ['package.json', 'package-lock.json', 'run.mjs']) {
    copyFileSync(join(source, name), join(client, name));
  }
  execFileSync('npm', ['ci', '--ignore-scripts', '--omit=dev', '--no-audit', '--no-fund'], {
    cwd: client, env: { HOME, PATH }, stdio: 'inherit', timeout: 120000
  });
  execFileSync(publisher, ['layer-action', process.execPath, join(client, 'run.mjs')], {
    stdio: 'inherit'
  });
} finally {
  rmSync(client, { recursive: true, force: true });
}
