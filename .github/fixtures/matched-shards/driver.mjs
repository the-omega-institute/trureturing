import { spawnSync } from 'node:child_process';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
const controls = dirname(fileURLToPath(import.meta.url));
const subject = join(process.env.GITHUB_WORKSPACE, 'subject');
const child = spawnSync('python3', ['-B', join(controls, 'matched.py')], {
  cwd: subject, stdio: 'inherit',
  env: { ...process.env, GITHUB_WORKSPACE: subject, QUAL_NODE: process.execPath }
});
if (child.error) throw child.error;
process.exitCode = child.status ?? 1;
