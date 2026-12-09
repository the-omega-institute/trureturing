import { createRequire } from 'node:module';
import { writeFile, readFile, rm } from 'node:fs/promises';
import { resolve, join, basename } from 'node:path';
import { createHash } from 'node:crypto';

const [sdk, controls, prefix, snapshot, digest, state] = process.argv.slice(2);
if (!/^refs\/heads\/integration-shard-restore-[a-z0-9-]+$/.test(process.env.GITHUB_REF)) {
  throw new Error('fixture requires an isolated cache ref');
}
const require = createRequire(resolve(sdk, 'package.json'));
const cache = require('@actions/cache');
const indexPath = 'build/lean-cache/shards/index.json';
const path = 'build/lean-cache/shards/payload/' + digest + '.tar.gz';
const payload = Buffer.from((await readFile(join(controls, 'ring-payload.base64'), 'utf8')).trim(), 'base64');
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
if (sha(payload) !== digest) throw new Error('Ring transport does not match its receipt');
const observations = {};
const outputs = [[indexPath, snapshot, await readFile(indexPath)]];
if (state !== 'missing') outputs.unshift([path, prefix + 'material-' + digest, state === 'bad' ? Buffer.from('interrupted') : payload]);
for (const [file, key, bytes] of outputs) {
  await writeFile(file, bytes);
  const id = await cache.saveCache([file], key);
  if (!Number.isSafeInteger(id) || id <= 0) throw new Error('cache service did not finalize ' + key);
  await rm(file);
  const matched = await cache.restoreCache([file], key, []);
  if (matched !== key || sha(await readFile(file)) !== sha(bytes)) throw new Error('cache service returned different bytes');
  observations[basename(file)] = { id, matched, bytes: bytes.length, sha256: sha(bytes) };
  await rm(file);
}
await writeFile(join(process.env.QUAL_EVIDENCE, 'transport-' + state + '.json'), JSON.stringify(observations));
