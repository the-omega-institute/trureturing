import { createRequire } from 'node:module';
import { writeFile, readFile, rm } from 'node:fs/promises';
import { resolve, join, basename } from 'node:path';
import { createHash } from 'node:crypto';

const [sdk, controls, prefix, snapshot, digest, state] = process.argv.slice(2);
const phase = process.env.SHARD_PHASE;
if (!/^refs\/heads\/integration-shard-restore-[a-z0-9-]+$/.test(process.env.GITHUB_REF)
    || !['seed', 'consume'].includes(phase)) {
  throw new Error('fixture requires an isolated cache ref and a registered phase');
}
const require = createRequire(resolve(sdk, 'package.json'));
const cache = require('@actions/cache');
const indexPath = 'build/lean-cache/shards/index.json';
const path = 'build/lean-cache/shards/payload/' + digest + '.tar.gz';
const payload = Buffer.from((await readFile(join(controls, 'ring-payload.base64'), 'utf8')).trim(), 'base64');
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
if (sha(payload) !== digest) throw new Error('Ring transport does not match its receipt');
const receipt = 'transport-' + state + '.json';
const producer = phase === 'consume' ? JSON.parse(await readFile(join(process.env.RUNNER_TEMP, 'matched-seeds', receipt))) : {};
const observations = {};
const outputs = [[indexPath, snapshot, await readFile(indexPath)]];
if (state !== 'missing') outputs.unshift([path, prefix + 'material-' + digest, state === 'bad' ? Buffer.from('interrupted') : payload]);
for (const [file, key, bytes] of outputs) {
  const name = basename(file);
  const expected = { matched: key, bytes: bytes.length, sha256: sha(bytes) };
  if (phase === 'seed') {
    await writeFile(file, bytes);
    const id = await cache.saveCache([file], key);
    if (!Number.isSafeInteger(id) || id <= 0) throw new Error('cache service did not finalize ' + key);
    observations[name] = { id, ...expected };
  } else {
    await rm(file, { force: true });
    const selected = producer[name];
    if (!(selected?.id > 0) || selected.matched !== key || selected.sha256 !== expected.sha256 || selected.bytes !== expected.bytes) {
      throw new Error('independent snapshot differs from the producer receipt for ' + name);
    }
    const matched = await cache.restoreCache([file], key, []);
    if (matched !== key) throw new Error('cache backend did not return the finalized key ' + key);
    if (sha(await readFile(file)) !== expected.sha256) throw new Error('download checksum differs for ' + name);
    observations[name] = selected;
  }
  await rm(file);
}
await writeFile(join(process.env.QUAL_EVIDENCE, receipt), JSON.stringify(observations));
