import { DefaultArtifactClient } from '@actions/artifact';
import { appendFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';

const { CURRENT_PRODUCT_DIR, CURRENT_PLAN_ID, CURRENT_SHARD, GITHUB_RUN_ATTEMPT, GITHUB_OUTPUT } = process.env;
const sharded = Boolean(CURRENT_PLAN_ID || CURRENT_SHARD);
const prefix = sharded ? 'current-omega-shards-' + CURRENT_PLAN_ID : 'current-omega-product-' + GITHUB_RUN_ATTEMPT;
let producer = prefix;
if (sharded) {
  if (!/^[1-9][0-9]*$/.test(CURRENT_PLAN_ID) || !/^(0|[1-9][0-9]*)$/.test(CURRENT_SHARD)) {
    throw new Error('invalid current plan artifact ID or worker index');
  }
  producer = `${prefix}-s${CURRENT_SHARD}-a${GITHUB_RUN_ATTEMPT}`;
}
const names = readdirSync(CURRENT_PRODUCT_DIR).sort();
const batches = [];
const client = new DefaultArtifactClient();
// GitHub limits a producing job to 500 artifacts. Unpublished batches use the normal build.
for (const name of names.slice(0, 500)) {
  const batch = name.slice(producer.length + 1);
  if (!name.startsWith(producer + '-') || !/^[0-9]+-[0-9]+$/.test(batch)) {
    throw new Error('unexpected current compiler artifact: ' + name);
  }
  const directory = join(CURRENT_PRODUCT_DIR, name);
  try {
    const files = ['manifest.json', 'compiler.tar.gz'].map(file => join(directory, file));
    const root = sharded ? CURRENT_PRODUCT_DIR : directory;
    const artifact = await client.uploadArtifact(name, files, root, {compressionLevel: 0, retentionDays: 1});
    if (!artifact.id) throw new Error('artifact upload was not confirmed');
    if (!sharded) batches.push(batch);
  } catch (error) {
    console.warn('Current compiler artifact unavailable for Omega batch ' + batch + ': ' + error.message);
  }
}
appendFileSync(GITHUB_OUTPUT, 'prefix=' + prefix + '\nbatches=' + JSON.stringify(batches) + '\n');
