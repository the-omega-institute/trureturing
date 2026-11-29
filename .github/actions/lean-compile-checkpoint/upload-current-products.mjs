import { DefaultArtifactClient } from '@actions/artifact';
import { appendFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';

const { CURRENT_PRODUCT_DIR, GITHUB_RUN_ATTEMPT, GITHUB_OUTPUT } = process.env;
const prefix = 'current-omega-product-' + GITHUB_RUN_ATTEMPT;
const names = readdirSync(CURRENT_PRODUCT_DIR).sort();
const batches = [];
const client = new DefaultArtifactClient();
// GitHub limits a producing job to 500 artifacts. Unpublished batches use the normal build.
for (const name of names.slice(0, 500)) {
  const batch = name.slice(prefix.length + 1);
  if (!name.startsWith(prefix + '-') || !/^[0-9]+-[0-9]+$/.test(batch)) {
    throw new Error('unexpected current compiler artifact: ' + name);
  }
  const directory = join(CURRENT_PRODUCT_DIR, name);
  try {
    const files = ['manifest.json', 'compiler.tar.gz'].map(file => join(directory, file));
    const artifact = await client.uploadArtifact(name, files, directory, {compressionLevel: 0, retentionDays: 1});
    if (!artifact.id) throw new Error('artifact upload was not confirmed');
    batches.push(batch);
  } catch (error) {
    console.warn('Current compiler artifact unavailable for Omega batch ' + batch + ': ' + error.message);
  }
}
appendFileSync(GITHUB_OUTPUT, 'prefix=' + prefix + '\nbatches=' + JSON.stringify(batches) + '\n');
