import { join } from 'node:path';
import { createInterface } from 'node:readline';

// The publisher reads only SDK replies on stdout. Route toolkit logs separately.
const send = process.stdout.write.bind(process.stdout);
process.stdout.write = process.stderr.write.bind(process.stderr);
const { DefaultArtifactClient } = await import('@actions/artifact');
const client = new DefaultArtifactClient();

for await (const line of createInterface({ input: process.stdin, crlfDelay: Infinity })) {
  const { seq, op, id, digest, name, files, directory, retention } = JSON.parse(line);
  try {
    if (op === 'download') {
      const [repositoryOwner, repositoryName] = process.env.GITHUB_REPOSITORY.split('/');
      const findBy = {
        token: process.env.GH_TOKEN, repositoryOwner, repositoryName,
        workflowRunId: Number(process.env.GITHUB_RUN_ID)
      };
      const result = await client.downloadArtifact(id, { findBy, path: directory, expectedHash: digest });
      send(JSON.stringify({ seq, digestMismatch: result.digestMismatch }) + '\n');
    } else if (op === 'upload') {
      const paths = files.map(file => join(directory, file));
      const result = await client.uploadArtifact(name, paths, directory, {
        compressionLevel: 0, retentionDays: retention
      });
      send(JSON.stringify({ seq, id: result.id }) + '\n');
    } else {
      throw new Error('Unsupported artifact SDK operation');
    }
  } catch (error) {
    console.error('Compiler artifact SDK request failed', { seq, op, name, id, status: error?.statusCode ?? error?.status });
    send(JSON.stringify({ seq, error: 'artifact transfer failed' }) + '\n');
  }
}
