const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const [root, log] = process.argv.slice(2);
const watches = new Map();
const hashed = new Map();

function record(folder, entry, event) {
  const result = {time: Date.now(), folder, entry, event};
  const file = path.join(root, folder, entry);
  try {
    if (entry === '.release-sha256') {
      result.stamp = fs.readFileSync(file, 'utf8').trim();
    } else if (folder === 'Meta' && entry === 'tools-release.json') {
      const data = fs.readFileSync(file);
      result.sha256 = crypto.createHash('sha256').update(data).digest('hex');
      try {
        const contents = JSON.parse(data);
        if (contents && typeof contents === 'object') result.aggregate_lock = contents.sha256;
      } catch (error) {
        if (!(error instanceof SyntaxError)) throw error;
      }
    } else if (folder === 'build/tools-releases' && entry.endsWith('.tar.gz')) {
      const fd = fs.openSync(file, 'r');
      try {
        const stat = fs.fstatSync(fd, {bigint: true});
        if (stat.isFile()) {
          const identity = [stat.dev, stat.ino, stat.size, stat.mtimeNs].join('/');
          if (!hashed.has(identity)) {
            const hash = crypto.createHash('sha256');
            const buffer = Buffer.allocUnsafe(128 * 1024);
            let n;
            while ((n = fs.readSync(fd, buffer)) > 0) hash.update(buffer.subarray(0, n));
            hashed.set(identity, hash.digest('hex'));
          }
          result.sha256 = hashed.get(identity);
        }
      } finally { fs.closeSync(fd); }
    }
  } catch (error) {
    if (!['ENOENT', 'ENOTDIR', 'EISDIR'].includes(error.code)) throw error;
    result.missing = error.code === 'ENOENT' || error.code === 'ENOTDIR';
  }
  fs.appendFileSync(log, JSON.stringify(result) + '\n');
}

function watch(folder) {
  const dir = path.join(root, folder);
  let stat;
  try { stat = fs.statSync(dir); } catch (error) {
    if (!['ENOENT', 'ENOTDIR'].includes(error.code)) throw error;
  }
  const previous = watches.get(folder);
  if (stat?.isDirectory() && previous?.ino === stat.ino) return;
  if (previous) {
    previous.observer.close();
    watches.delete(folder);
  }
  if (!stat?.isDirectory()) return;
  const observer = fs.watch(dir, (event, file) => {
    const entry = String(file || '');
    if (folder === '.' && ['tools', 'build'].includes(entry)) {
      record(folder, entry, event);
      watch(entry);
      if (entry === 'build') watch('build/tools-releases');
    } else if (folder === 'build' && entry === 'tools-releases') {
      record(folder, entry, event);
      watch('build/tools-releases');
    } else if ((folder === 'tools' && entry === '.release-sha256') ||
               (folder === 'Meta' && entry === 'tools-release.json') ||
               (folder === 'build/tools-releases' && entry.endsWith('.tar.gz'))) {
      record(folder, entry, event);
    }
  });
  watches.set(folder, {ino: stat.ino, observer});
  // An atomic directory install may arrive with its stamp or archives in place.
  if (folder === 'tools' && fs.existsSync(path.join(dir, '.release-sha256'))) {
    record(folder, '.release-sha256', 'discovered');
  }
  if (folder === 'build/tools-releases') {
    for (const file of fs.readdirSync(dir)) {
      if (file.endsWith('.tar.gz')) record(folder, file, 'discovered');
    }
  }
}

for (const folder of ['.', 'Meta', 'build', 'build/tools-releases', 'tools']) watch(folder);
process.stdout.write('ready\n');
process.stdin.resume();
process.stdin.on('end', () => {
  for (const {observer} of watches.values()) observer.close();
  process.exit(0);
});
