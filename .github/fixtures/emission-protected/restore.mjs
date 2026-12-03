// The dispatch fixture needs the PR reader's explicit selection form.
// Use the fixed checkout's reader and unchanged Node cache transport.
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync, existsSync, readFileSync, readdirSync, writeFileSync} from 'node:fs';
import {join, dirname, delimiter, isAbsolute} from 'node:path';

// The local bridge only exchanges addressed bytes with the production writer and reader.
function isolated(storage, operation, request, output) {
  const input = JSON.parse(readFileSync(request));
  const hex = /^[0-9a-f]{64}$/;
  const address = (type, id) => {
    if (!hex.test(id)) throw Error('Invalid fixture cache address');
    return join(storage, type + '-' + id);
  };
  const verify = (data, {sha256, bytes, source}) => {
    if (data.length !== bytes || createHash('sha256').update(data).digest('hex') !== sha256 ||
        !/^[0-9a-f]{40}$/.test(source)) throw Error('Fixture cache bytes differ from address');
  };
  if (!isAbsolute(storage) || process.env.STRATALINT_CACHE_WRITES !== 'false') {
    throw Error('Invalid fixture cache location or shared write mode');
  }
  if (['put-unit', 'put-catalog'].includes(operation)) {
    const confirmed = [];
    for (const {id, path, sha256, bytes, source} of input) {
      const entry = address(operation.slice(4), id);
      const receipt = {sha256, bytes, source};
      verify(readFileSync(path), receipt);
      copyFileSync(path, entry);
      verify(readFileSync(entry), receipt);
      writeFileSync(entry + '.json', JSON.stringify(receipt));
      confirmed.push(id);
    }
    writeFileSync(output, JSON.stringify(confirmed));
    return;
  }
  const hits = {};
  if (['get-unit', 'get-catalog'].includes(operation)) {
    for (const id of input) {
      const entry = address(operation.slice(4), id);
      if (!existsSync(entry + '.json')) continue;
      const receipt = JSON.parse(readFileSync(entry + '.json'));
      const data = readFileSync(entry);
      verify(data, receipt);
      writeFileSync(join(output, id + '.tar.gz'), data);
      hits[id] = receipt;
    }
  } else if (operation !== 'get') {
    throw Error('Unrecognized fixture cache operation');
  }
  writeFileSync(join(output, 'hits.json'), JSON.stringify(hits));
}

function restoreShared() {
  const root = process.env.GITHUB_WORKSPACE;
  const area = join(process.env.RUNNER_TEMP, 'emission-comparison');
  const selection = join(area, 'cache-plan', 'report-selection.json');
  const facts = join(area, 'shared-report-facts.json');
  if (process.env.STRATALINT_CACHE_WRITES !== 'false' || existsSync(facts) ||
      ['report-facts', 'report-candidates', 'modules'].some(name => {
        const directory = join(root, '.lake/build/lean-inspector', name);
        return existsSync(directory) && readdirSync(directory).length > 0;
      })) {
    throw Error('Expected a clean read-only fact restore');
  }
  mkdirSync(area, {recursive: true});
  const result = spawnSync('python3', [
    join(root, '.github/scripts/restore_report_progress.py'),
    '--report-selection', selection, '--actions-only',
  ], {
    cwd: root,
    env: {
      ...process.env,
      PATH: dirname(process.execPath) + delimiter + process.env.PATH,
      LEAN_REPORT_CACHE_BRIDGE: join(root, '.github/actions/lean-report-cache/run.mjs'),
      LEAN_MODULE_ACTIONS_CACHE: '0',
      STRATALINT_REPORT_FACT_SELECTION: facts,
    },
    stdio: ['ignore', 'pipe', 'inherit'],
    encoding: 'utf8',
  });
  if (result.error) throw result.error;
  process.stdout.write(result.stdout);
  if (result.status !== 0 || !existsSync(facts)) {
    throw Error('Protected reader did not produce a selection');
  }
  const lines = result.stdout.trimEnd().split('\n');
  const stats = JSON.parse(lines.at(-1));
  const prefix = 'Report selected protected catalog ';
  const catalogs = lines.filter(line => line.startsWith(prefix)).map(line => JSON.parse(line.slice(prefix.length)));
  const verified = 'Report cache verified bytes ';
  const verifiedBytes = lines.filter(line => line.startsWith(verified)).map(line => JSON.parse(line.slice(verified.length)));
  writeFileSync(join(area, 'shared-restore.json'), JSON.stringify({stats, catalogs, verifiedBytes}));
}

if (process.env.EMISSION_FIXTURE_CACHE) {
  isolated(process.env.EMISSION_FIXTURE_CACHE, ...process.argv.slice(2));
} else {
  restoreShared();
}
