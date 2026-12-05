/* Observe the real child_process calls without changing compiler argv or status. */
const cp = require('node:child_process');
const {appendFileSync} = require('node:fs');
const {basename} = require('node:path');
const {syncBuiltinESMExports} = require('node:module');
const file = process.env.NODE_FIXTURE_EVENTS;
function record(row) {
  appendFileSync(file, JSON.stringify(row) + '\n', {mode: 0o600});
}
const spawn = cp.spawn;
cp.spawn = function (command, args, options) {
  const child = spawn.apply(this, arguments);
  if (args.includes('tools/scripts/worktree/lean_compile_layers.py')) {
    record({kind: 'spawn', parent: process.pid, pid: child.pid, argv: [command, ...args]});
    child.once('exit', (status, signal) => record({kind: 'exit', pid: child.pid, status, signal}));
    const kill = child.kill;
    child.kill = function (signal) {
      const sent = kill.apply(this, arguments);
      record({kind: 'node-signal', sender: process.pid, recipient: child.pid, signal, sent});
      return sent;
    };
  }
  return child;
};
const exec = cp.execFileSync;
cp.execFileSync = function (command, args, options) {
  let op;
  if (basename(command) === 'trureturing-compiler-publication' && args[0] === 'compiler-progress') {
    op = args[1];
  } else if (basename(command) === 'python3' &&
      args.some(a => a.endsWith('/progress.py') || a.endsWith('lean-report-compile-checkpoint/progress.py'))) {
    op = args.at(-2);
  }
  if (['mark', 'save', 'restore'].includes(op)) {
    record({kind: 'progress', op, argv: [command, ...args]});
    // The original observe-save.cjs handles the compiled publication entry.
    if (op === 'save' && basename(command) !== 'trureturing-compiler-publication') {
      exec(process.env.SUPERVISOR_PROBE_PYTHON,
        [process.env.SUPERVISOR_PROBE_DRIVER, 'before-save'], {stdio: 'inherit'});
    }
  } else if (command === 'mise') {
    record({kind: 'mise', argv: [command, ...args]});
  }
  const result = exec.apply(this, arguments);
  if (['mark', 'save', 'restore'].includes(op)) record({kind: 'progress-return', op});
  return result;
};
syncBuiltinESMExports();
