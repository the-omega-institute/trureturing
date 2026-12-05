const cp = require('node:child_process');
const {basename} = require('node:path');
const {syncBuiltinESMExports} = require('node:module');
const original = cp.execFileSync;
cp.execFileSync = function (command, args, options) {
  if (basename(command) === 'trureturing-compiler-publication' &&
      args[0] === 'compiler-progress' && args[1] === 'save') {
    original(process.env.SUPERVISOR_PROBE_PYTHON,
      [process.env.SUPERVISOR_PROBE_DRIVER, 'before-save'], {stdio: 'inherit'});
  }
  return original.apply(this, arguments);
};
syncBuiltinESMExports();
