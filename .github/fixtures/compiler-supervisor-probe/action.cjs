const {execFileSync} = require('node:child_process');
const {join} = require('node:path');
execFileSync('python3', ['-B', join(__dirname, 'exercise.py')], {stdio: 'inherit'});
