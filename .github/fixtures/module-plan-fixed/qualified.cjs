const fs=require('node:fs'), cp=require('node:child_process'), path=require('node:path');
const assert=require('node:assert/strict'), crypto=require('node:crypto');
const repo='the-omega-institute/trureturing';
const action='.github/actions/lean-cache-shards/run.mjs', profile='Meta/module-plan/mise.toml';
const sha=data=>crypto.createHash('sha256').update(data).digest('hex');
const candidate=path.resolve(process.argv[2]);
const selected={"sha":"1ba6ab4e28d641db03c28f79c2aee28373bbbd3b","tag":"compiler-cache-v0.1.0-alpha.55.pr.349","files":{"trureturing-compiler-cache-linux-x86_64.tar.gz":"abe4fd8fd1bd99608d093c1ef6c95a9d6397cfd631f027f8fe7d18e9fb3c14e5","trureturing-compiler-cache-linux-aarch64.tar.gz":"c24d721d2febaf3ed3941c45396b1aa181319a17b8de6b5400dc32d532bad122","trureturing-compiler-cache-macos-aarch64.tar.gz":"d0bbaac8a8f8368909c749a242a010b76e071d2525f62098c3812059fea38520","SHA256SUMS":"ee8730d773b9ade44b0544ac20cb84febae6f32f2f3666ddfadf826b69e6ea5d"},"base":"ccdd8ee13a80d57bac75c74cf07dc8d710b856b3","records":{"linux-aarch64":{"binary":"3a739efea5b35c9caa81a949cbae6ccd60e008a36db17023493d5bbba54a05e8"},"linux-x86_64":{"binary":"695324bacaf612fdeb31c908b89f49b312763f82b46e20a78b9d78bbf8475c42"},"macos-aarch64":{"binary":"95ecade826769049a35e89af5910f2ed0472cb1c3a0d5a457db2451da74a9fa7"}},"unchanged":{".github/actions/lean-cache-shards/action.yml":"862c4dc679e342d051d412918ecae1da29673fa02ab722d313e9a4444f9de25d",".github/actions/lean-cache-shards/package-lock.json":"c78ed370779dd790adb1aa5b7eb70d0aa899e1ccb746b08a08959553641ace07",".github/actions/lean-cache-shards/package.json":"2da20c0a5947f255d9b1860606c6e5049da9d5db5020a3d515fb28a2f9144636",".github/actions/lean-cache-shards/pin-source.py":"e9ca59cada3be4cb32e2c847cb04748210b96eaf287a223d0f47a41cf6a69cb8",".github/scripts/install-release-tools.sh":"f635ada7be451ecae335f918deb43075869f289fa137a3eee9067fe504cc6c62",".github/scripts/read-module-reports.py":"705b9575ba9a29269d1d5702d5e63f775abdccfcaece8e8aeb8eb8128ed845f8",".github/scripts/release-deployment.cjs":"74a20fadb8107f54deb5b5d2d115cf701b163fc3e29b5d9caf80891654691cfa"},"paths":{"Meta/module-plan/mise.toml":"6392a73d3dd001bcb76150d91e90c682da5c4f90702dfafee21cb4236be6c70c","Meta/FILEMAP.toml":"114931ed88315bbd9dce5f9658160e6793818f1bee4d46732a10548176111b29",".github/workflows/ci-compiler-release-writer.yml":"0e8dac3803e6f6ace9cf535590d4bb30b2b53ec41fce84b04aa7ef2a5b185f2b",".github/workflows/ci-lean-module-publication.yml":"4fac4758b6e99ec5b95a3e99cd875a124dd77045902d6dfc2eefe82b2a821e17",".github/actions/lean-publication-plan/action.yml":"ca81f1d4937cb255b99a774a570b11ca6cfeeec1f465582611be2a1eda3d5462",".github/actions/lean-cache-shards/run.mjs":"46fecb04868cb34739e9df963b60dc23bcc1e3af74bc6495c599d83d0404fce0",".github/actions/lean-cache-shards/test-generation.mjs":"d1e838d8f8a132093e0da517c9683fff921506e0ad5e33b0b545e423b08edb79"}};
assert(!selected.local_debug_only, 'debug builds cannot qualify a release');
const temp=path.resolve(process.env.RUNNER_TEMP), sandbox=fs.mkdtempSync(path.join(temp,'module-plan-'));
const root=path.join(sandbox,'checkout');
const controller=path.join(root,'release-workflow'),config=path.join(controller,path.dirname(profile));
const p=f=>path.join(root,f),save=(f,data,opts)=>{fs.mkdirSync(path.dirname(p(f)),{recursive:true});fs.writeFileSync(p(f),data,opts)};
const mock=(name,fn)=>save('bin/'+name,'#!'+process.execPath+'\n('+String(fn)+')();\n',{mode:0o755});
const run=(argv,env)=>cp.spawnSync(argv[0],argv.slice(1),{encoding:'utf8',cwd:root,env,timeout:120000});

function fakeGithub(){
  const fs=require('node:fs'),a=require('node:assert/strict');
  const model=JSON.parse(fs.readFileSync('model'));
  const [cmd,flag,endpoint,...rest]=process.argv.slice(2);
  a.deepEqual([cmd,flag],['api','--allow-escape-sequences']);
  const prefix='repos/the-omega-institute/trureturing/';
  a(endpoint.startsWith(prefix));
  const ep=endpoint.slice(prefix.length);
  fs.appendFileSync('ops',ep+'\n');
  if(ep==='releases/tags/'+model.tag){
    if(model.test==='absent'||model.test==='unavailable'){
      console.error(model.test==='absent'?'(HTTP 404)':'(HTTP 503)');
      process.exit(1);
    }
    process.stdout.write(JSON.stringify(model.release));
  }else if(ep==='git/ref/tags/'+model.tag){
    process.stdout.write(JSON.stringify(model.reference));
  }else if(ep==='releases/assets/17'){
    a.deepEqual(rest,['-H','Accept: application/octet-stream']);
    if(model.test==='dirty-during-read')fs.writeFileSync('Changed.lean','');
    if(model.test==='moved-during-read')require('node:child_process').execFileSync('git',['update-ref','HEAD',model.other]);
    process.stdout.write(model.test==='corrupt'?'bad':fs.readFileSync('saved'));
  }else throw Error('unexpected transport: '+ep);
}
function fallback(){
  const fs=require('node:fs'),a=require('node:assert/strict'),env=process.env;
  const model=JSON.parse(fs.readFileSync('model'));
  const report=env.INPUT_KIND==='report';
  fs.appendFileSync('ops','fallback\n');
  a.equal(env.LEAN_MODULE_ACTIONS_CACHE,'1');
  const output=require('node:path').join(env.RUNNER_TEMP,'module-plan.json');
  a.deepEqual(process.argv.slice(2),['-B','tools/scripts/worktree/lean_module_cache.py','plan',
    '--kind',env.INPUT_KIND,'--capacity','268435456','--output',output,'--prepare-release',
    ...(report?[]:['--compiler-dag','--legacy-checkpoints','--workers','500'])]);
  a(['absent','no-asset','starter','report','historical-controller'].includes(model.test));
  fs.writeFileSync(output,'legacy-'+env.INPUT_KIND+'\n');
}
const results=[];
try{
  const base={
    HOME:root,PATH:p('bin')+':'+process.env.PATH,
    MISE_CEILING_PATHS:root,MISE_TRUSTED_CONFIG_PATHS:config,
    MISE_DATA_DIR:path.join(sandbox,'mise-data'),MISE_CACHE_DIR:path.join(sandbox,'mise-cache'),MISE_STATE_DIR:path.join(sandbox,'mise-state'),MISE_CONFIG_DIR:path.join(sandbox,'mise-config'),
    GITHUB_WORKSPACE:root,GITHUB_REPOSITORY:repo,GITHUB_REF:'refs/heads/dev',GITHUB_REF_PROTECTED:'true',
    GITHUB_OUTPUT:p('outputs'),STRATALINT_CACHE_WRITES:'true',INPUT_OPERATION:'module-plan',
    RUNNER_TEMP:root,GITHUB_EVENT_NAME:'workflow_dispatch',GIT_CONFIG_NOSYSTEM:'1',GIT_CONFIG_GLOBAL:'/dev/null',
    GIT_AUTHOR_NAME:'Reader',GIT_AUTHOR_EMAIL:'reader@example.invalid',
    GIT_AUTHOR_DATE:'2026-12-12T00:00:00Z',GIT_COMMITTER_DATE:'2026-12-12T00:00:00Z',
    GIT_COMMITTER_NAME:'Reader',GIT_COMMITTER_EMAIL:'reader@example.invalid'
  };
  const pin='.github/actions/lean-publication-plan/action.yml';
  const consumers=['ci-compiler-release-writer','ci-lean-module-publication'].map(f=>'.github/workflows/'+f+'.yml');
  for(const f of [action,profile,pin,...consumers]){
    const bytes=fs.readFileSync(path.join(candidate,f));
    assert.equal(sha(bytes),selected.paths[f]);
    if(consumers.includes(f)){
      const sparse=bytes.toString().split('\n  plan:\n')[1].split('ref: $'+'{{ github.workflow_sha }}')[1].split('      - id: plan')[0];
      assert(sparse.includes('path: release-workflow'));
      assert(sparse.includes('/'+profile+'\n'));
    }
    if(f===pin){
      assert(bytes.includes('working_directory: release-workflow/Meta/module-plan'));
      assert(bytes.includes("LEAN_COMPILER_PLAN_REPLAY: $"+ "{{ inputs.kind == 'compiler' }}"));
    }
    save(f===action?f:'release-workflow/'+f,bytes);
  }
  mock('gh',fakeGithub);
  mock('python3',fallback);
  const git=(...args)=>cp.execFileSync('git',args,{cwd:root,env:base,encoding:'utf8'}).trim();
  git('init','-q');
  git('add','--',action);
  const tree=git('write-tree');
  const src=git('commit-tree',tree,'-m','source'),other=git('commit-tree',tree,'-m','other');
  git('update-ref','HEAD',src);
  const tag='lean-modules-'+src;
  const install=run(['mise','-C',config,'install','http:trureturing-compiler-cache'],base);
  assert.equal(install.status,0,install.stderr);
  const which=run(['mise','-C',config,'which','--tool','http:trureturing-compiler-cache','trureturing-compiler-publication'],base);
  assert.equal(which.status,0,which.stderr);
  const binary=which.stdout.trim(),fingerprint=sha(fs.readFileSync(binary));
  assert(fs.realpathSync(binary).startsWith(fs.realpathSync(base.MISE_DATA_DIR)+'/'));
  const platform=process.platform==='darwin'?'macos-aarch64':process.arch==='arm64'?'linux-aarch64':'linux-x86_64';
  assert.equal(fingerprint,selected.records[platform].binary);

  for(const test of ['work','empty','newline','large','absent','no-asset','starter','occupied',
      'unavailable','corrupt','wrong-source','wrong-tag','wrong-kind','wrong-schema','bad-lanes','bad-shards',
      'unprotected','dirty','dirty-during-read','moved-during-read','bad-width','bad-capacity',
      'report','historical-controller','withdrawn','restored']){
    const kind=test==='report'?'report':'compiler';
    const hit=['work','empty','newline','large','restored'].includes(test);
    const legacy=['absent','no-asset','starter','report','historical-controller'].includes(test);
    const plan={schema:'lean-module-shards-v1',kind:'compiler',version:tag,source:src,
      shards:{A:{members:['A']}},lanes:test==='empty'?[]:[['A']]};
    if(test==='large')plan.padding='a'.repeat(2*1024*1024);
    if(test==='wrong-source')plan.source=other;
    if(test==='wrong-kind')plan.kind='report';
    if(test==='wrong-schema')plan.schema='old';
    if(test==='bad-lanes')plan.lanes={};
    if(test==='bad-shards')plan.shards=[];
    const data=JSON.stringify(plan)+(test==='newline'?'\n':'');
    const asset={name:'compiler-plan-v2.json',id:17,state:'uploaded',size:Buffer.byteLength(data),digest:'sha256:'+sha(data)};
    if(['starter','occupied'].includes(test))asset.state='starter';
    if(test==='starter')asset.size=0;
    save('model',JSON.stringify({tag,test,other,
      release:{tag_name:tag,draft:false,prerelease:false,assets:test==='no-asset'?[]:[asset]},
      reference:{ref:'refs/tags/'+tag,object:{type:'commit',sha:test==='wrong-tag'?other:src}}}));
    save('saved',data);save('outputs','');save('ops','');
    fs.rmSync(p('module-plan.json'),{force:true});
    const env={...base,GH_TOKEN:'isolated-fake-token',MISE_AUTO_INSTALL:'false',INPUT_KIND:kind,
      LEAN_COMPILER_PLAN_REPLAY:'true',GITHUB_WORKFLOW_REF:repo+'/.github/workflows/'+
        (kind==='report'?'report':'cache')+'-release-publish.yml@refs/heads/dev'};
    if(test==='unprotected')env.GITHUB_REF_PROTECTED='false';
    if(test==='historical-controller')delete env.LEAN_COMPILER_PLAN_REPLAY;
    if(test==='dirty')save('Changed.lean','');
    if(test==='bad-width')env.LEAN_COMPILER_WORKERS='0';
    if(test==='bad-capacity')env.SHARD_MIB='2048';
    if(test==='withdrawn')fs.renameSync(binary,binary+'.withdrawn');
    const result=run([process.execPath,p(action)],env);
    if(test==='withdrawn')fs.renameSync(binary+'.withdrawn',binary);
    if(test==='moved-during-read')git('update-ref','HEAD',src,other);
    fs.rmSync(p('Changed.lean'),{force:true});
    const operations=fs.readFileSync(p('ops'),'utf8').trim().split('\n').filter(Boolean);
    const outputs=fs.readFileSync(p('outputs'),'utf8');
    assert.equal(result.status,hit||legacy?0:1,test+' '+result.stderr);
    assert.equal(operations.includes('fallback'),legacy,test+' '+result.stderr);
    assert.equal(fs.existsSync(p('module-plan.json')),hit||legacy,test);
    assert(!fs.existsSync(p('module-plan.json.partial')));
    assert.equal(outputs,hit?'matrix={"lane": []}\nhas_work='+String(!!plan.lanes.length)+'\n':'',test);
    if(hit){
      assert.deepEqual(JSON.parse(result.stdout),{shards:1,lanes:plan.lanes.length});
      assert.equal(fs.readFileSync(p('module-plan.json'),'utf8'),JSON.stringify(plan)+'\n');
    }
    if(legacy)assert.equal(fs.readFileSync(p('module-plan.json'),'utf8'),'legacy-'+kind+'\n');
    if(['report','historical-controller'].includes(test))assert.deepEqual(operations,['fallback']);
    if(['dirty','unprotected','withdrawn','bad-width','bad-capacity'].includes(test))assert.deepEqual(operations,[]);
    if(['dirty-during-read','moved-during-read','corrupt'].includes(test))assert(operations.includes('releases/assets/17'));
    if(test==='dirty'||test.includes('during-read'))assert.match(result.stderr,/compiler inputs differ/);
    results.push({test,kind,status:result.status,operations,outputs});
  }
  assert.equal(git('rev-parse','HEAD'),src);
  assert.equal(sha(fs.readFileSync(binary)),fingerprint);
  for(const f of ['Meta/module-plan','build/tools-releases','tools'])assert(!fs.existsSync(p(f)));
  fs.writeFileSync(path.join(temp,'accepted.json'),JSON.stringify({source:src,profile:selected.paths[profile],action:selected.paths[action],binary:fingerprint,results},null,2));
}finally{
  fs.rmSync(sandbox,{recursive:true,force:true});
}
