const fs=require('node:fs'), cp=require('node:child_process'), path=require('node:path');
const assert=require('node:assert/strict'), crypto=require('node:crypto');
const repo='the-omega-institute/trureturing';
const action='.github/actions/lean-cache-shards/run.mjs', profile='Meta/module-report-plan/mise.toml';
const sha=data=>crypto.createHash('sha256').update(data).digest('hex');
const candidate=path.resolve(process.argv[2]);
const selected={"sha":"da21d45e3f7b4a3e9d1aca768778f7926bb96c51","tag":"compiler-cache-v0.1.0-alpha.72.pr.383","files":{"trureturing-compiler-cache-linux-x86_64.tar.gz":"52c917fba0fc4435d09cbc1d0bddc39d0654ec4830c7716eaeeccb46297e6eb9","trureturing-compiler-cache-linux-aarch64.tar.gz":"ab30fa3bf19bf180193085ea5238bd91d6321c40bfe0f10ee3d086737f402b26","trureturing-compiler-cache-macos-aarch64.tar.gz":"cb4d6fefa68b1d4a34d4bc897943cbe8aa4c22ee8fcdad3ac95996bd4ea75a7a","SHA256SUMS":"a67054a04a2554d1c372c39c52994bd1c76fa06c856b796cbb6b49a6d677e7c1"},"base":"6187a42e9c9d75fb37dfdfa471f2a57d3d1e430a","records":{"linux-aarch64":{"binary":"cfd3aae1bd86e3425b5c817188564c8b85abe5834ba0d6e7f99bc2f7c9959cda"},"linux-x86_64":{"binary":"6691d7f927d4caf7967d44c85db1e8ffbf28e3a5c91b04863dcd09257e6f4af3"},"macos-aarch64":{"binary":"4460437ff990737af90850d5e08a3fb650967c529fe716206bb5a8f1e7436f99"}},"unchanged":{".github/actions/lean-cache-shards/action.yml":"862c4dc679e342d051d412918ecae1da29673fa02ab722d313e9a4444f9de25d",".github/actions/lean-cache-shards/package-lock.json":"c78ed370779dd790adb1aa5b7eb70d0aa899e1ccb746b08a08959553641ace07",".github/actions/lean-cache-shards/package.json":"2da20c0a5947f255d9b1860606c6e5049da9d5db5020a3d515fb28a2f9144636",".github/actions/lean-cache-shards/pin-source.py":"e9ca59cada3be4cb32e2c847cb04748210b96eaf287a223d0f47a41cf6a69cb8",".github/scripts/install-release-tools.sh":"f635ada7be451ecae335f918deb43075869f289fa137a3eee9067fe504cc6c62",".github/scripts/read-module-reports.py":"705b9575ba9a29269d1d5702d5e63f775abdccfcaece8e8aeb8eb8128ed845f8",".github/scripts/release-deployment.cjs":"74a20fadb8107f54deb5b5d2d115cf701b163fc3e29b5d9caf80891654691cfa"},"paths":{"Meta/module-report-plan/mise.toml":"70f9b59c3b388fd9b12106c794825bea5f4825fa1736d060315f737911de3146","Meta/FILEMAP.toml":"4c94e14fc14ef90aa36388e9642a6bd0c49a868f942f82b8381795b2e5575428",".github/workflows/ci-compiler-release-writer.yml":"0cbc2529920bc825341b76b9b55f08a7c8b5e776bd7dfdd15cdbc32adaee0327",".github/workflows/ci-lean-module-publication.yml":"12a42d3665f19e84d8718e4af43f902590de8941bba2add560140bae81f5316f",".github/actions/lean-publication-plan/action.yml":"7c07cc3b358760d132c0c24675c9a09262e9d85c4e3890f17442c0a88772e73c",".github/actions/lean-cache-shards/run.mjs":"1936a64fa67d4822c63f581cdca4136f76c58f25e4d849af15cd59bf25cbd914",".github/actions/lean-cache-shards/test-generation.mjs":"3d7eb4e12ba39ceed4487ee3ba3c5c64e1bbb4b5fcc5dc123717f05fd1ca0bde"}};
assert(!selected.local_debug_only, 'debug builds cannot qualify a release');
const temp=path.resolve(process.env.RUNNER_TEMP), sandbox=fs.mkdtempSync(path.join(temp,'module-report-plan-'));
const root=path.join(sandbox,'checkout');
const controller=path.join(root,'release-workflow'),config=path.join(controller,path.dirname(profile));
const p=f=>path.join(root,f),save=(f,data,opts)=>{fs.mkdirSync(path.dirname(p(f)),{recursive:true});fs.writeFileSync(p(f),data,opts)};
const mock=(name,fn)=>save('bin/'+name,'#!'+process.execPath+'\n('+String(fn)+')();\n',{mode:0o755});
const run=(argv,env)=>cp.spawnSync(argv[0],argv.slice(1),{encoding:'utf8',cwd:root,env,timeout:120000});

function fakeGithub(){
  const fs=require('node:fs'),a=require('node:assert/strict');
  const [cmd,arg,ep,...rest]=process.argv.slice(2);
  const {tag,source}=JSON.parse(fs.readFileSync('model'));
  const send=x=>process.stdout.write(JSON.stringify(x));
  const asset=(id,name,bytes)=>({id,name,state:'uploaded',size:bytes.length,digest:'sha256:'+require('node:crypto').createHash('sha256').update(bytes).digest('hex')});
  if(cmd==='release'){
    a.equal(arg,'upload');a.equal(ep,tag+'-report');
    a.deepEqual(rest.slice(0,2),['-R','the-omega-institute/trureturing']);
    a.equal(require('node:path').basename(rest[2]),'publication-layout.json');
    fs.writeFileSync('layout',fs.readFileSync(rest[2]),{flag:'wx'});
    fs.appendFileSync('writes','upload\n');
    return;
  }
  a.equal(cmd,'api');
  if(arg==='graphql')return send({data:{repository:{refs:{nodes:[],pageInfo:{hasNextPage:false}}}}});
  a.equal(arg,'--allow-escape-sequences');
  if(ep.includes('git/matching-refs/tags/'))return send([]);
  if(ep.includes('git/ref/tags/'))return send({ref:'refs/tags/'+ep.split('/').pop(),object:{type:'commit',sha:source}});
  const catalog={tag_name:tag,draft:false,prerelease:false,assets:[]};
  if(ep.endsWith('releases/tags/'+tag)){
    const item=asset(1,'index.json',fs.readFileSync('index'));
    item.label='verified-compiler-index';
    return send({...catalog,assets:[item]});
  }
  if(ep.endsWith('releases/tags/'+tag+'-report')){
    const assets=fs.existsSync('layout')?[asset(2,'publication-layout.json',fs.readFileSync('layout'))]:[];
    return send({...catalog,tag_name:tag+'-report',assets});
  }
  if(ep.endsWith('releases/assets/1'))return process.stdout.write(process.env.CASE==='corrupt'?'bad':fs.readFileSync('index'));
  if(ep.endsWith('releases/assets/2'))return process.stdout.write(fs.readFileSync('layout'));
  throw Error('Unexpected API '+ep);
}
function gitRead(){
  const args=process.argv.slice(2);
  if(args.includes('ls-remote'))return;
  const child=require('node:child_process').spawnSync(process.env.GIT_PROGRAM,args,{stdio:'inherit'});
  process.exit(child.status??1);
}
const results=[];
try{
  const base={
    HOME:root,PATH:p('bin')+':'+process.env.PATH,
    MISE_CEILING_PATHS:root,MISE_TRUSTED_CONFIG_PATHS:config,
    MISE_DATA_DIR:path.join(sandbox,'mise-data'),MISE_CACHE_DIR:path.join(sandbox,'mise-cache'),MISE_STATE_DIR:path.join(sandbox,'mise-state'),MISE_CONFIG_DIR:path.join(sandbox,'mise-config'),
    GITHUB_WORKSPACE:root,GITHUB_REPOSITORY:repo,GITHUB_REF:'refs/heads/dev',GITHUB_REF_PROTECTED:'true',
    GITHUB_OUTPUT:p('outputs'),STRATALINT_CACHE_WRITES:'true',INPUT_OPERATION:'module-plan',INPUT_KIND:'report',LEAN_REPORT_PLAN_CHECKOUT:'true',
    GIT_PROGRAM:cp.execFileSync('which',['git'],{encoding:'utf8'}).trim(),
    ELAN_HOME:process.env.ELAN_HOME||path.join(process.env.HOME,'.elan'),
    GITHUB_WORKFLOW_REF:repo+'/.github/workflows/report-release-publish.yml@refs/heads/dev',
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
      assert(bytes.includes('working_directory: release-workflow/Meta/module-report-plan'));
      assert(bytes.includes("LEAN_REPORT_PLAN_CHECKOUT: $"+ "{{ inputs.kind == 'report' }}"));
    }
    save(f===action?f:'release-workflow/'+f,bytes);
  }
  mock('gh',fakeGithub);mock('git',gitRead);
  mock('python3',()=>{require('node:fs').writeFileSync('python','unexpected');process.exit(1)});
  const git=(...args)=>cp.execFileSync(base.GIT_PROGRAM,args,{cwd:root,env:base,encoding:'utf8'}).trim();
  const install=run(['mise','-C',config,'install','http:trureturing-compiler-cache'],base);
  assert.equal(install.status,0,install.stderr);
  const which=run(['mise','-C',config,'which','--tool','http:trureturing-compiler-cache','trureturing-compiler-publication'],base);
  assert.equal(which.status,0,which.stderr);
  const binary=which.stdout.trim(),fingerprint=sha(fs.readFileSync(binary));
  assert(fs.realpathSync(binary).startsWith(fs.realpathSync(base.MISE_DATA_DIR)+'/'));
  const platform=process.platform==='darwin'?'macos-aarch64':process.arch==='arm64'?'linux-aarch64':'linux-x86_64';
  assert.equal(fingerprint,selected.records[platform].binary);

  git('init','-q');
  for(const [dir,name] of [['Reg','reg'],['tools/lean-inspector-interface','leanInspectorInterface'],['tools/lean-inspector-reg','regInspector']]){
    save(dir+'/lakefile.toml',"name='"+name+"'\nbuildDir='"+(dir==='Reg'?'../':'../../')+".lake/build/"+name+"'\n");
  }
  for(const d of ['D5','src','Meta'])fs.mkdirSync(p(d));
  const rev='1'.repeat(40);
  save('lake-manifest.json',JSON.stringify({packages:[{name:'mathlib',rev,inputRev:'v4.35.0'}]}));
  save('lakefile.toml',"name='trureturing'\n");
  save('lean-toolchain','leanprover/lean4:v4.35.0\n');
  save('Trureturing.lean','');
  const env={...base,GH_TOKEN:'isolated-fake-token',MISE_AUTO_INSTALL:'false'};
  const parser=run(['lean','--version'],env);
  assert.equal(parser.status,0,parser.stderr);
  assert.match(parser.stdout,/4\.35\.0/);
  git('add','--','Reg','tools','Trureturing.lean','lake-manifest.json','lakefile.toml','lean-toolchain');
  for(const pending of [false,true]){
    if(pending){
      const empty={include:[],exclude:[]};
      save('lean-report-inputs.json',JSON.stringify({
        schema_version:1,config_inputs:empty,inspector_sources:empty,
        report_modules:{include:[{pattern:'Trureturing.lean',optional:false}],exclude:[]},
        producer_scopes:{'scribe-content':empty,'lean-report':{include:[
          {pattern:'lean-report-inputs.json',optional:false},
          {pattern:'tools/scripts/report/lean-report-selection.py',optional:false}],exclude:[]}}}));
      git('add','--','lean-report-inputs.json');
    }
    const source=git('commit-tree',git('write-tree'),'-m','source'),tag='lean-modules-'+source;
    git('update-ref','HEAD',source);
    const keys=run([binary,'compiler-source-keys'],env);
    assert.equal(keys.status,0,keys.stderr);
    const key=JSON.parse(keys.stdout).targets.Trureturing.key;
    const index={schema:'lean-module-shards-v1',kind:'compiler',source,version:tag,mathlib:rev,
      targets:{Trureturing:{shard:'A',key}},shards:{A:{key:'k',members:['Trureturing']}}};
    save('index',JSON.stringify(index));save('model',JSON.stringify({source,tag}));save('writes','');
    fs.rmSync(p('layout'),{force:true});
    const n=Number(pending);
    for(const test of ['unprotected','invalid-capacity','dirty','corrupt','withdrawn','interrupted','recovered','retry']){
      const ok=['recovered','retry'].includes(test);
      save('outputs','');
      const runEnv={...env,CASE:test};
      if(test==='unprotected')runEnv.GITHUB_REF_PROTECTED='false';
      if(test==='invalid-capacity')runEnv.SHARD_MIB='2048';
      if(test==='dirty')save('Trureturing.lean','-- changed\n');
      if(test==='withdrawn')fs.renameSync(binary,binary+'.withdrawn');
      if(test==='interrupted')fs.mkdirSync(p('module-plan.json'));
      const r=run([process.execPath,p(action)],runEnv);
      if(test==='withdrawn')fs.renameSync(binary+'.withdrawn',binary);
      if(test==='dirty')save('Trureturing.lean','');
      if(test==='interrupted')fs.rmdirSync(p('module-plan.json'));
      const outputs=fs.readFileSync(p('outputs'),'utf8');
      const writes=fs.readFileSync(p('writes'),'utf8');
      assert.equal(r.status,ok?0:1,test+' '+r.stderr);
      assert.equal(fs.existsSync(p('module-plan.json')),ok,test+' '+r.stderr);
      assert.equal(writes,(ok||test==='interrupted')?'upload\n':'',test+' '+r.stderr);
      assert.equal(outputs,ok?'matrix={"lane": '+(pending?'[0]':'[]')+'}\nhas_work='+pending+'\n':'');
      assert(!fs.readdirSync(root).some(x=>x.endsWith('.partial')));
      assert(!fs.existsSync(p('python')));
      if(ok){
        const body=fs.readFileSync(p('module-plan.json'),'utf8');
        assert(body.endsWith('\n')&&!body.endsWith('\n\n'));
        const plan=JSON.parse(body);
        assert.deepEqual(JSON.parse(r.stdout),{lanes:n,shards:n});
        assert.equal(plan.source,source);assert.equal(plan.kind,'report');
        assert.equal(plan.compiler_version,tag);
        assert.deepEqual(plan.lanes,pending?[['A']]:[]);
        assert.equal(plan.capacity,268435456);
        if(pending){assert.equal(plan.targets.Trureturing.compiler_input,key);assert.equal(plan.shards.A.key,'k-report');}
        const layout=JSON.parse(fs.readFileSync(p('layout')));
        assert.equal(layout.version,tag+'-report');
        assert.deepEqual(layout.groups,pending?{A:['Trureturing']}:{});
        if(test==='retry')assert.equal(body,fs.readFileSync(p('previous'),'utf8'));
        save('previous',body);
        fs.unlinkSync(p('module-plan.json'));
      }
      results.push({test,pending,status:r.status,writes,outputs});
    }
  }
  assert.equal(sha(fs.readFileSync(binary)),fingerprint);
  fs.writeFileSync(path.join(temp,'accepted.json'),JSON.stringify({profile:selected.paths[profile],action:selected.paths[action],binary:fingerprint,results},null,2));
}finally{
  fs.rmSync(sandbox,{recursive:true,force:true});
}
