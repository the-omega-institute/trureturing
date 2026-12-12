const fs=require('node:fs'), cp=require('node:child_process'), path=require('node:path');
const assert=require('node:assert/strict'), crypto=require('node:crypto');
const repo='the-omega-institute/trureturing';
const action='.github/actions/lean-cache-shards/run.mjs', profile='Meta/module-stage/mise.toml';
const sha=data=>crypto.createHash('sha256').update(data).digest('hex');
const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
const wire=x=>JSON.stringify(sorted(x));
const candidate=path.resolve(process.argv[2]);
const selected={"sha":"9e0b4f33b95583dc05dc4871a33267b11b6c38ec","tag":"compiler-cache-v0.1.0-alpha.54.pr.347","files":{"trureturing-compiler-cache-linux-x86_64.tar.gz":"6d1d246600da80161b9536a946ddfd564a845ffed9513460ab6ea929fe82d7a8","trureturing-compiler-cache-linux-aarch64.tar.gz":"3d358738d28684e95cc1f05089e9305fc8cccb4cae698e1118477e2bf3b64bd3","trureturing-compiler-cache-macos-aarch64.tar.gz":"3b5557a1a224567ed7bf5bbef5fc825f4b4260662b9c4adb904a24069badb089","SHA256SUMS":"8dd1463b4ebd1db6c58dfdcef191bba15d473b82553135a2329cfd16a0809c41"},"base":"8c9f5ba070e854d00f60f5d3defff5904a1e575b","records":{"linux-aarch64":{"binary":"48ae480f735d9049222c6db938d5009e22b08752e65fd16b33ec77713a23912e"},"linux-x86_64":{"binary":"f96fed8095a762c5bbd67ad9ead60b2169c5d64f66438bdae2824ac1e2e3b8d1"},"macos-aarch64":{"binary":"d43dedf403a9c5f3a9fa92e1bd68df5b2061cc6db62bee07537545c475d77ca3"}},"unchanged":{".github/actions/lean-cache-shards/action.yml":"862c4dc679e342d051d412918ecae1da29673fa02ab722d313e9a4444f9de25d",".github/actions/lean-cache-shards/package-lock.json":"c78ed370779dd790adb1aa5b7eb70d0aa899e1ccb746b08a08959553641ace07",".github/actions/lean-cache-shards/package.json":"2da20c0a5947f255d9b1860606c6e5049da9d5db5020a3d515fb28a2f9144636"},"paths":{".github/workflows/ci-lean-module-publication.yml":"b5c856a9a4829cbdb5fbb2e90c1a2af5ae2ca6d4a966541290ddb32852b3a475",".github/actions/lean-cache-shards/run.mjs":"99ae28550b313ed20da05eefc09f948fb5a8995b1c07477250430f14113e09cf",".github/actions/lean-cache-shards/test-generation.mjs":"74c78c5dc5764445781adc429a43d962537b2dbd7df97cdfefecbc26b203dad5","Meta/module-stage/mise.toml":"89067e102d80fff73106b7f9fb99ac2abf40ae26e10d2dc25833b5658af9a19e","Meta/FILEMAP.toml":"68f8a65d489387323b7c021f4c76b05aa82970ebb2754ac7648837e90e7b170d"}};
const coherent=process.argv[4]!=='ordinary-only';
const temp=path.resolve(process.env.RUNNER_TEMP), root=fs.mkdtempSync(path.join(temp,'module-stage-'));
const controller=path.join(root,'release-workflow'),config=path.join(controller,path.dirname(profile));
const p=f=>path.join(root,f),save=(f,data,opts)=>{fs.mkdirSync(path.dirname(p(f)),{recursive:true});fs.writeFileSync(p(f),data,opts)};
const mock=(name,fn)=>save('bin/'+name,'#!'+process.execPath+'\n('+String(fn)+')();\n',{mode:0o755});
const run=(argv,env)=>cp.spawnSync(argv[0],argv.slice(1),{encoding:'utf8',cwd:root,env,timeout:120000});
const src='a'.repeat(40);
const model=()=>JSON.parse(fs.readFileSync(p('model')));
const output=()=>fs.readFileSync(p('ops'),'utf8').trim().split('\n').filter(Boolean);
function fakeGithub(){
  const fs=require('node:fs'),a=require('node:assert/strict');
  const m=JSON.parse(fs.readFileSync('model'));
  const [cmd,...args]=process.argv.slice(2), ep=args[1];
  const send=x=>process.stdout.write(JSON.stringify(x));
  const mark=x=>fs.appendFileSync('ops',x+'\n');
  if(cmd==='release'){
    a.deepEqual(args.slice(0,4),['upload',m.tag,'-R','the-omega-institute/trureturing']);
    a.equal(require('node:path').basename(args[4]),'candidate-index.json');
    a.deepEqual(fs.readFileSync(args[4]),fs.readFileSync('expected'));
    mark('upload');
    return;
  }
  a.equal(cmd,'api');
  if(ep.includes('actions/caches?')){
    a.equal(args[0],'--include');a(ep.includes('key=lean-compiler-unit-v1-'));
    mark('inventory');
    process.stdout.write('HTTP/2 200 OK\r\n\r\n');
    send({actions_caches:m.rows.map(x=>({key:'lean-compiler-unit-v1-'+x.id+'-'+x.sha256+'-'+x.bytes,version:'unit-v1',ref:'refs/heads/dev'}))});
  }else if(ep.includes('git/matching-refs/tags/'))send([]);
  else if(ep.includes('git/ref/tags/'))send(m.reference);
  else if(ep.includes('releases/tags/')){
    if(m.retry||fs.readFileSync('ops','utf8').includes('upload'))m.release.assets.push(m.staged);
    send(m.release);
  }else if(ep.endsWith('/releases/assets/11')){
    mark('readback');
    process.stdout.write(m.corrupt?'different':fs.readFileSync('expected'));
  }else throw Error(JSON.stringify(args));
}
function fakeGit(){
  const a=require('node:assert/strict');
  a.deepEqual(process.argv.slice(2),['rev-parse','HEAD']);
  process.stdout.write(process.env.TEST_HEAD+'\n');
}
function fakeCache(){
  const fs=require('node:fs'),a=require('node:assert/strict');
  exports.restoreCache=async ([file],key,_,options)=>{
    if(options?.lookupOnly)return undefined;
    fs.copyFileSync('expected',file);return key;
  };
  exports.saveCache=async ([file],key)=>{
    const m=JSON.parse(fs.readFileSync('model'));
    a.equal(key,m.tag.replace('lean-modules-','lean-module-index-'));
    a(file.includes(m.digest));
    a.deepEqual(fs.readFileSync(file),fs.readFileSync('expected'));
    fs.appendFileSync('ops','cache\n');
    return 1;
  };
}
const results=[];
try{
  const base={
    HOME:root,PATH:p('bin')+':'+process.env.PATH,
    MISE_CEILING_PATHS:root,MISE_TRUSTED_CONFIG_PATHS:config,
    MISE_DATA_DIR:p('mise-data'),MISE_CACHE_DIR:p('mise-cache'),MISE_STATE_DIR:p('mise-state'),MISE_CONFIG_DIR:p('mise-config'),
    GITHUB_WORKSPACE:root,GITHUB_REPOSITORY:repo,GITHUB_REF:'refs/heads/dev',GITHUB_REF_PROTECTED:'true',
    GITHUB_OUTPUT:p('outputs'),STRATALINT_CACHE_WRITES:'true',INPUT_OPERATION:'module-stage',TEST_HEAD:src,
    RUNNER_TEMP:root,GITHUB_EVENT_NAME:'workflow_dispatch'
  };
  for(const f of [action,profile]){
    const data=fs.readFileSync(path.join(candidate,f));
    assert.equal(sha(data),selected.paths[f]);save('release-workflow/'+f,data);
  }
  const sdk=crypto.createHash('sha256').update([process.version,process.platform,process.arch].join('/'));
  for(const name of ['package.json','package-lock.json']){
    const data=fs.readFileSync(path.join(candidate,path.dirname(action),name));
    sdk.update('\0').update(data);save(path.join(path.dirname(action),name),data);
  }
  save(action,fs.readFileSync(path.join(candidate,action)));
  const dir='lean-actions-sdk/'+sdk.digest('hex')+'/node_modules/@actions/';
  save(dir+'cache/package.json','{}');
  save(dir+'cache/lib/cache.js',String(fakeCache).slice(String(fakeCache).indexOf('{')+1,-1));
  save(dir+'cache/lib/internal/cacheUtils.js',"exports.getCompressionMethod=async()=>'';exports.getCacheVersion=()=> 'unit-v1';");
  save(dir+'core/index.js','exports.warning=()=>{};');
  mock('gh',fakeGithub);mock('git',fakeGit);
  mock('npm',()=>{throw Error('unexpected SDK install')});
  const install=run(['mise','-C',config,'install','http:trureturing-compiler-cache'],base);
  assert.equal(install.status,0,install.stderr);
  const which=run(['mise','-C',config,'which','--tool','http:trureturing-compiler-cache','trureturing-compiler-publication'],base);
  assert.equal(which.status,0,which.stderr);
  const binary=which.stdout.trim(),fingerprint=sha(fs.readFileSync(binary));
  assert(fs.realpathSync(binary).startsWith(fs.realpathSync(base.MISE_DATA_DIR)+'/'));
  assert.equal(fingerprint,selected.records[process.platform==='darwin'?'macos-aarch64':'linux-aarch64'].binary);
  for(const kind of ['compiler','report']){
    const report=kind==='report', compiler='lean-modules-'+src,tag=compiler+(report?'-report':'');
    const schema='lean-module-shards-v1',group=sha(wire([[schema,kind],'mathlib',[['A','key']]]));
    const cases=['normal','retry','unprotected','wrong-source','corrupt','withdrawn','restored'];
    if(!report&&coherent)cases.push('dag','stale');
    for(const test of cases){
      const dag=test==='dag'||test==='stale',retry=test==='retry',corrupt=test==='corrupt';
      const ok=['normal','retry','restored','dag'].includes(test);
      const index={schema,source:src,version:tag,kind,mathlib:'mathlib',targets:{A:{key:'key',shard:'one'}},
        shards:{one:{members:['A'],key:'abc',asset:'a.tar.gz',fingerprint:group,version:tag,bytes:31,sha256:'b'.repeat(64)}}};
      if(report)index.compiler_version=compiler;
      const plan={...structuredClone(index),source_only:true,inherited:{}};
      for(const key of ['bytes','sha256','version'])delete plan.shards.one[key];
      const rows=[];
      if(dag){
        const parent='f'.repeat(64),unit='1'.repeat(64),input='2'.repeat(64),choice='3'.repeat(64);
        const id=sha(wire(['lean-compiler-checkpoint-v3',unit,[[parent,parent,input]]]));
        rows.push({id,sha256:choice,bytes:44},{id:parent,sha256:test==='stale'?'4'.repeat(64):input,bytes:55});
        plan.compiler_dag={coherent:true,units:{[parent]:{deps:[],members:['Base']},[unit]:{deps:[parent],members:['A'],context:true}},seeds:{owners:{},rows:{}}};
        const assembly=sha(wire([group,[['A',choice]]]));
        index.shards.one.assembly=assembly;
        index.shards.one.asset='compiler-shard-'+sha(wire(['abc',assembly]))+'.tar.gz';
        index.compiler_imports_verified=1;
      }
      const data=wire(index),digest=sha(data);
      const shard={id:7,name:index.shards.one.asset,label:group,state:'uploaded',size:31,digest:'sha256:'+index.shards.one.sha256};
      save('model',JSON.stringify({tag,retry,corrupt,digest,rows,
        release:{tag_name:tag,id:10,assets:[shard],draft:false,prerelease:false},
        reference:{ref:'refs/tags/'+tag,object:{type:'commit',sha:src}},
        staged:{name:'candidate-index.json',id:11,state:'uploaded',size:data.length,digest:'sha256:'+digest}}));
      save('expected',data);save('module-plan.json',wire(plan));save('outputs','');save('ops','');
      fs.rmSync(p('module-index.json'),{force:true});
      const env={...base,GH_TOKEN:'isolated-fake-token',MISE_AUTO_INSTALL:'false',INPUT_KIND:kind,
        GITHUB_WORKFLOW_REF:repo+'/.github/workflows/'+(report?'report':'cache')+'-release-publish.yml@refs/heads/dev'};
      if(test==='wrong-source')env.TEST_HEAD='d'.repeat(40);
      if(test==='unprotected')env.GITHUB_REF_PROTECTED='false';
      if(test==='withdrawn')fs.renameSync(binary,binary+'.withdrawn');
      const result=run([process.execPath,path.join(controller,action)],env);
      if(test==='withdrawn')fs.renameSync(binary+'.withdrawn',binary);
      const operations=output(),outputs=fs.readFileSync(p('outputs'),'utf8');
      assert.equal(result.status,ok?0:1,kind+' '+test+' '+result.stderr);
      assert.equal(fs.existsSync(p('module-index.json')),ok);
      if(ok)assert.equal(fs.readFileSync(p('module-index.json'),'utf8'),data);
      assert.equal(outputs,ok?((retry?'candidate_sha256='+digest+'\n':'')+(report?'report_sha256='+digest+'\n':'')):'');
      assert.equal(operations.includes('cache'),ok,test+' '+result.stderr);
      assert.equal(operations.includes('upload'),(ok&&!retry)||corrupt,JSON.stringify(operations));
      assert.equal(operations.includes('inventory'),dag,test+' '+result.stderr);
      if(ok)assert(operations.includes('readback'));
      results.push({kind,test,status:result.status,operations,outputs,digest:ok?digest:null});
    }
  }
  for(const d of [root,controller])for(const f of ['tools','Meta/tools-release.json','build/tools-releases'])assert(!fs.existsSync(path.join(d,f)));
  fs.writeFileSync(path.join(temp,'accepted.json'),JSON.stringify({profile:selected.paths[profile],action:selected.paths[action],binary:fingerprint,results},null,2));
}finally{
  fs.rmSync(root,{recursive:true,force:true});
}
