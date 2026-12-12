const fs=require('node:fs');
const cp=require('node:child_process');
const path=require('node:path');
const crypto=require('node:crypto');
const assert=require('node:assert/strict');
const here=process.env.RUNNER_TEMP;
const source=fs.mkdtempSync(path.join(here,'lean-promote-run-'));
const control=path.join(source,'release-workflow');
const action='.github/actions/lean-cache-shards/run.mjs';
const profile='Meta/module-promotion';
const file='Meta/module-promotion/mise.toml';
const candidate=path.resolve(process.argv[2]||'lean-promotion-host-43701');
const sha=content=>crypto.createHash('sha256').update(content).digest('hex');
const results=[];
const record=(name,data,options)=>fs.writeFileSync(path.join(source,name),data,options);
const run=(args,env)=>cp.spawnSync(args[0],args.slice(1),{encoding:'utf8',env,cwd:source});
try {
  for(const f of [action,file]){
    fs.mkdirSync(path.dirname(path.join(control,f)),{recursive:true});
    fs.copyFileSync(path.join(candidate,f),path.join(control,f));
  }
  const config=path.join(control,profile);
  const bin=path.join(source,'stub');
  fs.mkdirSync(bin);
  const base={
    HOME:source, PATH:bin+':'+process.env.PATH,
    MISE_CEILING_PATHS:source,MISE_TRUSTED_CONFIG_PATHS:config,
    MISE_DATA_DIR:path.join(source,'mise-data'),MISE_CONFIG_DIR:path.join(source,'mise-config'),
    MISE_STATE_DIR:path.join(source,'mise-state'),MISE_CACHE_DIR:path.join(source,'mise-cache'),
    GITHUB_WORKSPACE:source,GITHUB_REPOSITORY:'the-omega-institute/trureturing',
    GITHUB_REF:'refs/heads/dev',GITHUB_REF_PROTECTED:'true',STRATALINT_CACHE_WRITES:'true',
    GITHUB_EVENT_NAME:'workflow_dispatch',RUNNER_TEMP:source,INPUT_OPERATION:'module-promote',
    GITHUB_STEP_SUMMARY:path.join(source,'summary'),GH_TOKEN:'isolated-test-double'
  };
  const install=run(['mise','-C',config,'install','http:trureturing-compiler-cache'],{...base,GH_TOKEN:''});
  assert.equal(install.status,0,install.stderr);
  const which=run(['mise','-C',config,'which','--tool','http:trureturing-compiler-cache','trureturing-compiler-publication'],base);
  assert.equal(which.status,0,which.stderr);
  const binary=which.stdout.trim();
  assert(binary.startsWith(base.MISE_DATA_DIR+'/'));
  const fingerprint=sha(fs.readFileSync(binary));
  const release={"records":{"linux-x86_64":{"job":"https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/48988769532/job/150678240014","zip":"sha256:5df831b1f8a459dd496781aeaf2c5509c222e5b413a68fcbd197fd841e3545a6","artifact":16623430076,"binary":"3daa130bdb775c10426a194e0ae2c93ce090e17933d263a31d3383e8bbcbce0d"},"linux-aarch64":{"job":"https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/48988769532/job/150678240112","zip":"sha256:edf951fb872f0ed8d9a417fa7d737271a6e590751235826b3fedab41667a483e","artifact":16622986622,"binary":"73419371a64bbfab18e052e902f9a69361655b136094e844684b7e8d3cb2454e"},"macos-aarch64":{"job":"https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/48988769532/job/150678239699","zip":"sha256:f743e503fbaa16a607530b75b11d11e74d625ca373e2899ed9a8d2a0dac5d829","artifact":16623070783,"binary":"3a8f2fa1a7cf1b7bb78ef97ce038f256b91a47adccf57a01a148bc743b3d76a9"}}};
  assert.equal(fingerprint,release.records[process.platform==='darwin'?'macos-aarch64':'linux-aarch64'].binary);
  const commit='a'.repeat(40),rev='c'.repeat(40);
  record('lake-manifest.json',JSON.stringify({packages:[{name:'mathlib',rev,inputRev:'v4.35.0'}]}));
  record('stub/git','#!/bin/sh\n[ "$3" = ls-remote ] || exit 91\n',{mode:0o755});
  record('stub/gh',`#!/usr/bin/env node
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const [verb,...args]=process.argv.slice(2);
const env=process.env;
const write=msg=>fs.appendFileSync('operations',msg+'\\n');
const model=JSON.parse(fs.readFileSync('model'));
const send=x=>process.stdout.write(JSON.stringify(x));
if (verb==='release'){
  assert.deepEqual(args.slice(0,4),['upload',env.INPUT_VERSION,'-R',env.GITHUB_REPOSITORY]);
  assert.deepEqual(fs.readFileSync(args[4]),fs.readFileSync('index'));
  write('upload');
}else{
  assert.equal(verb,'api');
  const endpoint=args[1];
  const patch=args.includes('PATCH');
  if(endpoint.includes('git/ref/tags/')) send(model.reference);
  else if(endpoint.includes('releases/tags/')) {
    if(fs.readFileSync('operations','utf8').includes('upload'))model.release.assets.push(model.final);
    send(model.release);
  } else if(endpoint.endsWith('/releases/1')&&patch){
    const title=args.find(x=>x.startsWith('name=')).slice(5);
    const body=args.find(x=>x.startsWith('body=')).slice(5);
    assert(title.includes('mathlib v4.35.0')&&body.includes(env.INPUT_VERSION));
    write('page');
    send({...model.release,name:title,body});
  } else if(endpoint.endsWith('/assets/3')&&patch){
    const label=args.find(x=>x.startsWith('label=')).slice(6);
    assert.equal(label,'verified-'+env.INPUT_KIND+'-index');
    write('verified');
    send({...model.final,label});
  } else if(endpoint.endsWith('/assets/2')||endpoint.endsWith('/assets/3')){
    process.stdout.write(fs.readFileSync('index'));
  } else throw Error(endpoint);
}
`,{mode:0o755});
  for(const kind of ['compiler','report']){
    const compiler='lean-modules-'+commit;
    const tag=compiler+(kind==='compiler'?'':'-report');
    const index=JSON.stringify({schema:'lean-module-shards-v1',source:commit,mathlib:rev,targets:{},shards:{},kind,version:tag,compiler_version:compiler});
    const asset={name:'candidate-index.json',id:2,state:'uploaded',size:index.length,digest:'sha256:'+sha(index)};
    record('index',index);
    record('model',JSON.stringify({reference:{ref:'refs/tags/'+tag,object:{type:'commit',sha:commit}},
      release:{id:1,tag_name:tag,draft:false,prerelease:false,assets:[asset]},
      final:{...asset,id:3,name:'index.json'}}));
    const digest='LEAN_'+kind.toUpperCase()+'_VERIFIED_INDEX_SHA256';
    const env={...base,INPUT_KIND:kind,INPUT_VERSION:tag,[digest]:sha(index),
      GITHUB_WORKFLOW_REF:base.GITHUB_REPOSITORY+'/.github/workflows/'+(kind==='compiler'?'cache':'report')+'-release-publish.yml@refs/heads/dev'};
    for(const test of ['normal','unprotected','digest','withdrawn','restored']){
      record('operations','');record('summary','');
      const ok=['normal','restored'].includes(test);
      if(test==='withdrawn') fs.renameSync(binary,binary+'.withdrawn');
      const response=run([process.execPath,path.join(control,action)],{...env,MISE_AUTO_INSTALL:'false',
        ...(test==='digest'?{[digest]:'0'.repeat(64)}:test==='unprotected'?{GITHUB_REF_PROTECTED:'false'}:{})});
      if(test==='withdrawn') fs.renameSync(binary+'.withdrawn',binary);
      assert.equal(response.status,ok?0:1,response.stderr);
      const writes=fs.readFileSync(path.join(source,'operations'),'utf8').trim();
      assert.equal(writes,ok?'page\nupload\nverified':'');
      if(ok) assert.deepEqual(JSON.parse(response.stdout.split('\n')[0]),{version:tag,status:'published'});
      const summary=fs.readFileSync(base.GITHUB_STEP_SUMMARY,'utf8');
      assert.equal(summary.includes('100%'),ok&&kind==='compiler');
      results.push({kind,test,status:response.status,writes,summary});
    }
  }
  for(const root of [source,control])for(const file of ['tools','Meta/tools-release.json','build/tools-releases'])
    assert(!fs.existsSync(path.join(root,file)));
  fs.writeFileSync(path.join(here,'accepted.json'),JSON.stringify({action:sha(fs.readFileSync(path.join(control,action))),profile:sha(fs.readFileSync(path.join(control,file))),binary:fingerprint,results},null,2));
}finally{
  fs.rmSync(source,{recursive:true,force:true});
}
