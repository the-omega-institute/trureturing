const fs=require('node:fs'), cp=require('node:child_process'), path=require('node:path');
const assert=require('node:assert/strict'), crypto=require('node:crypto');
const repo='the-omega-institute/trureturing';
const action='.github/actions/lean-cache-shards/run.mjs', profile='Meta/module-plan/mise.toml';
const sha=data=>crypto.createHash('sha256').update(data).digest('hex');
const candidate=path.resolve(process.argv[2]);
const selected={"base":"c998a62907f7bca5ffa83b5e075cca91919fc3b6","rollback_sha":"e78b104dce40ae39a67743fae088193fd9656802","paths":{"Meta/module-plan/mise.toml":"c916a961407738267e7c19a685d6d9c3d1ff8b7a8de3f886f1e57ddb0120a0bd","Meta/module-report-plan/mise.toml":"70f9b59c3b388fd9b12106c794825bea5f4825fa1736d060315f737911de3146",".github/actions/lean-cache-shards/run.mjs":"0612843f780fa54811632c0afc04d9a4ee3a6020839bdd1cf32711198e84438a",".github/actions/lean-publication-plan/action.yml":"d5e34c4c632f5e7fad5167597d12a49a68134a55f053146293b2190de5a47301",".github/workflows/ci-compiler-release-writer.yml":"0cbc2529920bc825341b76b9b55f08a7c8b5e776bd7dfdd15cdbc32adaee0327",".github/workflows/ci-lean-module-publication.yml":"12a42d3665f19e84d8718e4af43f902590de8941bba2add560140bae81f5316f","Meta/analysis-toolchain/mise.toml":"26e68646f3cef73120d220ca69ce2727cad979287881d039d1964a7d8cb06348","lean-toolchain":"ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c"},"components":{"initial":{"profile":"c916a961407738267e7c19a685d6d9c3d1ff8b7a8de3f886f1e57ddb0120a0bd","source":"b136be257768d8c3f038ec53121390fffcb08eaf","release":"compiler-cache-v0.1.0-alpha.87.pr.417","binaries":{"linux-aarch64":"ce5e08d0058cdfbcacd2eb29fdd305c33a3622532008939bda045c4af459dbac","macos-aarch64":"557d18cdda58262b722757718903651ccad7cb31eba7d02636628073157427f0"}},"rollback":{"profile":"948257f50e1bfa6f9d70d2d60e68e3085a4cc35b3ead409a171e5cc2319cfac1","source":"b7e20a146b838e2d07c5a7aa9d588882e58a0e4c","release":"compiler-cache-v0.1.0-alpha.80.pr.403","binaries":{"linux-aarch64":"acb49b0982708b5e5fdf360180bddfe1345c60a8d5102bd45dc0593e8eacd83f","macos-aarch64":"13436e2a459c6e2f6b4355926392ebe7c205c3ddb78931c677afbb38700104ef"}},"report":{"profile":"70f9b59c3b388fd9b12106c794825bea5f4825fa1736d060315f737911de3146","source":"da21d45e3f7b4a3e9d1aca768778f7926bb96c51","release":"compiler-cache-v0.1.0-alpha.72.pr.383","binaries":{"linux-aarch64":"cfd3aae1bd86e3425b5c817188564c8b85abe5834ba0d6e7f99bc2f7c9959cda","macos-aarch64":"4460437ff990737af90850d5e08a3fb650967c529fe716206bb5a8f1e7436f99"}}},"rollback":"# Source b7e20a146b838e2d07c5a7aa9d588882e58a0e4c\n[tools.\"http:trureturing-compiler-cache\"]\nversion = \"0.1.0-alpha.80.pr.403\"\nstrip_components = 1\nbin_path = \"bin\"\n\n[tools.\"http:trureturing-compiler-cache\".platforms.macos-arm64]\nurl = \"https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiler-cache-v0.1.0-alpha.80.pr.403/trureturing-compiler-cache-macos-aarch64.tar.gz\"\nchecksum = \"sha256:c1a3686071eb3c5389e667a07ae20e0fcee2fef4f92c7a338652de9853c9690d\"\n\n[tools.\"http:trureturing-compiler-cache\".platforms.linux-x64]\nurl = \"https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiler-cache-v0.1.0-alpha.80.pr.403/trureturing-compiler-cache-linux-x86_64.tar.gz\"\nchecksum = \"sha256:0076043b7fc98113ce51dc5594077df853519e485d66fac3ab54995464d56748\"\n\n[tools.\"http:trureturing-compiler-cache\".platforms.linux-arm64]\nurl = \"https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiler-cache-v0.1.0-alpha.80.pr.403/trureturing-compiler-cache-linux-aarch64.tar.gz\"\nchecksum = \"sha256:478df1c85d2cf8d7d86a801a8cd02c10231757d98c2bf73c24064fb8e8ba9f3b\"\n"};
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
const report='Meta/module-report-plan/mise.toml';
const reportConfig=path.join(controller,path.dirname(report));
const phases=[];
try{
  const base={
    HOME:root,PATH:p('bin')+':'+process.env.PATH,
    MISE_CEILING_PATHS:root,MISE_TRUSTED_CONFIG_PATHS:config+':'+reportConfig,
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
  for(const f of [action,profile,report,pin,...consumers]){
    const bytes=fs.readFileSync(path.join(candidate,f));
    assert.equal(sha(bytes),selected.paths[f]);
    if(consumers.includes(f)){
      const sparse=bytes.toString().split('\n  plan:\n')[1].split('ref: $'+'{{ github.workflow_sha }}')[1].split('      - id: plan')[0];
      assert(sparse.includes('path: release-workflow'));
      assert(sparse.includes('/'+profile+'\n'));assert(sparse.includes('/'+report+'\n'));
    }
    if(f===pin){
      assert(bytes.includes('working_directory: release-workflow/Meta/module-plan'));
      assert(bytes.includes('working_directory: release-workflow/Meta/module-report-plan'));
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
  const platform=process.platform==='darwin'?'macos-aarch64':'linux-aarch64';
  const install=(dir,component)=>{
    const result=run(['mise','-C',dir,'install','http:trureturing-compiler-cache'],base);
    assert.equal(result.status,0,result.stderr);
    const which=run(['mise','-C',dir,'which','--tool','http:trureturing-compiler-cache','trureturing-compiler-publication'],base);
    assert.equal(which.status,0,which.stderr);
    const file=which.stdout.trim();
    assert(fs.realpathSync(file).startsWith(fs.realpathSync(base.MISE_DATA_DIR)+'/'));
    assert.equal(sha(fs.readFileSync(file)),component.binaries[platform]);
    return file;
  };
  const reportBin=install(reportConfig,selected.components.report);
  for(const phase of ['initial','rollback','restored']){
    const version=selected.components[phase==='restored'?'initial':phase];
    save('release-workflow/'+profile,phase==='rollback'?selected.rollback:fs.readFileSync(path.join(candidate,profile)));
    assert.equal(sha(fs.readFileSync(path.join(controller,profile))),version.profile);
    const binary=install(config,version);
    const fingerprint=sha(fs.readFileSync(binary));
    const begin=results.length;
  for(const test of ['work','empty','newline','large','absent','no-asset','starter','occupied',
      'unavailable','corrupt','wrong-source','wrong-tag','wrong-kind','wrong-schema','bad-lanes','bad-shards',
      'unprotected','dirty','dirty-during-read','moved-during-read','bad-width','bad-capacity',
      'report','withdrawn','restored']){
    const kind=test==='report'?'report':'compiler';
    const hit=['work','empty','newline','large','restored'].includes(test);
    const legacy=['absent','no-asset','starter','report'].includes(test);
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
    if(['report'].includes(test))assert.deepEqual(operations,['fallback']);
    if(['dirty','unprotected','withdrawn','bad-width','bad-capacity'].includes(test))assert.deepEqual(operations,[]);
    if(['dirty-during-read','moved-during-read','corrupt'].includes(test))assert(operations.includes('releases/assets/17'));
    if(test==='dirty'||test.includes('during-read'))assert.match(result.stderr,/compiler inputs differ/);
    results.push({phase,test,kind,status:result.status,operations,outputs});
  }
  assert.equal(git('rev-parse','HEAD'),src);

    save('outputs','');save('ops','');save('Changed.lean','');
    const active=run([process.execPath,p(action)],{...base,GH_TOKEN:'isolated-fake-token',INPUT_KIND:'report',
      LEAN_REPORT_PLAN_CHECKOUT:'true',GITHUB_WORKFLOW_REF:repo+'/.github/workflows/report-release-publish.yml@refs/heads/dev'});
    fs.unlinkSync(p('Changed.lean'));
    assert.equal(active.status,1,active.stderr);
    assert.match(active.stderr,/compiler inputs differ/);
    assert.equal(fs.readFileSync(p('ops'),'utf8'),'');
    assert.equal(fs.readFileSync(p('outputs'),'utf8'),'');
    results.push({phase,test:'active-report-dirty',kind:'report',status:active.status});
    assert.equal(sha(fs.readFileSync(path.join(controller,report))),selected.components.report.profile);
    assert.equal(sha(fs.readFileSync(reportBin)),selected.components.report.binaries[platform]);
    assert.equal(sha(fs.readFileSync(binary)),fingerprint);
    assert.equal(sha(fs.readFileSync(p(action))),selected.paths[action]);
    assert.equal(git('rev-parse','HEAD'),src);

    const fixture=[
      ['src/D5Checks/host_lake.py',''],['D5/.keep',''],['Meta/.keep',''],
      ['lean-toolchain','leanprover/lean4:v4.35.0\n'],['Trureturing.lean',''],
      ['lake-manifest.json',JSON.stringify({packages:[{name:'mathlib',rev:'1'.repeat(40),inputRev:'v4.35.0'}]})],
      ['lakefile.toml',"name='trureturing'"],
      ['Reg/lakefile.toml',"name='reg'\nbuildDir='../.lake/build/reg'"],
      ['tools/lean-inspector-interface/lakefile.toml',"name='leanInspectorInterface'\nbuildDir='../../.lake/build/leanInspectorInterface'"],
      ['tools/lean-inspector-reg/lakefile.toml',"name='regInspector'\nbuildDir='../../.lake/build/regInspector'"]
    ];
    for(const [f,data] of fixture)save(f,data);
    const coldEnv={...base,ELAN_HOME:process.env.ELAN_HOME||path.join(process.env.HOME,'.elan'),GIT_ALLOW_PROTOCOL:'',
        GH_TOKEN:'isolated',MISE_AUTO_INSTALL:'false',INPUT_KIND:'compiler',LEAN_COMPILER_PLAN_REPLAY:'true',
        GITHUB_WORKFLOW_REF:repo+'/.github/workflows/cache-release-publish.yml@refs/heads/dev'};
    const leanVersion=run(['lean','--version'],coldEnv);
    assert.match(leanVersion.stdout,/version 4\.35\.0/,leanVersion.stderr);
    save('bin/git','#!/bin/sh\ncase "$*" in *ls-remote*) exit 0 ;; esac\nPATH=/usr/bin:/bin exec git "$@"\n',{mode:0o755});
    mock('node',function(){
      const fs=require('node:fs'),assert=require('node:assert/strict');
      const [file,op,name,...args]=process.argv.slice(2);
      if(op==='compiler-cache-list'){fs.writeFileSync(args[0],'[]');return;}
      assert.equal(op,'compiler-cache-put');
      assert.equal(process.env.LEAN_MODULE_ACTIONS_CACHE,'1');
      assert.equal(name,'catalog');
      if(process.env.INTERRUPT==='1'){
        fs.appendFileSync('ops','refused-catalog\n');
        process.exit(9);
      }
      fs.copyFileSync(args.at(-1),'catalog');
      fs.appendFileSync('ops','catalog\n');
    });
    mock('gh',function(){
      const fs=require('node:fs'),crypto=require('node:crypto'),assert=require('node:assert/strict');
      const {tag,source}=JSON.parse(fs.readFileSync('model'));
      const [cmd,flag,ep,...args]=process.argv.slice(2);
      const files=['publication-layout.json','compiler-plan-v2.json'];
      if(cmd==='release'){
        assert.equal(flag,'upload');assert.equal(ep,tag);
        const src=args.at(-1),dst=require('node:path').basename(src);
        assert(files.includes(dst));
        fs.copyFileSync(src,dst);
        fs.appendFileSync('ops',dst+'\n');
        return;
      }
      assert.equal(cmd,'api');
      if(flag==='graphql'){console.log(JSON.stringify({data:{repository:{refs:{nodes:[],pageInfo:{hasNextPage:false}}}}}));return;}
      assert.equal(flag,'--allow-escape-sequences');
      if(ep.includes('/git/matching-refs/tags/'))console.log('[]');
      else if(ep.endsWith('/git/ref/tags/'+tag))console.log(JSON.stringify({ref:'refs/tags/'+tag,object:{type:'commit',sha:source}}));
      else if(ep.endsWith('/releases/tags/'+tag)){
        const assets=files.filter(n=>fs.existsSync(n)).map((name,i)=>{const body=fs.readFileSync(name);return {name,id:i+1,state:'uploaded',size:body.length,digest:'sha256:'+crypto.createHash('sha256').update(body).digest('hex')}});
        console.log(JSON.stringify({tag_name:tag,draft:false,prerelease:false,assets}));
      }else if(ep.includes('/releases/assets/'))process.stdout.write(fs.readFileSync(files[Number(ep.split('/').at(-1))-1]));
      else throw Error(ep);
    });
    git('add','--',...fixture.map(([name])=>name));
    for(const test of ['checkout-cold','checkout-interrupt','checkout-invalid','checkout-overlay']){
      if(test==='checkout-overlay'){save('src/OmegaChecks/strict_lake.py','');git('add','--','src/OmegaChecks/strict_lake.py');}
      const source=git('commit-tree',git('write-tree'),'-m','D5');
      git('update-ref','HEAD',source);
      const env={...coldEnv};
      if(test==='checkout-interrupt')env.INTERRUPT='1';
      if(test==='checkout-invalid')env.LEAN_COMPILER_WORKERS='0';
      for(const n of ['module-plan.json','publication-layout.json','compiler-plan-v2.json','catalog'])fs.rmSync(p(n),{force:true});
      save('outputs','');save('ops','');
      save('model',JSON.stringify({source,tag:'lean-modules-'+source,test:'no-asset'}));
      const request=run([binary,'module-request','module-plan'],env);
      const invalid=test==='checkout-invalid';
      const asked=phase!=='rollback'&&test!=='checkout-overlay';
      if(invalid)assert.notEqual(request.status,0);
      else {
        assert.equal(request.status,0,request.stderr);
        const message=JSON.parse(request.stdout);
        assert.equal(message.checkout,asked?true:undefined);
        assert.equal(message.args[0],'plan');
      }
      const call=run([process.execPath,p(action)],env),outputs=fs.readFileSync(p('outputs'),'utf8');
      const operations=fs.readFileSync(p('ops'),'utf8').trim().split('\n').filter(Boolean);
      const rejected=invalid||(asked&&test==='checkout-interrupt');
      assert.equal(call.status,rejected?1:0,[phase,test,call.stderr].join(' '));
      if(rejected){
        assert.deepEqual(operations,invalid?[]:['refused-catalog'],call.stderr);
        assert.equal(outputs,'');assert(!fs.existsSync(p('module-plan.json')));
      }else if(asked){
        assert.deepEqual(operations,['catalog','publication-layout.json','compiler-plan-v2.json']);
        assert.equal(outputs,'matrix={"lane": []}\nhas_work=true\n');
        const bytes=fs.readFileSync(p('module-plan.json'),'utf8');
        assert.equal(bytes,fs.readFileSync(p('compiler-plan-v2.json'),'utf8')+'\n');
        const plan=JSON.parse(bytes);
        assert.deepEqual(plan.compiler_dag.names,['Trureturing']);
        assert.equal(plan.source,source);
        assert.equal(Object.keys(plan.compiler_dag.units).length,1);
        assert.equal(Object.keys(plan.shards).length,1);
      }else{
        assert.deepEqual(operations,['fallback']);
        assert.equal(fs.readFileSync(p('module-plan.json'),'utf8'),'legacy-compiler\n');
      }
      results.push({phase,test,status:call.status,checkout:invalid?null:asked,operations,outputs});
    }
    git('update-ref','HEAD',src);git('read-tree',src);
    for(const item of ['lean-toolchain','lakefile.toml','lake-manifest.json','Trureturing.lean','src','tools','Reg','D5','Meta','bin/git','bin/node','catalog','publication-layout.json','compiler-plan-v2.json','module-plan.json'])fs.rmSync(p(item),{force:true,recursive:true});
    mock('gh',fakeGithub);
    phases.push({phase,release:version.release,compiler:fingerprint,report:sha(fs.readFileSync(reportBin)),cases:results.length-begin});
  }
  assert.equal(phases[0].compiler,phases[2].compiler);
  assert.notEqual(phases[0].compiler,phases[1].compiler);
  assert.equal(new Set(phases.map(x=>x.report)).size,1);
  assert(!fs.existsSync(p('tools')));
  fs.writeFileSync(path.join(temp,'accepted.json'),JSON.stringify({head:selected.base,action:selected.paths[action],platform,phases,results},null,2));
}finally{
  fs.rmSync(sandbox,{recursive:true,force:true});
}
