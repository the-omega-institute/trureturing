"""Generate the original implementation, rework, continuation, mirror and review briefs."""
from pathlib import Path
import json,shutil,subprocess,sys

folder,work,out=map(lambda arg:Path(arg).resolve(),sys.argv[1:4])
module=sys.argv[4]
scripts=folder/'tools/scripts/agent/openproblem'
sys.path.insert(0,str(scripts/'briefgen'))
import selftest

env=selftest.prepare(work)
for path in (work/'scratch/lanes').glob('*.json'):
    row=json.loads(path.read_bytes())
    if 'module' in row:
        row.update(module=module,gid=module+'.result',worktree=str(folder))
        path.write_text(json.dumps(row))
out.mkdir(parents=True,exist_ok=True)
for name in ('lane_brief.py','rework_brief.py','continuation_head.py','gen_stage_briefs.py','gen_review.py'):
    tool=scripts/'briefgen'/name
    if not tool.is_file():tool=scripts/name
    cmd=selftest.command(tool,work)
    if name=='gen_stage_briefs.py':
        cmd[4]=str(folder);cmd[6]=module
    result=subprocess.run(cmd,cwd=work,env=env,capture_output=True)
    assert result.returncode==0,(name,result.stderr,result.stdout)
paths={'implementation':'scratch/briefs/impl-op-w1-sample.md','rework':'scratch/briefs/rework-sample.md',
       'continuation':'out.md','mirror':'scratch/briefs/mirror-check-sample.md','review':'scratch/briefs/review-sample-quality.md'}
for label,p in paths.items():shutil.copyfile(work/p,out/(label+'.md'))
shutil.copyfile(scripts/'README.md',out/'guide.md')
