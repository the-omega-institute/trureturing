"""Measure the actual plain-Make target plan and size the bound release before a full Linux build."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tomllib

tmp=Path(os.environ['RUNNER_TEMP'])
out=tmp/'fixed-prefetch-result'
out.mkdir()
refs=json.loads(os.environ['HISTORY_STRICT_REFS'])
head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert head==refs['candidate']
assert subprocess.check_output(['git','rev-parse','origin/dev'],text=True).strip()==refs['origin']
source=Path('Makefile').read_text()
final=next(line for line in source.splitlines() if 'trureturing-ci-check read-lean-plan "$$paths"' in line)
assert source.count(final)==1 and 'trureturing-scribe lean-inputs --affected' in source
copy='\t\tcp "$$work/plan.json" "$$RUNNER_TEMP/fixed-prefetch-result/plan.json"; cp "$$paths" "$$RUNNER_TEMP/fixed-prefetch-result/paths"'
planfile=tmp/'plan-snapshot.mk'
planfile.write_text(source.replace(final,copy))
assert not any(Path(p).exists() for p in ('tools','Meta/tools-release.json','.lake','build/tools-releases'))
subprocess.run(['make','-f',planfile,'test'],check=True)
plan=(out/'plan.json').read_bytes(); data=json.loads(plan)
tag='lean-modules-09fc31286a7ac791a9777f02bca7f1c99af95abd'
repo='the-omega-institute/trureturing'

result={'candidate': 'f04ac69e480de5e55b016edf567b3a3cce004ab0', 'origin': '425ebad599445c7390626f15bae85d46becfd95c', 'producer': '09fc31286a7ac791a9777f02bca7f1c99af95abd', 'ahead': 6042, 'tag': 'lean-modules-09fc31286a7ac791a9777f02bca7f1c99af95abd', 'release_id': 471527593, 'index_digest': 'sha256:1fd274bfa63c175763e010834296f0bb38481a6cb843bc75fde3c2fc16bbb657', 'index_id': 842552352, 'mathlib': '56a005855ea17e0b0958f73ec801ae140b0a1679', 'profile': {'Meta/ci-unit-definition/mise.toml': 'b3294ff0c007cd1cade41087e2476e9d64bfefdb542d8f52a0683fe6ac062778', 'Meta/current-admission/mise.toml': '8d10e0cc1edd8810200753439524c7728fd06fb272d9e8d60d5aed511d19a834', '.config/mise/conf.d/trureturing-compiler-cache.toml': '25674f881eaf0661d45d611e49bf9ded10f15c711941eb0167d49a77a27468f8'}, 'plan_digest': '2edc3d47f12f02a854bb525ca01dabea0e24ca5fdc499b0aea1b9013e88c2321', 'fields': {'targets': 7709, 'programs': 142, 'paths': 0, 'definitions': 0}, 'indexed_named': 6861, 'closure': 19380, 'shards': 455, 'compressed': 17912882809, 'available': 106940358656, 'platform': 'Linux', 'arch': 'aarch64'}
assert result["origin"]==refs["origin"] and result["candidate"]==head
assert hashlib.sha256(plan).hexdigest()==result["plan_digest"]=='2edc3d47f12f02a854bb525ca01dabea0e24ca5fdc499b0aea1b9013e88c2321'
assert tag==result["tag"] and result["producer"]==tag.removeprefix("lean-modules-")
assert result["platform"]==os.uname().sysname and result["arch"]==os.uname().machine
for name,digest in result["profile"].items():assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest
result["available"]=shutil.disk_usage(".").free
(out/"selection.json").write_text(json.dumps(result,indent=2)+"\n")
print("Selected the verified release from the exact plan of run 49215784555",result)
