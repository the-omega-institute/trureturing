"""Compare the concrete Limits methods and observation order against the shipped extension."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import json
import sys

library, source, dataset = map(Path, sys.argv[1:])
source = source.resolve()
assert sha256(source.read_bytes()).hexdigest() in {
    '13d048d0945741bef862c0c69e08d38a32f6c088fd5f36d24d15487bf5268626',
    'c97dd945c7fd1050fd8dc14b0fe60ae0f129b310c2e500f2668971a0c8bf92bf',
}
assert sha256(dataset.read_bytes()).hexdigest() == '9d2ca1d1bea363ebae2c06a443ce8815035695aec832be901816a0534f63cff4'
retained=json.loads(dataset.read_bytes())
sys.path.insert(0,str(source.parent))

def load(name,path):
    spec=spec_from_file_location(name,path)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

author=load('original_prime_slab_cpu',source)
implementation=load('_trureturing_prime_slab_flight',library)
cap=600_000_000_000
low=2*1024**3
costs={0,cap-1,cap,cap+1,2**63-1,*retained['costs_ns'].values()}
costs.update(row['measurement']['evaluation_ns'] for row in retained['provenance']['producers'].values())

def exercise(phase, cost, deadline, free, signal, method, native, first_failure=None, signal_during=None):
    calls=[]
    def observe(kind,value):
        calls.append(kind)
        if kind==first_failure:
            raise RuntimeError(kind+' observation failure')
        if kind==signal_during:
            limits.requested='SIGTERM'
        return value
    def now():return observe('clock',0.0)
    def spent(p):
        assert p=='pilot'
        return observe('cost',cost)
    def space(directory):
        assert directory=='store'
        return observe('space',SimpleNamespace(free=free))
    limits=author.Limits(SimpleNamespace(spent_ns=spent), phase, deadline, 'store')
    limits.requested=signal
    try:
        if native:
            result=(implementation.reason(limits,now,space) if method=='reason' else implementation.remaining_ns(limits,now))
        else:
            with patch.object(author.time,'time',now), patch.object(author.shutil,'disk_usage',space):
                result=getattr(limits,method)()
    except RuntimeError as error:
        result=(type(error).__name__,str(error))
    return result,calls

trials=0
for settings in product(('pilot','window'),sorted(costs),(-0.25,0.,0.125,600.,253402300799.),(low-1,low,low+1),(None,'SIGINT','SIGTERM'),('reason','remaining_ns')):
    old=exercise(*settings,False)
    new=exercise(*settings,True)
    assert old==new,(settings,new,old)
    trials+=1
for phase,method,observation in product(('pilot','window'),('reason','remaining_ns'),('clock','cost','space')):
    args=(phase,1,10.,low,None,method)
    for kw in ({'first_failure':observation},{'signal_during':observation}):
        assert exercise(*args,True,**kw)==exercise(*args,False,**kw)
        trials+=1
print(f'{trials} full behavior and observation-order comparisons, {len(costs)} separate retained and boundary expenditures')
