"""Record only the worktree report driver's public arguments during the controlled replay."""
import json,os,sys
trace=os.environ.get('PYTHON_EXEC_TRACE')
if trace and sys.argv and sys.argv[0].endswith('tools/lean-inspector/build_inputs.py'):
    with open(trace,'a') as out:
        print(json.dumps(sys.argv),file=out)
