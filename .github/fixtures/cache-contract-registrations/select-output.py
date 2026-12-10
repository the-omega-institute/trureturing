import os,runpy
from pathlib import Path
name='restore-output.py' if os.environ.get('GITHUB_REF_NAME')=='feature/qualify-joined-original-outputs-50f1691b3128' else 'hosted.py'
runpy.run_path(str(Path(__file__).with_name(name)),run_name='__main__')
