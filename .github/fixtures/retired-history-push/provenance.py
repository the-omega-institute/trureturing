"""Attribute files left by a public entry to ordinary locked component releases."""
from collections import defaultdict
from pathlib import Path
import hashlib
import os
import platform
import re
import subprocess
import tarfile
import tempfile
import tomllib
import urllib.parse
import urllib.request

# Match the aggregate asset itself. This producer also publishes independent components.
AGGREGATE_LOG = re.compile(
    rb"(?:https?://)?github\.com/the-omega-institute/trureturing-tools/releases/download/"
    rb"[^/\s]+/trureturing-tools\.tar\.gz(?=$|[?#\s\x1b\x22\x27),])"
    rb"|Installed tools v[^\s]+|CI_TEST_HISTORY (?:fetch|cached)-archive [0-9a-f]{64}\b"
)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def archive_observations(events, final):
    active={}
    finished={}
    for event in events:
        if event['folder']!='build/tools-releases' or not event['entry'].endswith('.tar.gz'):continue
        name=event['entry']
        if event.get('sha256'):
            active[name]=event['sha256']
        elif event.get('missing') and name in active:
            digest=active.pop(name)
            finished[name+'@'+digest]=digest
    for name,digest in active.items():
        if name not in final:finished[name+'@'+digest]=digest
    return finished|final

def catalog():
    runner={('Linux','aarch64'):'linux-arm64',('Linux','x86_64'):'linux-x64',
            ('Darwin','arm64'):'macos-arm64'}[(platform.system(),platform.machine())]
    dirs=subprocess.check_output(['git','ls-files','-z','--','Meta','.config/mise','mise.toml']).split(b'\0')
    entries={}
    for raw in dirs:
        if not raw.endswith(b'.toml'):continue
        p=Path(os.fsdecode(raw))
        records=tomllib.loads(p.read_text()).get('tools',{})
        if not isinstance(records,dict):continue
        for tool,record in records.items():
            if not isinstance(record,dict):continue
            opts=record|record.get('platforms',{}).get(runner,{})
            url=opts.get('url','').split('?',1)[0]
            digest=opts.get('checksum','')
            parsed=urllib.parse.urlparse(url)
            if parsed.netloc!='github.com' or '/releases/download/' not in parsed.path:continue
            if Path(urllib.parse.unquote(parsed.path)).name=='trureturing-tools.tar.gz':continue
            if not digest.startswith('sha256:') or len(digest)!=71:continue
            version=record.get('version')
            entries[(tool,str(version),url,digest[7:])]=dict(profile=str(p),tool=tool,version=version,url=url,sha256=digest[7:])
    return list(entries.values())

def attribution(tools,archives):
    files={str(p):sha(p) for p in sorted(tools.rglob('*')) if p.is_file() and not p.is_symlink()} if tools.is_dir() else {}
    links={str(p):os.readlink(p) for p in sorted(tools.rglob('*')) if p.is_symlink()} if tools.is_dir() else {}
    independently_pinned=catalog()
    known_archives={name:entry for name,digest in archives.items() for entry in independently_pinned if digest==entry['sha256']}
    result={'files':files,'links':links,'verified_files':{},'verified_links':{},'unattributed_files':sorted(files),'unattributed_links':sorted(links),'component_archives':known_archives,'verification_errors':[]}
    if not files and not links:return result
    data=Path(os.environ.get('MISE_DATA_DIR',Path.home()/'.local/share/mise'))/'installs'
    wanted=defaultdict(list)
    for name,digest in files.items():wanted[Path(name).name].append((name,digest))
    for entry in independently_pinned:
        installed=data/entry['tool'].replace(':','-')/str(entry['version'])
        if not installed.is_dir():continue
        direct_links=defaultdict(list)
        for name in links:
            target=Path(name).resolve()
            if target.is_relative_to(installed.resolve()) and target.is_file():
                direct_links[target.name].append((name,sha(target),str(target.relative_to(installed.resolve()))))
        # Verify only referenced installations that can account for an observed file.
        possible=False
        for member in installed.rglob('*'):
            if member.name in wanted and member.is_file() and any(sha(member)==value for _,value in wanted[member.name]):
                possible=True
                break
        if not possible:
            possible=bool(direct_links) or any((installed/name).is_symlink() for name in links)
        if not possible:continue
        try:
            with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as temp:
                archive=Path(temp)/'asset'
                with urllib.request.urlopen(entry['url'],timeout=90) as response,archive.open('wb') as stream:
                    while chunk:=response.read(1024*1024):stream.write(chunk)
                if sha(archive)!=entry['sha256']:raise ValueError('component release digest differs from the host pin')
                if tarfile.is_tarfile(archive):
                    with tarfile.open(archive) as pack:
                        for member in pack:
                            basename=Path(member.name).name
                            if member.issym():
                                for name,link in links.items():
                                    if (member.name==name or member.name.endswith('/'+name)) and member.linkname==link:
                                        result['verified_links'][name]=entry|{'member':member.name}
                            if member.isfile() and (basename in wanted or basename in direct_links):
                                digest=hashlib.file_digest(pack.extractfile(member),'sha256').hexdigest()
                                for name,value in wanted[basename]:
                                    if value==digest:result['verified_files'][name]=entry|{'member':member.name}
                                for name,value,relative in direct_links[basename]:
                                    if value==digest and (relative==member.name or member.name.endswith('/'+relative)):
                                        result['verified_links'][name]=entry|{'member':member.name,'target_member':relative,'target_sha256':digest}
                else:
                    for name,value in files.items():
                        if value==entry['sha256']:result['verified_files'][name]=entry|{'member':None}
                    for group in direct_links.values():
                        for name,value,relative in group:
                            if value==entry['sha256']:
                                result['verified_links'][name]=entry|{'member':None,'target_member':relative,'target_sha256':value}
        except (OSError,ValueError,tarfile.TarError) as e:
            result['verification_errors'].append({'url':entry['url'],'message':str(e)})
    result['unattributed_files']=sorted(set(files)-result['verified_files'].keys())
    for name in links:
        resolved=Path(name).resolve()
        if resolved.is_relative_to(Path.cwd()):
            local=str(resolved.relative_to(Path.cwd()))
            if local in result['verified_files']:
                result['verified_links'][name]={'target':local,'component':result['verified_files'][local]}
    result['unattributed_links']=sorted(set(links)-result['verified_links'].keys())
    return result


def check_active_materials(row, key, known, check):
    """Report observed aggregate use and all files with unresolved release provenance."""
    final=row['final']
    provenance=row.get('provenance')
    check(provenance is not None,key+' missing receipt for component releases')
    if provenance is None:return
    seen=set(final['archives'].values())
    seen.update(e.get('sha256') for e in row['events'] if e['folder']=='build/tools-releases')
    stamps=[e for e in row['events'] if e['entry']=='.release-sha256' and e.get('stamp')]
    locks=[e['aggregate_lock'] for e in row['events'] if isinstance(e.get('aggregate_lock'),str) and e['aggregate_lock'] in known]
    unknown_locks=[e['sha256'] for e in row['events'] if e['folder']=='Meta' and e['entry']=='tools-release.json' and e.get('sha256') and e.get('aggregate_lock') not in locks]
    markers=[m for v in row['commands'].values() for m in v.get('aggregate_indicators',[])]
    confirmed=[m for m in markers if AGGREGATE_LOG.search(m.encode())]
    check(not (final['stamp'] or final['lock'] or stamps or locks or known.intersection(seen) or confirmed),key+' used the historical aggregate: '+repr(confirmed or stamps or locks or known.intersection(seen)))
    check(not unknown_locks,key+' unresolved transient aggregate lock: '+repr(unknown_locks))
    observed_archives=archive_observations(row['events'],final['archives'])
    identified={name for name,asset in provenance['component_archives'].items() if asset.get('sha256')==observed_archives.get(name)}
    origins={
        'component_archives': provenance['component_archives'],
        'unresolved_archives': sorted(set(observed_archives)-identified),
        'verified_files': len(provenance['verified_files']),
        'verified_links': len(provenance['verified_links']),
        **({'reproductions':row['reproductions']} if row.get('reproductions') else {}),
        'unattributed_files': sorted(set(provenance['unattributed_files']) | (set(provenance['files'])-set(provenance['verified_files']))),
        'unattributed_links': sorted(set(provenance['unattributed_links']) | (set(provenance['links'])-set(provenance['verified_links']))),
        'verification_errors': provenance['verification_errors'],
    }
    for field in ('unresolved_archives','unattributed_files','unattributed_links','verification_errors'):
        pending=origins[field]
        check(not pending,f'{key} incomplete component provenance ({field}): {pending[:12]}')
    return origins
