"""Bind the host's documented managed project test to its installed Admission verifier."""
import re

guide = 'docs/CONTRIBUTING.md'
profile = 'Meta/admission-solution-projects'
target = 'make -C tools test TEST_PROJECT=tools/tests/<Project>/<Project>.csproj'
binding = (
    'admission_profile="$PWD/Meta/admission-solution-projects"\n'
    'mise --quiet -C "$admission_profile" install http:trureturing-admission &&\n'
    '  admission=$(mise --quiet -C "$admission_profile" which trureturing-admission --tool http:trureturing-admission) &&\n'
    '  TRURETURING_TEST_EVIDENCE_DLL="${admission%/*}/managed/StrataLint.TestEvidence.dll" \\\n'
    '    ' + target
)


def project(source):
    fence = '\n```sh\n' + target + '\n```'
    if source.count(fence) != 1:
        raise ValueError('Read the current documented project-test invocation before updating its Admission binding.')
    description = ("The Tools driver uses the host's pinned Admission verifier to check the resulting TRX against its registered test assemblies. "
                   "Replace `<Project>` with the selected project name.")
    return source.replace(fence, '\n' + description + '\n\n```sh\n' + binding + '\n```')


def command(source, project_name, filter_value=None):
    """Use the commands exactly as they appear in the guide on the selected checkout."""
    candidates = [m.group(1) for m in re.finditer(r'(?ms)^```sh\n(.+?)^```$', source)
                  if binding in m.group(1)]
    selected, = candidates
    selected = selected.replace('<Project>', project_name)
    if filter_value is not None:
        assert re.fullmatch(r'[A-Za-z0-9.=]+', filter_value)
        selected = selected.rstrip() + ' TEST_FILTER=' + filter_value + '\n'
    return selected
