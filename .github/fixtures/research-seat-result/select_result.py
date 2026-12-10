entry="tools/scripts/agent/openproblem/pipeline/common.sh"

def select(text):
    old="def result_path(flight):\n"
    assert text.count(old)==1
    text=text.replace("from common import main_warm_stamp", "from common import REPO, main_warm_stamp\nimport subprocess")
    return text.replace(old, old+'''    profile = REPO / "Meta/research-seat-attempt"
    if (profile / "mise.toml").is_file():
        selected = subprocess.run(
            ["mise", "-C", str(profile), "exec", "http:trureturing-seat-attempt", "--",
             "trureturing-seat-attempt", "--latest-result", flight],
            stdout=subprocess.PIPE)
        if selected.returncode:
            sys.exit(selected.returncode)
        return os.fsdecode(selected.stdout).removesuffix("\\n")
''')

def guide(text):
    old="结果取数字最大的 `attempt-N/result.json`。"
    assert text.count(old)==1
    return text.replace(old,old+"宿主选用 `Meta/research-seat-attempt/mise.toml` 后，WAIT 与重启恢复通过该固定组件查询已有结果。")
