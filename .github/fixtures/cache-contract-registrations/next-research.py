guide = research["exercise"](fixture,host,out,label)
assert guide == {"read-research-guide":2}
journals(host,out/"selected-journals",full["journals"])
fixture_readers(host,out/"selected-fixtures",full["fixture_sources"])
with TemporaryDirectory() as directory:
    staging=Path(directory)
    mathlib=staging/"mathlib"
    historic=staging/"old"
    math, = [p for p in json.loads((host/"lake-manifest.json").read_bytes())["packages"] if p["name"]=="mathlib"]
    assert math["rev"] == "56a005855ea17e0b0958f73ec801ae140b0a1679"
    scope="tools/scripts/agent/openproblem/"
    for folder,repo,sha,files in [
        (mathlib,math["url"],math["rev"],["Mathlib"]),
        (historic,"https://github.com/the-omega-institute/trureturing-tools.git",full["oeis"]["old"],
         [scope+"prereg-readings.sh",scope+"oeis-conjecture-scan.py"])]:
        git("init","-q",str(folder))
        git("-C",str(folder),"fetch","--quiet","--depth=1","--no-tags",repo,sha)
        assert git("-C",str(folder),"rev-parse","FETCH_HEAD")==sha
        git("-C",str(folder),"checkout",sha,"--",*files)
    destination=out/"selected-readings"
    subprocess.run(["python3",str(fixture/"oeis/verify.py"),str(host),str(destination),str(historic),str(mathlib/"Mathlib")],check=True,env=env)
    oeis=json.loads((destination/"accepted.json").read_bytes())
    assert oeis["head"]==git("rev-parse","HEAD")
    assert oeis["pin"]==full["oeis"]["historical_pin"] and oeis["captures"]==full["oeis"]["sha256"]
    assert len(oeis["states"]["selected"])==5
(out/"joint-cases.json").write_text(json.dumps(dict(projects={k:v for k,v in projects.items() if k in research_parent_cases},research=guide),indent=2))
