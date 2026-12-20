from pathlib import Path
import hashlib, json, re, subprocess, sys
if not __debug__:
    sys.exit("Run without -O so validation checks are enabled.")
def check_package(p):
    cfg=(p/"lakefile.toml").read_text(encoding="utf-8")
    libs=re.findall(r'\[\[lean_lib\]\]\s+name\s*=\s*"([^"]+)"',cfg)
    defaults=json.loads(re.search(r"(?m)^defaultTargets\s*=\s*(\[.*\])$",cfg).group(1))
    sources={f.stem:f for f in p.glob("*.lean")}
    assert sources and sorted(libs)==sorted(defaults)==sorted(sources), (libs,defaults,list(sources))
    version=(p/"lean-toolchain").read_text().strip().split(":v")[-1]
    allowed={"propext","Classical.choice","Quot.sound"}
    for stem,f in sources.items():
        code=f.read_text(encoding="utf-8")
        log=f.with_suffix(".log").read_text(encoding="utf-8")
        lines=log.splitlines()
        assert "Lean (version "+version+"," in log, stem
        assert "replaying "+stem in lines and "REPLAY PASS" in lines, stem
        assert lines.index("replaying "+stem)<lines.index("REPLAY PASS"),stem
        assert not re.search(r"sorryAx|\berror(?:\(|:)",log),stem
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_tac|run_cmd)\b",code),stem
        observed=re.findall(r"depends on axioms: \[([^\]]*)\]",log)
        printed=re.findall(r"(?m)^#print axioms\s+(\S+)",code)
        checked=re.findall(r"(?m)^'([^']+)' (?:depends on axioms|does not depend on any axioms)",log)
        assert printed and all(any(q==x or q.endswith("."+x) for q in checked) for x in printed),(stem,printed,checked)
        for items in observed:
            assert {k.strip() for k in items.split(",") if k.strip()}<=allowed,(stem,items)
        imports=re.findall(r"(?m)^import\s+([^\s.]+)",code)
        for name in {stem,*imports}-{"Mathlib"}:
            src=sources[name]
            assert hashlib.sha256(src.read_bytes()).hexdigest()+"  "+src.name in lines,(stem,name)
        print("matched previous replay",f.name)
p=Path(__file__).resolve().parent
check_package(p)
programs=['example', 'pascal', 'five-search', 'five-check', 'six', 'generate', 'generate5']
for x in programs:
    output=subprocess.check_output([sys.executable,"-B",x+".py"],cwd=p,text=True)
    reference=p/(x+".log")
    if reference.exists():
        assert output.strip()==reference.read_text(encoding="utf-8").strip(),x
    print("reproduced",x)
