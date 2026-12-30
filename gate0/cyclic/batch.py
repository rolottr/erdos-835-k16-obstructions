"""Generate distinct pair files, canonicalize both outputs and compare every table."""
import json
import sys
import hashlib
from pathlib import Path
import generate

tasks = json.loads(Path("tasks.json").read_text())
masks = {sum(1<<x for x in t):i for i,t in enumerate(generate.triples)}


def prepare():
    for k,(m,n) in enumerate(tasks):
        generate.matchings[:2] = [set(map(tuple,a)) for a in (m,n)]
        with open(f"{k}.in","w") as stream:
            for row in generate.rows(0,1):
                print(*row,file=stream)
        Path(f"pairs{k}").write_text(" ".join(str(x) for e in m+n for x in e))


def canonical(k):
    def decode(ext):
        rows = [list(map(int,l.split())) for l in Path(f"{k}.{ext}").read_text().splitlines()]
        if ext=="rep":
            rows=[[masks[t] for t in r] for r in rows]
        return sorted(sorted(r) for r in rows)
    first, second = decode("out"),decode("rep")
    if not first or first!=second:
        raise ValueError(f"{k}: enumeration mismatch")
    print(k,len(first),hashlib.sha256(json.dumps(first,separators=(',',':')).encode()).hexdigest())
    return first


if __name__=="__main__":
    if sys.argv[1:]==["prepare"]:
        prepare()
    else:
        domains=[canonical(i) for i in range(len(tasks))]
        Path("all.json").write_text(json.dumps(domains,separators=(',',':'))+"\n")
