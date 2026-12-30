"""Can the six compatible neighbors gain another neighbor, changing the unused starters?"""
import json

from pathlib import Path
import subprocess
from families import build,unpack
import generate

def extensions():
    data=json.loads(Path("tables.json").read_text())
    forbidden=set()
    for i,b in [(0,367),(1,199),(4,163)]:
        for t in data[i][b]:
            a=generate.triples[t]
            forbidden.add(t)
            forbidden.add(generate.triples.index(tuple(sorted(-x%17 for x in a))))
    used=set().union(*(generate.matchings[j] for j in (14,0,1,4,9,8,5)))
    if len(used)!=56 or len(forbidden)!=240:
        raise ValueError("invalid six")
    for s in build():
        if used.isdisjoint(unpack(s)):
            generate.matchings[3]=set(unpack(s))
            rows=[row for row in generate.rows(14,3) if row[0] not in forbidden]
            yield rows


if __name__=="__main__":
    total=0
    for i,rows in enumerate(extensions()):
        inputs="".join(" ".join(map(str,row))+"\n" for row in rows)
        p=subprocess.run(["./enum","--partial"],input=inputs,text=True,capture_output=True,check=True)
        if p.stdout:
            raise ValueError("extension found")
        total+=int(p.stderr.split()[0])
    print(i+1,total)
