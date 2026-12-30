"""One format for comparing a Python distance search and a C++ vertex search."""
import json
import sys
from functools import lru_cache
from pathlib import Path
from families import unpack, rotate

scaled = lru_cache(None)(rotate)


def normalize(c):
    return min(tuple(sorted(tuple(unpack(scaled(m,u))) for m in c)) for u in range(1,17))


def census(files):
    for name in files:
        base=16 if name.endswith('.hex') else 10
        for line in Path(name).read_text().splitlines():
            yield tuple(sorted(int(m,base) for m in line.split()))


if __name__=="__main__":
    reps=sorted({normalize(c) for c in set(census(sys.argv[1:]))})
    print(json.dumps(reps,separators=(',',':')))
