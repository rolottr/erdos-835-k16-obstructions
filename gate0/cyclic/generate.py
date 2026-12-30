"""Generate exact-cover input and the complete fixed-partition SAT test."""
import itertools as it
import json
import sys
from pathlib import Path

pairs = list(it.combinations(range(17), 2))
triples = list(it.combinations(range(17), 3))
matchings = [set(map(tuple, m)) for m in json.loads(Path("partition.json").read_text())]


def orbit(t):
    return min(tuple(sorted((x+y) % 17 for x in t)) for y in range(17))


def rows(i, j):
    legal = [e for e in pairs if e not in matchings[i] | matchings[j]]
    orbits = sorted(set(map(orbit, triples)))
    result = []
    for r, t in enumerate(triples):
        edges = list(it.combinations(t, 2))
        if all(e in legal for e in edges):
            result.append((r, *(legal.index(e) for e in edges), 120+orbits.index(orbit(t))))
    if (len(legal), len(orbits), len(result)) != (120, 40, 456):
        raise ValueError("unexpected problem dimensions")
    return result


def sat():
    from collections import defaultdict
    from pysat.solvers import Cadical195
    groups = defaultdict(list)
    variables = {}
    for i, j in it.combinations(range(15), 2):
        for r, *cols in rows(i, j):
            v = variables[i, j, r] = len(variables)+1
            for c in cols:
                groups[i, j, c].append(v)
            for x in (i, j):
                groups[x, r].append(v)
    print("variables",len(variables),"clauses groups",len(groups),flush=True)
    with Cadical195() as solver:
        for vs in groups.values():
            solver.add_clause(vs)
            for a, b in it.combinations(vs, 2):
                solver.add_clause([-a, -b])
        solver.conf_budget(300000)
        result = solver.solve_limited()
        print("SAT result", result, solver.accum_stats(), flush=True)
        if result:
            positive = set(solver.get_model())
            print([t for t,v in variables.items() if v in positive])


if __name__ == "__main__":
    if sys.argv[1:] == ["sat"]:
        sat()
    else:
        for j in map(int,sys.argv[1:]):
            with open(f"{j}.in","w") as stream:
                for row in rows(14,j):
                    print(*row,file=stream)
