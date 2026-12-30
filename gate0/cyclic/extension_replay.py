"""Re-enumerate the seventh neighbor using arbitrary-width row masks."""
from itertools import combinations
from verify_835_r1 import EDGES, SCALE_MAP, masks, read, starter


def eligible(edges,pending,distances):
    if not pending:
        yield []
        return
    a=min(pending)
    for b in sorted(pending-{a}):
        d=min(b-a,17+a-b)
        if (a,b) in edges and d in distances:
            for tail in eligible(edges,pending-{a,b},distances-{d}):
                yield [(a,b)]+tail


def feasible(bits,free):
    idx=[[] for _ in range(176)]
    rows=[]
    for b in bits:
        if b&free!=b:
            continue
        row=[]
        while b:
            x=b&-b
            b-=x
            c=x.bit_length()-1
            row.append(c)
            idx[c].append(len(rows))
        rows.append(row)
    cover=[sum(1<<i for i in v) for v in idx]
    conflict=[cover[a]|cover[b]|cover[c]|cover[d] for a,b,c,d in rows]
    removed=[(1<<a)|(1<<b)|(1<<c)|(1<<d) for a,b,c,d in rows]
    def visit(columns,pool):
        if not columns:
            return True
        x=columns
        degree=1000
        while x:
            t=x&-x
            x-=t
            q=cover[t.bit_length()-1]&pool
            if not q:
                return False
            if q.bit_count()<degree:
                options=q
                degree=q.bit_count()
        while options:
            t=options&-options
            options-=t
            r=t.bit_length()-1
            if visit(columns^removed[r],pool&~conflict[r]):
                return True
        return False
    return visit(free,(1<<len(rows))-1)


p=list(map(starter,read("partition.json")))
d=read("tables.json")
free=set(combinations(range(1,17),2)).difference(*(p[j] for j in (0,1,4,9,8,5,14)))
taken=set(d[0][367]+d[1][199]+d[4][163])
taken|={SCALE_MAP[16][t] for t in taken}
bits=[b for i,b in enumerate(masks()) if i not in taken]
candidates = list(eligible(free,set(range(1,17)),set(range(1,9))))
if len(candidates) != 80:
    raise ValueError("expected 80 seventh starters")
for m in candidates:
    if feasible(bits,((1<<176)-1)^sum(EDGES[e] for e in p[14]+tuple(m))):
        raise ValueError("seventh neighbor feasible")
print(len(candidates),"seventh starters infeasible for the fixed witness")
