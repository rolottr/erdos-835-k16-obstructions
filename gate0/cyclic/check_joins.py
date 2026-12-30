"""Independent recombination via meet in the middle on three domains per side."""
import itertools as it
import json
from pathlib import Path


def index(groups):
    hits=[0]*680
    for i,row in enumerate(groups):
        for x in row:
            hits[x]|=1<<i
    return hits


def combine(three):
    a,b,c=three
    hit_b=index(b)
    hit_c=index(c)
    def avoid(xs,tables,hit):
        mask=(1<<len(tables))-1
        for x in xs:
            mask&=~hit[x]
        return mask
    cb=[avoid(r,c,hit_c) for r in b]
    for i,r in enumerate(a):
        pool=avoid(r,b,hit_b)
        good=avoid(r,c,hit_c)
        while pool:
            j=(pool&-pool).bit_length()-1
            pool&=pool-1
            last=good&cb[j]
            while last:
                k=(last&-last).bit_length()-1
                last&=last-1
                yield i,j,k


def disjoint(domains):
    left=list(combine(domains[:3]))
    right=list(combine(domains[3:]))
    rows=[]
    for j,d in enumerate(domains[3:]):
        idx=[0]*len(d)
        for k,r in enumerate(right):
            idx[r[j]]|=1<<k
        rows.append(idx)
    reverse=[0]*680
    for d,idx in zip(domains[3:],rows):
        for r,q in zip(d,idx):
            for x in r:
                reverse[x]|=q
    masks=[]
    for d in domains[:3]:
        available=[]
        for r in d:
            q=(1<<len(right))-1
            for x in r:
                q&=~reverse[x]
            available.append(q)
        masks.append(available)
    return sum((masks[0][i]&masks[1][j]&masks[2][k]).bit_count() for i,j,k in left)


def read(name):
    return json.loads(Path(name+".json").read_bytes())


def key(m,u=1):
    return frozenset(frozenset(u*x%17 for x in edge) for edge in m)


triples=list(it.combinations(range(17),3))
catalog=read("census")
tasks=read("tasks")
tables=read("tables")
def domain(m,n):
    pair={key(m),key(n)}
    for j,(a,b) in enumerate(tasks):
        for u in range(1,17):
            if pair=={key(a,u),key(b,u)}:
                return [[tuple(sorted((x*u)%17 for x in triples[t])) for t in row] for row in tables[j]]
    raise ValueError("unavailable task")


def test(c,six):
    lookup={t:j for j,t in enumerate(triples)}
    return disjoint([[[lookup[t] for t in row] for row in domain(c,n)] for n in six])


p=read("partition")
print('initial',test(p[14],p[:6]),flush=True)
print('six',test(p[14],[p[j] for j in (0,1,4,9,8,5)]),flush=True)
all_ids=set()
for k,(c,s,ids) in enumerate(read("stars")):
    for i in ids:
        if not any(all(key(m) in {key(b,u) for b in catalog[i]} for m in [c]+s) for u in range(1,17)):
            raise ValueError("wrong class assignment")
        all_ids.add(i)
    print(k,test(c,s),flush=True)
if all_ids!=set(range(len(catalog))):
    raise ValueError("uncovered class")
