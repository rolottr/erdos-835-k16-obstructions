#!/usr/bin/env python3
"""Check triple counts, marked cubes, small cases and cyclic catalogs."""
import argparse
import hashlib
import itertools as it
import json
import sys
from collections import Counter
from functools import lru_cache, reduce
from math import comb, factorial, prod
from operator import xor
from pathlib import Path


BASE = Path(__file__).parent
TRIPLES = list(it.combinations(range(17),3))
INDEX = {t:i for i,t in enumerate(TRIPLES)}
EDGES = {e:1<<i for i,e in enumerate(it.combinations(range(17),2))}
SCALE_MAP = {u:[INDEX[tuple(sorted(x*u%17 for x in t))] for t in TRIPLES]
             for u in range(1,17)}


class Violation(Exception):
    pass


def need(condition, reason):
    if not condition:
        raise Violation(reason)


def read(name):
    return json.loads((BASE/name).read_bytes())


def starter(row):
    return tuple(map(tuple,row))


@lru_cache(None)
def scale(m,u):
    return tuple(sorted(tuple(sorted((u*x%17,u*y%17))) for x,y in m))


def canonical(c):
    return min(tuple(sorted(scale(m,u) for m in c)) for u in range(1,17))


@lru_cache(None)
def check_starter(m):
    need(all(0<x<y<17 for x,y in m) and sorted(x for e in m for x in e)==list(range(1,17)),
         "not a perfect matching")
    need({min(y-x,17+x-y) for x,y in m}==set(range(1,9)), "distance coverage")
    return len({0}|{(x+y)%17 for x,y in m})==9


def check_partition(c):
    need(len(c)==15 and len(set().union(*c))==120, "missing or repeated edge in partition")
    return sum(map(check_starter,c))


def masks():
    representatives = [min(tuple(sorted((x+y)%17 for x in t)) for y in (-v for v in t))
                       for t in TRIPLES]
    orbits = {r:1<<(136+i) for i,r in enumerate(sorted(set(representatives)))}
    need(len(orbits)==40, "orbit count")
    return [orbits[r] | sum(EDGES[e] for e in it.combinations(t,2))
            for t,r in zip(TRIPLES,representatives)]


def validate_domain(pair, domain, bits):
    m,n=pair
    check_starter(m)
    check_starter(n)
    need(set(m).isdisjoint(n), "shared matching edge")
    goal=((1<<176)-1)^sum(EDGES[e] for e in m+n)
    need(domain and domain==sorted(domain), "empty or unsorted domain")
    last=None
    for table in domain:
        need(len(table)==40 and table==sorted(table) and 0<=table[0] and table[-1]<680,
             "table shape")
        need(table!=last,"duplicate table")
        seen=0
        for t in table:
            seen|=bits[t]
        need(seen==goal,"table edge or orbit coverage")
        last=table


def join(domains, prefixes=False):
    """Bit i of a later pool survives iff table i avoids each earlier choice."""
    n=len(domains)
    allowed={}
    for j,d in enumerate(domains):
        hit=[0]*680
        for b,row in enumerate(d):
            bit=1<<b
            for t in row:
                hit[t]|=bit
        for i in range(j):
            masks_ij=[]
            for row in domains[i]:
                excluded=0
                for t in row:
                    excluded|=hit[t]
                masks_ij.append(~excluded)
            allowed[i,j]=masks_ij
    pools=[(1<<len(d))-1 for d in domains]
    counts=[1]+[0]*n
    witness=[]
    next_masks=[[allowed[i,j] for j in range(i+1,n)] for i in range(n)]
    def visit(i,remaining,path):
        q=remaining[0]
        if i==n-1:
            if q:
                counts[n]+=bin(q).count('1')
                if not witness:
                    witness.extend(path+[(q&-q).bit_length()-1])
            return
        masks_i=next_masks[i]
        while q:
            bit=q&-q
            q-=bit
            b=bit.bit_length()-1
            counts[i+1]+=1
            next_pools=[]
            for k,options in enumerate(remaining[1:]):
                keep=options&masks_i[k][b]
                if not prefixes and not keep:
                    break
                next_pools.append(keep)
            else:
                visit(i+1,next_pools,path+[b])
    visit(0,pools,[])
    return counts,witness


def check_six(tables):
    need(len(tables)==6 and len(set().union(*tables))==240, "six tables intersect")


def check_catalog(catalog,tests):
    need(catalog==sorted(set(catalog)), "duplicate partition")
    counts=Counter(check_partition(c) for c in catalog)
    need(counts=={8:65,10:4}, "census by strong count")
    need(all(c==canonical(c) for c in catalog), "noncanonical census")
    assigned=[]
    for center,neighbors,ids in tests:
        group=(center,*neighbors)
        need(len(set(group))==len(group)==7,"not six distinct neighbors")
        images=[{scale(m,u) for m in group} for u in range(1,17)]
        for idx in ids:
            need(0<=idx<len(catalog) and any(g.issubset(catalog[idx]) for g in images),
                 "star not present in assigned partition")
            assigned.append(idx)
    need(sorted(assigned)==list(range(len(catalog))), "census coverage")
    return counts


def small_cases(k):
    """Pack disjoint noncentral color patterns within two exchanges of a block."""
    points=tuple(range(k))
    edges=list(it.combinations(points,2))
    index={e:i for i,e in enumerate(edges)}
    if k==6:
        match=[b for b in it.combinations(range(15),3)
               if len({x for i in b for x in edges[i]})==6]
        factors=[f for f in it.combinations(match,5) if len(set(it.chain(*f)))==15]
        shapes=[[e for b in f for e in it.permutations(b,2)] for f in factors]
    else:
        shapes=[[(i,j) for i,e in enumerate(edges) for j,f in enumerate(edges)
                 if set(e).isdisjoint(f)]]
    def make(p):
        single=sum(1<<(i*k+x) for i,x in enumerate(p))
        edge_map=[index[tuple(sorted((p[x],p[y])))] for x,y in edges]
        return [single | sum(1<<(k*k+len(edges)*a+edge_map[b]) for a,b in shape)
                for shape in shapes]
    fixed=make(points)
    options=[[] for _ in points]
    for p in it.permutations(points):
        if all(x!=y for x,y in enumerate(p)):
            options[p[0]].extend(make(p))
    counts=[0]*(k+1)
    def extend(depth,used):
        counts[depth]+=1
        if depth<k:
            for b in options[depth]:
                if not b&used:
                    extend(depth+1,b|used)
    for first in fixed:
        extend(1,first)
    return counts


def load_tests():
    return [(starter(c),tuple(map(starter,s)),ids) for c,s,ids in read("stars.json")]


def check_files():
    for name,digest in {
        "partition.json":"dc89c7184c99bb163634a2d1f02ef80357679bf9db07484e82ce90c4c30b40e3",
        "census.json":"106a80fd01ec0d4e10e5401370df82e3ed8944dc6d6ad6399eeee504f2d3fa20",
        "tasks.json":"9fa488156329f78aa78be3ca73d6496113f29c6ee054987b1ee215cf887c7373",
        "tables.json":"08b2182c0d533c45feb2a6e8a7b39595393e6a248f6f2f9c0ebfa1a14a4222e1",
        "stars.json":"68fd7c61703e92ef174972bede7dac877fef304983836e8b61ee4d025f4aca44"
    }.items():
        need(hashlib.sha256((BASE/name).read_bytes()).hexdigest()==digest,"changed file "+name)


EVEN = (0, 3, 5, 6)
SLOTS = ((0, 1), (0, 2), (1, 2))
PATTERNS = ((0,0,0), (0,0,1), (0,1,0), (1,0,0), (0,1,2))
ACTIONS = [(perm, tuple(flip ^ sum(((x >> i) & 1) << j for j,i in enumerate(perm))
                        for x in range(8)))
           for perm in it.permutations(range(3)) for flip in range(8)]


@lru_cache(None)
def coefficient(t, u):
    """Delete one factor of the discriminant. u lists antipodal minima."""
    if not any(u) and not t:
        return 1
    total = 0
    for i, j in it.combinations_with_replacement(range(4), 2):
        v = list(u)
        v[i] -= 1
        v[j] -= 1
        if min(v) >= 0:
            total += (1 if i == j else -2) * coefficient(t, tuple(sorted(v)))
    if t:
        total += 4 * coefficient(t-1, u)
    if min(u):
        total += (4 if t else 8) * coefficient(t+1, tuple(x-1 for x in u))
    return total


def shapes(k):
    for t in range(k//2+1):
        s = k-2*t
        for a in range(s//4+1):
            for b in range(a, (s-a)//3+1):
                for c in range(b, (s-a-b)//2+1):
                    u = (a,b,c,s-a-b-c)
                    m = [0]*8
                    for i,x in zip(EVEN,u):
                        m[i],m[7-i] = x+t,x
                    yield tuple(m), coefficient(t,u)


def check_mass(value, divisor):
    need(value >= 0 and value % divisor == 0, "negative or nonintegral triple count")
    return value // divisor


def orbit(k,m,h,plant=None):
    p = k+1
    size = factorial(2*k) // prod(factorial(x) for x in m)
    stabilizer = [(perm, tuple(g[i] for i,x in enumerate(m) if x))
                  for perm,g in ACTIONS if all(m[i] == m[g[i]] for i in range(8))]
    ds = [sum(x for i,x in enumerate(m) if (i>>a)&1 and not (i>>b)&1)
          for a,b in SLOTS]
    kernels = []
    for d in ds:
        need(size % comb(k,d) == 0, "invalid pair orbit")
        kernels.append(size * (-1)**d // comb(k,d))
    triple = comb(2*k,k) * h
    totals = []
    for color in PATTERNS:
        eq = [int(color[a]==color[b]) for a,b in SLOTS]
        weight = p*p*int(all(eq))-p*sum(eq)+2
        num = size + sum((p*e-1)*z for e,z in zip(eq,kernels)) + weight*triple
        if plant == "mass" and all(eq):
            num += 1
        count = check_mass(num,p**3)
        group = {image for perm,image in stabilizer
                 if tuple(color[i] for i in perm)==color}
        need(count % len(group) == 0, "slot stabilizer divisibility")
        for d,e in zip(ds,eq):
            if (min(d,k-d)==0 and not e) or (min(d,k-d)==1 and e):
                need(count == 0, "forbidden pair")
        totals.append(count)
    need(p*(totals[0]+k*sum(totals[1:4])+k*(k-1)*totals[4]) == size,
         "triple normalization")
    return 48//len(stabilizer),size,totals


def matching_color(edge,p):
    x,y = sorted(edge)
    return x if y==p else (x+y)*((p+1)//2)%p


def small_triples():
    blocks = list(it.combinations(range(4),2))
    direct = Counter()
    for triple in it.product(blocks,repeat=3):
        cells = Counter(sum((i in s)<<j for j,s in enumerate(triple)) for i in range(4))
        direct[tuple(cells[i] for i in range(8)),tuple(matching_color(b,3) for b in triple)] += 1
    for m,h in shapes(2):
        need(orbit(2,m,h)[2] == [direct[m,c] for c in PATTERNS], "K4 triple census")


def cube_check(k,r,f,A,x,y,plant=None):
    left = sorted(set(A)-{x})
    right = sorted(set(range(k+r))-set(A)-{y})
    total = 0
    for image in it.permutations(right,r-1):
        pairs = [(x,y)]+list(zip(left,image))
        for bits in it.product(range(2),repeat=r):
            block = tuple(sorted(pair[b] for pair,b in zip(pairs,bits)))
            total += (-1)**sum(bits)*f(block)
    other = tuple(sorted(left+[y]))
    factor = factorial(k)//factorial(k-r+1)
    if plant == "cube":
        factor += 1
    need(total == factor*(f(tuple(sorted(A)))-f(other)), "marked cube identity")


def check_algebra(plant=None):
    small_triples()
    result = {}
    ntypes = 0
    for k in (2,4,6,10,12,16,18,22,28,30):
        p = k+1
        v = comb(2*k,k)
        n = volume = 0
        for m,h in shapes(k):
            multiplicity,size,_ = orbit(k,m,h,plant)
            n += multiplicity
            volume += multiplicity*size
        need(volume == v**3, "missing or overlapping triple orbits")
        need(n == sum((1+(t>0))*comb(k-2*t+3,3) for t in range(k//2+1)), "shape count")
        ntypes += n
        if k == 16:
            result["types16"] = n
        for r in range(1,k+1):
            scale = factorial(k)//factorial(k-r+1)
            need(scale%p != 0, "vanishing marked multiplier")
            actual = sum(comb(r-1,d)*(factorial(k-1)//comb(k-1,d))
                         for d in range(r))
            need(actual == scale*factorial(k-r), "injection count")
        color = lambda edge: matching_color(edge,p)
        for x in range(p+1):
            need({color((x,y)) for y in range(p+1) if x!=y} == set(range(p)), "factorization")
        for y in range(1,p):
            cube_check(k,2,color,(0,p),p,y,plant)
    result["typesAll"] = ntypes
    for r in (1,2,3,4):
        # The affine planes in F_2^3, pinned on the last 4-r points.
        blocks = list(it.combinations(range(4+r),r))
        planes = {s for s in blocks if reduce(xor, s+tuple(range(4+r,8)),0) == 0}
        for base in it.combinations(range(4+r),r-1):
            need(sum(set(base).issubset(s) for s in planes)==1, "derived plane")
        for A in sorted(planes):
            for x in A:
                for y in set(range(4+r))-set(A):
                    cube_check(4,r,lambda b:int(b in planes),A,x,y)
    return result


def calibrate(case):
    if case in ("mass","cube","control"):
        orbit(2,(2,0,0,0,0,0,0,2),1,case)
        cube_check(2,2,lambda e:matching_color(e,3),(0,3),3,1,case)
        if case != "control":
            raise RuntimeError("mutation survived")
    saved=list(map(starter,read("partition.json")))
    rows=read("tables.json")
    bits=masks()
    if case=="partition":
        saved[0]=saved[1]
    check_partition(saved)
    table=rows[0][367].copy()
    if case=="table":
        table[0]=table[1]
    validate_domain((saved[14],saved[0]),[table],bits)
    chosen=[table,rows[1][199],rows[4][163]]
    six=chosen+[[SCALE_MAP[16][x] for x in row] for row in chosen]
    if case=="collision":
        six[-1]=six[0]
    check_six(six)
    trace,_=join([[row] for row in six],True)
    need(trace[-1]==(0 if case=="exclusion" else 1),"compatible set cannot be excluded")
    if case=="control":
        print("CONTROL_OK")
    else:
        raise RuntimeError("mutation survived")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--self-test",nargs="?",const="table",
                        choices=("mass","cube","partition","table","collision","exclusion"))
    parser.add_argument("--control",action="store_true")
    parser.add_argument("--write-constants",action="store_true")
    parser.add_argument("--algebra-only",action="store_true")
    args=parser.parse_args()
    if args.self_test or args.control:
        calibrate(args.self_test or "control")
        return
    algebra=check_algebra()
    print("Three-block and marked-cube checks",algebra)
    if args.algebra_only:
        return
    check_files()
    saved=tuple(map(starter,read("partition.json")))
    need(check_partition(saved)==10,"saved partition")
    boundary=tuple(map(starter,read("boundary.json")))
    need(check_partition(boundary)==7 and saved[14] not in boundary,"boundary partition")
    catalog=[tuple(map(starter,c)) for c in read("census.json")]
    tests=load_tests()
    counts=check_catalog(catalog,tests)
    need(canonical(saved) in catalog,"blitz partition absent")
    jobs=[tuple(map(starter,pair)) for pair in read("tasks.json")]
    domains=read("tables.json")
    bits=masks()
    need(len(jobs)==len(domains)==49,"job count")
    inventory=(BASE/"inventory.txt").read_text().splitlines()
    need(len(inventory)==len(jobs),"inventory size")
    lookup={}
    for i,((m,n),d) in enumerate(zip(jobs,domains)):
        validate_domain((m,n),d,bits)
        digest=hashlib.sha256(json.dumps(d,separators=(',',':')).encode()).hexdigest()
        need(inventory[i]==f"{i} {len(d)} {digest}","changed table catalog")
        for u in range(1,17):
            a,b=scale(m,u),scale(n,u)
            lookup[a,b]=lookup[b,a]=(i,u)
    def get(center,s):
        result=[]
        for m in s:
            i,u=lookup[center,m]
            p=SCALE_MAP[u]
            result.append([[p[t] for t in row] for row in domains[i]])
        return result
    initial=get(saved[14],saved[:6])
    trace,_=join(initial,True)
    need(trace==[1,485,16001,32776,3259,12,0],"fixed star prefixes")
    print("Fixed star",trace)
    pos=get(saved[14],[saved[i] for i in (0,1,4,9,8,5)])
    positive,witness=join(pos,True)
    need(positive==[1,485,16001,33368,3696,19,1],"positive star prefixes")
    six=[d[b] for d,b in zip(pos,witness)]
    check_six(six)
    need(witness==[367,199,163,367,199,163],"witness positions")
    need([[list(TRIPLES[t]) for t in row] for row in six]==read("witness.json"),"explicit triples")
    print("Compatible star",positive,"indices",witness)
    for i,(center,s,ids) in enumerate(tests):
        cnt,_=join(get(center,s))
        need(cnt[-1]==0,f"compatible choice in exclusion {i}")
    print("Excluded stars",len(tests),"partition classes",sorted(counts.items()))
    for k in (2,4,6):
        result=small_cases(k)
        print("Two exchanges",k,result)
        reference={2:[0,1,1],4:[0,1,2,0,0],6:[0,6,288,480,192,72,0]}
        need(result==reference[k],"small color packing")
    values={"classes":len(catalog),"eight":counts[8],"ten":counts[10],
            "stars":len(tests),"jobs":len(jobs),"tables":sum(map(len,domains)),
            "five":trace[5],"six":positive[6]}
    values.update(algebra)
    print(json.dumps(values,sort_keys=True))
    if args.write_constants:
        obj={"script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             "constants":values}
        (BASE/"constants.json").write_text(json.dumps(obj,sort_keys=True,indent=2)+"\n")
    else:
        need(values==read("constants.json")["constants"],"constant drift")


if __name__=="__main__":
    try:
        main()
    except Violation as exc:
        print("VIOLATION:",exc)
        sys.exit(10)
