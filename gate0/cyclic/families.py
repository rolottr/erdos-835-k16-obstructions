"""List partitions with exactly q strong starters using distance-first generation."""
from itertools import combinations
import sys

edges = list(combinations(range(1,17),2))
edge = {e:1<<i for i,e in enumerate(edges)}
full = (1<<120)-1
pattern = sum(edge[x,17-x] for x in range(1,9))


def build(d=1,used=1,m=0):
    if d==9:
        yield m
        return
    for x in range(1,17):
        y=(x+d)%17
        b=(1<<x)|(1<<y)
        if not b & used:
            yield from build(d+1,used|b,m|edge[min(x,y),max(x,y)])


def unpack(m):
    return [e for e in edges if edge[e]&m]


def strong(m):
    return len({0}|{(x+y)%17 for x,y in unpack(m)})==9


def rotate(m,u):
    return sum(edge[tuple(sorted((u*x%17,u*y%17)))] for x,y in unpack(m))


def main(target):
    all_starters=sorted(build())
    strongs=[s for s in all_starters if strong(s)]
    others=[s for s in all_starters if not strong(s)]
    by_edge={1<<i:[] for i in range(120)}
    for m in others:
        for e in unpack(m):
            by_edge[edge[e]].append(m)
    neighbors=[sum(1<<j for j,t in enumerate(strongs) if not s&t) for s in strongs]
    count=0
    covers=[]
    def extend(free,tail):
        if not free:
            covers.append(tuple(sorted(tail)))
            return
        for m in by_edge[free&-free]:
            if free&m==m:
                extend(free^m,tail+[m])
    def search(pool,free,selected):
        nonlocal count
        need=target-len(selected)
        if need==0:
            count+=1
            extend(free,selected)
            return
        remain=pool
        order=[]
        classes=0
        while pool:
            classes+=1
            q=pool
            while q:
                bit=q&-q
                i=bit.bit_length()-1
                pool^=bit
                q=(q^bit)&~neighbors[i]
                if classes>=need: order.append(i)
        if classes<need:
            return
        for i in reversed(order):
            b=1<<i
            remain^=b
            search(remain&neighbors[i],free^strongs[i],selected+[strongs[i]])
    first={min(rotate(m,u) for u in range(1,17)) for m in strongs}
    for i,m in enumerate(strongs):
        if m in first: search(neighbors[i],full^m,[m])
    print("anchored cliques",count,"partitions",len(covers),flush=True)
    with open(f"covers{target}.txt","w") as f:
        for t in sorted(set(covers)):
            print(*t,file=f)


if __name__=="__main__":
    main(int(sys.argv[1]))
