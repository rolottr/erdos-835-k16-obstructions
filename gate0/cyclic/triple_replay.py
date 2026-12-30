"""Cross-check every ordered triple type and named-colour multiplicity."""
import sys
from collections import defaultdict
from hashlib import sha256
from math import comb, factorial, prod, isqrt


def check(ok, label):
    if not ok:
        print("VIOLATION:", label)
        sys.exit(10)


def pack(m):
    return sum(x << (5*i) for i,x in enumerate(m))


def multiply(a,b):
    # All individual exponents stay <= 30, so packed addition has no carries.
    out = defaultdict(int)
    for i,x in a.items():
        for j,y in b.items():
            out[i+j] += x*y
    return out


def discriminant():
    x = [1 << (5*i) for i in range(8)]
    a = {x[0]+x[3]:1, x[1]+x[2]:-1}
    b = {x[0]+x[7]:1, x[3]+x[4]:1, x[1]+x[6]:-1, x[2]+x[5]:-1}
    c = {x[4]+x[7]:1, x[5]+x[6]:-1}
    delta = multiply(b,b)
    for i,v in multiply(a,c).items():
        delta[i] -= 4*v
    return delta


def summary(k, rows):
    h = sha256()
    for i,row in sorted(rows.items()):
        h.update((" ".join(map(str,(i,*row)))+"\n").encode())
    print(k,len(rows),h.hexdigest())


def ordered(k,poly,mutate=False):
    p = k+1
    v = comb(2*k,k)
    volume = 0
    rows = {}
    for key,j in poly.items():
        m = [(key >> (5*i)) & 31 for i in range(8)]
        n = factorial(2*k)//prod(map(factorial,m))
        volume += n
        d = (m[1]+m[5],m[1]+m[3],m[2]+m[3])
        z = [(-1)**i * (n//comb(k,i)) for i in d]
        abc = n-sum(z)+2*j*v
        aab = [abc+p*(i-j*v) for i in z]
        aaa = n+k*sum(z)+k*(k-1)*j*v
        nums = [aaa,*aab,abc]
        if mutate:
            nums[0] -= 1
        check(all(x>=0 and x%p**3==0 for x in nums), "ordered triple numerator")
        rows[key] = (j,*(x//p**3 for x in nums))
    check(volume==v**3,"orbit volume")
    return rows


def expand(k):
    import verify_835_r1 as main
    rows = {}
    for m,j in main.shapes(k):
        _,_,counts = main.orbit(k,m,j)
        pair = dict(zip(main.SLOTS,counts[1:4]))
        for perm,image in main.ACTIONS:
            out = [0]*8
            for src,dst in enumerate(image):
                out[dst] = m[src]
            values = [pair[tuple(sorted((perm[i],perm[l])))] for i,l in main.SLOTS]
            value = (j,counts[0],*values,counts[-1])
            check(rows.setdefault(pack(out),value)==value, "inconsistent orbit")
    return rows


def main():
    mode, = sys.argv[1:]
    if mode in ("--self-test","--control"):
        rows = ordered(2,discriminant(),mode=="--self-test")
        check(len(rows)==12,"boundary")
        print("CONTROL_OK")
        return
    if mode not in ("--dense","--expanded"):
        sys.exit("expected --dense or --expanded")
    poly = {0:1}
    delta = discriminant()
    for k in range(2,31,2):
        if mode=="--dense":
            poly = multiply(poly,delta)
        if all((k+1)%d for d in range(2,isqrt(k+1)+1)):
            summary(k,ordered(k,poly) if mode=="--dense" else expand(k))


if __name__=="__main__":
    main()
