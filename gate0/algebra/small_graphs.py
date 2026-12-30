"""Direct checks of small Johnson colourings and the recursive Johnson bound."""
from itertools import combinations
from math import comb


def build(k):
    V = [sum(1 << i for i in c) for c in combinations(range(2 * k), k)]
    adj = [[] for _ in V]
    for i in range(len(V)):
        a = V[i]
        for j in range(i + 1, len(V)):
            if bin(a & V[j]).count('1') == k - 1:
                adj[i].append(j)
                adj[j].append(i)
    return V, adj


def k_colourable(V, adj, K, node_limit):
    N = len(V)
    col = [-1] * N
    used = [0] * N
    nodes = [0]
    k = K - 1
    # pre-colour a clique: the k-subsets of {0,...,k}
    clique = [i for i, a in enumerate(V) if a & ~((1 << (k + 1)) - 1) == 0]
    if len(clique) != K:
        raise ValueError("invalid initial clique")
    remaining = []
    for i in range(N):
        if i in clique:
            c = clique.index(i)
            col[i] = c
            for u in adj[i]:
                used[u] |= 1 << c
        else:
            remaining.append(i)
    full = (1 << K) - 1

    def bt():
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise TimeoutError
        if not remaining:
            return True
        bestv = -1
        bestc = K + 1
        bestav = 0
        for v in remaining:
            av = ~used[v] & full
            c = av.bit_count()
            if c == 0:
                return False
            if c < bestc:
                bestv, bestc, bestav = v, c, av
                if c == 1:
                    break
        remaining.remove(bestv)
        av = bestav
        while av:
            bit = av & -av
            av ^= bit
            col[bestv] = bit.bit_length() - 1
            # only uncoloured neighbours that do not already carry this colour bit are changed,
            # and the undo below clears exactly these.  (An earlier XOR-undo also cleared bits that
            # a neighbour had received from another vertex of the same colour -> false answers.)
            changed = [u for u in adj[bestv] if col[u] < 0 and not (used[u] & bit)]
            for u in changed:
                used[u] |= bit
            if bt():
                return True
            for u in changed:
                used[u] &= ~bit
            col[bestv] = -1
        remaining.append(bestv)
        return False

    try:
        res = bt()
    except TimeoutError:
        res = None
    return res, col[:], nodes[0]


def has_property(V, adj, col, k):
    """every (k+1)-set contains all k+1 colours among its k-subsets, and colouring is proper"""
    n = 2 * k
    for i in range(len(V)):
        for j in adj[i]:
            if col[i] == col[j]:
                return False, 'adjacent vertices share colour'
    for A in combinations(range(n), k + 1):
        mask = sum(1 << i for i in A)
        seen = set()
        for i, a in enumerate(V):
            if a & ~mask == 0:
                seen.add(col[i])
        if len(seen) != k + 1:
            return False, 'some (k+1)-set misses a colour'
    return True, 'ok'


def k_colourable_naive(V, adj, K, node_limit):
    """independent second implementation: fixed vertex order, first fit, no heuristics"""
    N = len(V)
    col = [-1] * N
    nodes = [0]

    def ok(v, c):
        return all(col[u] != c for u in adj[v])

    def bt(v):
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise TimeoutError
        if v == N:
            return True
        for c in range(K):
            if ok(v, c):
                col[v] = c
                if bt(v + 1):
                    return True
                col[v] = -1
        return False

    try:
        return bt(0), col[:], nodes[0]
    except TimeoutError:
        return None, col[:], nodes[0]


def johnson_bound(n, d, w):
    """the Lean definition johnsonBound (FormalConjectures/ErdosProblems/835.lean)"""
    if w == 0 or n == 0:
        return 1
    if 2 * w < d:
        return 1
    return (n * johnson_bound(n - 1, d, w - 1)) // w


def is_prime(m):
    return m >= 2 and all(m % a for a in range(2, int(m ** 0.5) + 1))



def main():
    for k in range(2, 6):
        vertices, adj = build(k)
        for solve in (k_colourable, k_colourable_naive) if k <= 4 else (k_colourable,):
            result, colours, nodes = solve(vertices, adj, k + 1, 2000000)
            if result is not (k == 2):
                raise ValueError(f"{solve.__name__} returned {result} at k={k}")
            if result:
                if not has_property(vertices, adj, colours, k)[0]:
                    raise ValueError("invalid positive control")
                colours[0] = colours[adj[0][0]]
                if has_property(vertices, adj, colours, k)[0]:
                    raise ValueError("undetected adjacent colour collision")
            print(solve.__name__, k, result, nodes)
    for k in range(3, 400):
        excluded = comb(2 * k, k) > (k + 1) * johnson_bound(2 * k, 4, k)
        if excluded == is_prime(k + 1):
            raise ValueError(f"Johnson sieve mismatch at {k}")
    print("Johnson sieve agrees with composite k+1 for 3 through 399")


if __name__ == "__main__":
    main()
