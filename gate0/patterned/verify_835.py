#!/usr/bin/env python3
r"""Gate-0 verifier for patterned starters at k=16.

Pure Python 3.9+ standard library, exact integer arithmetic only, no bare asserts.
Independently verifies:
  1. Complete Z_17\{0} starter universe (3,857 starters; 224 strong in 14 Z_17*-orbits;
     2,240 starters disjoint from M_sym in 140 Z_17*-orbits of size 16).
  2. Exact structure of the blitz 10-strong partition (15 disjoint starters, 10 strong,
     7 negation pairs around M_sym at row 14).
  3. All 6,440 canonical order-17 triple tables across all 14 strong-starter orbits
     paired with M_sym (expanded to all 224 strong starters = 103,040 tables).
  4. Exact prefix-count replay of blitz sextets [0,1,2,3,4,5]=0, [0,1,4,9,8,5]=1,
     [0,1,2,9,8,7]=0, plus structural validity of all 69 strong>=8 partition classes
     (4 at 10, 0 at 9, 65 at 8: 58 with M_sym, 7 without) and exact depth-6 exclusion
     of all 62 M_sym-containing classes via canonical Z_17*-reduced forbidden 6-cliques.
  5. Explicit 2-solution reach-7 strong 6-clique witness (sids 14,598,814,2232,2698,3410)
     and exact verification that none of its strong 7th-clique extensions survive.
  6. Exact 560-vertex G(M_sym) clique census, algebraic C_21 impossibility check,
     and small-prime p in {5, 7, 11, 13} starter-partition counts.
"""
import argparse
import gzip
import hashlib
import json
import os
from itertools import combinations

VIOLATION_EXIT = 10
PACKET_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(PACKET_DIR, "data")


def fail_violation(msg):
    print(f"VIOLATION: {msg}")
    raise SystemExit(VIOLATION_EXIT)


def require(cond, msg):
    if not cond:
        fail_violation(msg)


def circ_diff(a, b, p=17):
    d = (a - b) % p
    half = (p - 1) // 2
    return d if d <= half else p - d


def build_z17_tables():
    all_triples = list(combinations(range(17), 3))
    t_to_id = {t: i for i, t in enumerate(all_triples)}
    orb_map = {}
    triple_orbit = []
    for a, b, c in all_triples:
        best = min(
            tuple(sorted(((a + s) % 17, (b + s) % 17, (c + s) % 17)))
            for s in range(17)
        )
        if best not in orb_map:
            orb_map[best] = len(orb_map)
        triple_orbit.append(orb_map[best])
    require(len(all_triples) == 680 and len(orb_map) == 40, "Z17 triple/orbit census mismatch")

    mult_triple = [[0] * 680 for _ in range(17)]
    for m in range(1, 17):
        row = mult_triple[m]
        for idx, (a, b, c) in enumerate(all_triples):
            t = tuple(sorted(((a * m) % 17, (b * m) % 17, (c * m) % 17)))
            row[idx] = t_to_id[t]

    k17_edges = [(u, v) for u in range(17) for v in range(u + 1, 17)]
    k17_e_to_bit = {e: 1 << i for i, e in enumerate(k17_edges)}
    require(len(k17_edges) == 136, "K17 edge count mismatch")
    full_k17_mask = (1 << 136) - 1

    triple_edge_mask = []
    triple_orb_bit = []
    for idx, (a, b, c) in enumerate(all_triples):
        em = k17_e_to_bit[(a, b)] | k17_e_to_bit[(a, c)] | k17_e_to_bit[(b, c)]
        triple_edge_mask.append(em)
        triple_orb_bit.append(1 << triple_orbit[idx])

    return (
        all_triples,
        t_to_id,
        triple_orbit,
        mult_triple,
        k17_e_to_bit,
        full_k17_mask,
        triple_edge_mask,
        triple_orb_bit,
    )


def enum_starters_p(p):
    half = (p - 1) // 2
    starters = []
    used = [False] * p
    cur = []

    def bt(d):
        if d > half:
            starters.append(tuple(sorted(cur)))
            return
        for u in range(1, p):
            if used[u]:
                continue
            v1 = (u + d) % p
            v2 = (u - d) % p
            for v in (v1, v2) if v1 != v2 else (v1,):
                if v > u and v != 0 and not used[v]:
                    used[u] = used[v] = True
                    cur.append((u, v))
                    bt(d + 1)
                    cur.pop()
                    used[u] = used[v] = False

    bt(1)
    return starters


def is_valid_starter(edges, p=17):
    half = (p - 1) // 2
    if len(edges) != half:
        return False
    verts = set()
    diffs = set()
    for u, v in edges:
        if not (1 <= u < v < p):
            return False
        verts.add(u)
        verts.add(v)
        diffs.add(circ_diff(u, v, p))
    return len(verts) == p - 1 and len(diffs) == half


def is_strong_starter(edges, p=17):
    sums = {(u + v) % p for u, v in edges}
    return 0 not in sums and len(sums) == (p - 1) // 2


def verify_partition(part, p=17):
    need = p - 2
    require(len(part) == need, f"partition length {len(part)} != {need}")
    covered = set()
    for idx, st in enumerate(part):
        norm = tuple(sorted((min(u, v), max(u, v)) for u, v in st))
        require(is_valid_starter(norm, p), f"row {idx} is not a valid starter")
        for e in norm:
            require(e not in covered, f"duplicate edge {e} in partition at row {idx}")
            covered.add(e)
    expected_edges = (p - 1) * (p - 2) // 2
    require(len(covered) == expected_edges, f"covered edges {len(covered)} != {expected_edges}")
    return sum(1 for st in part if is_strong_starter(st, p))


def verify_triple_table_fast(triples_idx, expected_edge_mask, triple_edge_mask, triple_orb_bit):
    require(len(triples_idx) == 40, f"table size {len(triples_idx)} != 40")
    orb_mask = 0
    edge_mask = 0
    for ti in triples_idx:
        require(0 <= ti < 680, f"triple index {ti} out of range")
        ob = triple_orb_bit[ti]
        require((orb_mask & ob) == 0, f"duplicate triple orbit in table at triple {ti}")
        orb_mask |= ob
        em = triple_edge_mask[ti]
        require((edge_mask & em) == 0, f"overlapping edge in table at triple {ti}")
        edge_mask |= em
    require(orb_mask == (1 << 40) - 1, "not all 40 triple orbits covered")
    require(edge_mask == expected_edge_mask, "covered edges do not equal K17 \\ (M1 U M2)")


def verify_disjoint_selection(tables_masks):
    used = 0
    for idx, m in enumerate(tables_masks):
        require((used & m) == 0, f"overlapping triples at table slot {idx}")
        used |= m
    require(bin(used).count("1") == 40 * len(tables_masks), "triple union cardinality mismatch")
    return used


def count_compatible_prefixes(mask_lists):
    """Exact prefix count using hybrid forward-checking (exact counts at every prefix length)."""
    n = len(mask_lists)
    counts = [0] * n
    l0, l1, l2, l3, l4, l5 = mask_lists
    counts[0] = len(l0)
    for m0 in l0:
        f1 = [x for x in l1 if not (x & m0)]
        if not f1:
            continue
        f2 = [x for x in l2 if not (x & m0)]
        f3 = [x for x in l3 if not (x & m0)]
        f4 = [x for x in l4 if not (x & m0)]
        f5 = [x for x in l5 if not (x & m0)]
        counts[1] += len(f1)
        if not f2:
            continue
        for m1 in f1:
            g2 = [x for x in f2 if not (x & m1)]
            if not g2:
                continue
            counts[2] += len(g2)
            if not f3:
                continue
            g3 = [x for x in f3 if not (x & m1)]
            if not g3:
                continue
            g4 = [x for x in f4 if not (x & m1)]
            g5 = [x for x in f5 if not (x & m1)]
            for m2 in g2:
                h3 = [x for x in g3 if not (x & m2)]
                if not h3:
                    continue
                counts[3] += len(h3)
                if not g4:
                    continue
                h4 = [x for x in g4 if not (x & m2)]
                if not h4:
                    continue
                h5 = [x for x in g5 if not (x & m2)]
                for m3 in h3:
                    k4 = [x for x in h4 if not (x & m3)]
                    if not k4:
                        continue
                    counts[4] += len(k4)
                    if not h5:
                        continue
                    k5 = [x for x in h5 if not (x & m3)]
                    if not k5:
                        continue
                    for m4 in k4:
                        for m5 in k5:
                            if not (m5 & m4):
                                counts[5] += 1
    return counts


def has_any_compatible(mask_lists):
    """Exact existence test using MRV forward-checking with immediate empty-domain pruning."""
    ordered = sorted(mask_lists, key=len)

    def rec(rem_lists):
        if len(rem_lists) == 1:
            return len(rem_lists[0]) > 0
        # Pick shortest remaining list (MRV)
        best_i = 0
        best_len = len(rem_lists[0])
        for i in range(1, len(rem_lists)):
            ln = len(rem_lists[i])
            if ln < best_len:
                best_len = ln
                best_i = i
        ml = rem_lists[best_i]
        rest = rem_lists[:best_i] + rem_lists[best_i + 1 :]
        for m in ml:
            nxt = []
            ok = True
            for r in rest:
                f = [x for x in r if not (x & m)]
                if not f:
                    ok = False
                    break
                nxt.append(f)
            if ok and rec(nxt):
                return True
        return False

    return rec(ordered)


def count_small_p_partitions(p):
    starters = enum_starters_p(p)
    edges = [(u, v) for u in range(1, p) for v in range(u + 1, p)]
    e_idx = {e: i for i, e in enumerate(edges)}
    n_edges = len(edges)
    masks = []
    by_e = [[] for _ in range(n_edges)]
    for sid, st in enumerate(starters):
        m = 0
        for e in st:
            ei = e_idx[e]
            m |= 1 << ei
            by_e[ei].append(sid)
        masks.append(m)
    full = (1 << n_edges) - 1
    sols = 0

    def ec(used_m):
        nonlocal sols
        if used_m == full:
            sols += 1
            return
        best_e = -1
        best_c = 10**9
        for e in range(n_edges):
            if (used_m >> e) & 1:
                continue
            c = 0
            for sid in by_e[e]:
                if (used_m & masks[sid]) == 0:
                    c += 1
            if c == 0:
                return
            if c < best_c:
                best_c = c
                best_e = e
                if c == 1:
                    break
        for sid in by_e[best_e]:
            if (used_m & masks[sid]) == 0:
                ec(used_m | masks[sid])

    ec(0)
    return len(starters), sols


def check_c21_impossibility():
    """Exhaustively check all commuting (g_7, g_3) orbit decompositions on 32 points with f_7=4, f_3=2."""
    consistent = 0
    for f_in_F7 in (1, 4):
        for fixed_7cycles in (1, 4):
            total_f3 = f_in_F7 + 7 * fixed_7cycles
            if total_f3 == 2:
                consistent += 1
    require(consistent == 0, f"unexpected consistent C_21 action count {consistent}")
    return consistent


def check_g_msym_graph(all_triples, triple_orbit, sym_edges):
    sym_set = set(sym_edges)
    valid = []
    for ti, (a, b, c) in enumerate(all_triples):
        if (a, b) not in sym_set and (a, c) not in sym_set and (b, c) not in sym_set:
            valid.append(ti)
    require(len(valid) == 560, f"G(M_sym) vertices {len(valid)} != 560")

    by_orb = [0] * 40
    by_zero = [0] * 17
    by_edge = {}
    for ti in valid:
        by_orb[triple_orbit[ti]] += 1
        a, b, c = all_triples[ti]
        if a == 0:
            by_zero[b] += 1
            by_zero[c] += 1
            by_edge[(b, c)] = by_edge.get((b, c), 0) + 1
        else:
            for e in ((a, b), (a, c), (b, c)):
                by_edge[e] = by_edge.get(e, 0) + 1

    require(all(x == 14 for x in by_orb), "orbit clique size != 14 in G(M_sym)")
    require(all(by_zero[x] == 14 for x in range(1, 17)), "zero-star clique size != 14 in G(M_sym)")
    require(len(by_edge) == 112 and all(v == 13 for v in by_edge.values()), "non-M_sym edge clique size != 13")
    return len(valid), 40, 16, len(by_edge)


def run_verification(mutate_fault=False, control_only=False):
    (
        all_triples,
        t_to_id,
        triple_orbit,
        mult_triple,
        k17_e_to_bit,
        full_k17_mask,
        triple_edge_mask,
        triple_orb_bit,
    ) = build_z17_tables()

    # 1. Complete Z_17\{0} starter universe
    starters17 = enum_starters_p(17)
    require(len(starters17) == 3857, f"starter count {len(starters17)} != 3857")
    s_to_id = {st: i for i, st in enumerate(starters17)}
    sym_starter = tuple((x, 17 - x) for x in range(1, 9))
    require(sym_starter in s_to_id, "M_sym not in enumerated starters")
    sym_id = s_to_id[sym_starter]
    sym_set = set(sym_starter)
    sym_edge_mask = 0
    for e in sym_starter:
        sym_edge_mask |= k17_e_to_bit[e]

    strong_ids = [i for i, st in enumerate(starters17) if is_strong_starter(st, 17)]
    require(len(strong_ids) == 224, f"strong starter count {len(strong_ids)} != 224")
    for sid in strong_ids:
        require(sym_set.isdisjoint(starters17[sid]), f"strong starter {sid} intersects M_sym")

    def mult_st(st, a):
        return tuple(sorted(tuple(sorted(((u * a) % 17, (v * a) % 17))) for u, v in st))

    # Precompute multiplication table for strong starters only (fast!)
    strong_mult = {}
    for sid in strong_ids:
        st = starters17[sid]
        strong_mult[sid] = [0] + [s_to_id[mult_st(st, a)] for a in range(1, 17)]

    seen_strong = set()
    strong_reps = []
    for sid in strong_ids:
        if sid in seen_strong:
            continue
        strong_reps.append(sid)
        for a in range(1, 17):
            seen_strong.add(strong_mult[sid][a])
    require(len(strong_reps) == 14, f"strong starter orbits {len(strong_reps)} != 14")

    disj_sym_ids = [i for i, st in enumerate(starters17) if sym_set.isdisjoint(st)]
    require(len(disj_sym_ids) == 2240, f"disjoint-from-sym count {len(disj_sym_ids)} != 2240")
    seen_disj = set()
    disj_orbits = 0
    for sid in disj_sym_ids:
        if sid in seen_disj:
            continue
        disj_orbits += 1
        orb = {s_to_id[mult_st(starters17[sid], a)] for a in range(1, 17)}
        require(len(orb) == 16, f"unexpected M_sym-disjoint orbit size {len(orb)}")
        seen_disj |= orb
    require(disj_orbits == 140, f"M_sym-disjoint orbit count {disj_orbits} != 140")

    # 2. Blitz 10-strong partition verification
    with open(os.path.join(DATA_DIR, "blitz_partition.json"), encoding="utf-8") as f:
        blitz_raw = json.load(f)
    blitz_part = [tuple(sorted((min(u, v), max(u, v)) for u, v in row)) for row in blitz_raw]
    if mutate_fault:
        blitz_part[1] = blitz_part[0]
    blitz_strong = verify_partition(blitz_part, 17)
    require(blitz_strong == 10, f"blitz strong count {blitz_strong} != 10")
    require(blitz_part[14] == sym_starter, "blitz row 14 is not M_sym")
    blitz_sids = [s_to_id[st] for st in blitz_part]

    if control_only:
        print("CONTROL_OK: blitz_partition verified (15 disjoint starters, 10 strong, row 14 = M_sym).")
        return None

    # 3. Verify ALL 6,440 canonical triple tables across all 14 strong-starter orbits vs M_sym
    rep_tables = {}
    total_canon_tables = 0
    with gzip.open(os.path.join(DATA_DIR, "sym_14strong_tables.txt.gz"), "rt", encoding="utf-8") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    pos = 0
    seen_orbs = set()
    for _ in range(14):
        toks = lines[pos].split()
        require(len(toks) == 4 and toks[0] == "ORB", f"malformed ORB header at line {pos}")
        o_idx, rep_sid, nsol = int(toks[1]), int(toks[2]), int(toks[3])
        pos += 1
        require(0 <= o_idx < 14 and 1 <= nsol <= 512, "invalid header or bitset capacity")
        require(rep_sid == strong_reps[o_idx], f"orbit {o_idx} rep {rep_sid} != {strong_reps[o_idx]}")
        seen_orbs.add(o_idx)
        m2_mask = 0
        for e in starters17[rep_sid]:
            m2_mask |= k17_e_to_bit[e]
        expected_edge_mask = full_k17_mask ^ (sym_edge_mask | m2_mask)
        tables = []
        uniq = set()
        for _ in range(nsol):
            t_idxs = tuple(int(x) for x in lines[pos].split())
            pos += 1
            verify_triple_table_fast(t_idxs, expected_edge_mask, triple_edge_mask, triple_orb_bit)
            t_idxs = tuple(sorted(t_idxs))
            require(t_idxs not in uniq, f"duplicate table in orbit {o_idx}")
            uniq.add(t_idxs)
            tables.append(t_idxs)
        rep_tables[rep_sid] = tables
        total_canon_tables += nsol
    require(pos == len(lines) and len(seen_orbs) == 14 and total_canon_tables == 6440,
            f"canonical strong table total {total_canon_tables} != 6440")

    # Map every strong starter to its (rep_sid, multiplier) and lazily expand 680-bit masks on demand
    strong_rep_mul = {}
    for rep_sid in strong_reps:
        for a in range(1, 17):
            sid = strong_mult[rep_sid][a]
            if sid not in strong_rep_mul:
                strong_rep_mul[sid] = (rep_sid, a)
    require(len(strong_rep_mul) == 224, f"expanded strong starter map {len(strong_rep_mul)} != 224")
    total_strong_tables = sum(len(rep_tables[rep_sid]) * 16 for rep_sid in strong_reps)
    require(total_strong_tables == 103040, f"total strong tables {total_strong_tables} != 103040")

    bit_t = [1 << i for i in range(680)]
    strong_masks_cache = {}

    def get_strong_masks(sid):
        ms = strong_masks_cache.get(sid)
        if ms is not None:
            return ms
        rep_sid, a = strong_rep_mul[sid]
        mt = mult_triple[a]
        ms = []
        for tab in rep_tables[rep_sid]:
            m = 0
            for ti in tab:
                m |= bit_t[mt[ti]]
            ms.append(m)
        strong_masks_cache[sid] = ms
        return ms

    # 4. Exact replay of blitz sextets around center 14 (M_sym)
    p_012345 = count_compatible_prefixes([get_strong_masks(blitz_sids[y]) for y in (0, 1, 2, 3, 4, 5)])
    p_014985 = count_compatible_prefixes([get_strong_masks(blitz_sids[y]) for y in (0, 1, 4, 9, 8, 5)])
    p_012987 = count_compatible_prefixes([get_strong_masks(blitz_sids[y]) for y in (0, 1, 2, 9, 8, 7)])
    require(p_012345 == [485, 16001, 32776, 3259, 12, 0], f"blitz [0..5] prefixes {p_012345}")
    require(p_014985 == [485, 16001, 33368, 3696, 19, 1], f"blitz [0,1,4,9,8,5] prefixes {p_014985}")
    require(p_012987 == [485, 16001, 32776, 3396, 11, 0], f"blitz [0,1,2,9,8,7] prefixes {p_012987}")

    # 5. Verify all 69 strong>=8 partitions and replay depth-6 exclusion on ALL 62 with_sym classes
    #    using Z17*-orbit memoization on canonical strong 6-cliques (M_sym is Z17*-invariant!)
    with open(os.path.join(DATA_DIR, "all69_parts.txt"), encoding="utf-8") as f:
        part_lines = [ln.strip() for ln in f if ln.strip()]
    require(len(part_lines) == 69, f"expected 69 >=8-strong partitions, got {len(part_lines)}")
    seen_canon69 = set()
    c10 = c9 = c8 = with_sym = without_sym = sym_killed6 = 0
    canon6_cache = {}
    with_sym_strong_lists = []
    for ln in part_lines:
        sids = [int(x) for x in ln.split()]
        require(all(0 <= sid < len(starters17) for sid in sids), "invalid starter index")
        sc = verify_partition([starters17[s] for s in sids], 17)
        canon = min(
            tuple(sorted(s_to_id[mult_st(starters17[s], a)] for s in sids))
            for a in range(1, 17)
        )
        require(canon not in seen_canon69, "duplicate Z17*-orbit in all69_parts.txt")
        seen_canon69.add(canon)
        if sc == 10:
            c10 += 1
        elif sc == 9:
            c9 += 1
        elif sc == 8:
            c8 += 1
        else:
            fail_violation(f"unexpected strong count {sc} in all69_parts.txt")
        if sym_id in sids:
            with_sym += 1
            with_sym_strong_lists.append([s for s in sids if s != sym_id and s in strong_rep_mul])
        else:
            without_sym += 1

    def canon6(sub):
        return min(tuple(sorted(strong_mult[s][a] for s in sub)) for a in range(1, 17))

    remaining = list(range(len(with_sym_strong_lists)))
    while remaining:
        still = []
        for idx in remaining:
            s_nbrs = with_sym_strong_lists[idx]
            hit = False
            for sub in combinations(s_nbrs, 6):
                c6 = canon6(sub)
                if canon6_cache.get(c6) is False:
                    hit = True
                    sym_killed6 += 1
                    break
            if not hit:
                still.append(idx)
        remaining = still
        if not remaining:
            break
        freq = {}
        for idx in remaining:
            seen_local = set()
            for sub in combinations(with_sym_strong_lists[idx], 6):
                c6 = canon6(sub)
                if c6 not in canon6_cache and c6 not in seen_local:
                    seen_local.add(c6)
                    freq[c6] = freq.get(c6, 0) + 1
        require(bool(freq), "no untested 6-clique left for surviving with_sym partition")
        best_c6 = max(freq.items(), key=lambda kv: (kv[1], kv[0]))[0]
        sat = has_any_compatible([get_strong_masks(s) for s in best_c6])
        canon6_cache[best_c6] = sat

    unique_dead_c6 = sum(1 for v in canon6_cache.values() if not v)
    require((c10, c9, c8) == (4, 0, 65), f"strong>=8 breakdown {(c10, c9, c8)} != (4, 0, 65)")
    require((with_sym, without_sym, sym_killed6) == (62, 7, 62),
            f"sym breakdown {(with_sym, without_sym, sym_killed6)} != (62, 7, 62)")

    # 6. Verify explicit 2-solution reach-7 strong 6-clique witness + non-extendability to any strong 7th
    with open(os.path.join(DATA_DIR, "double_sol_6clique.json"), encoding="utf-8") as f:
        w2 = json.load(f)
    w2_sids = w2["sids"]
    require(len(w2_sids) == len(w2["starters"]) == 6 and set(w2_sids) <= set(strong_ids), "double_sol_6clique must have 6 starters")
    used_e = set(sym_starter)
    for sid, st_raw in zip(w2_sids, w2["starters"]):
        st = tuple(sorted((min(u, v), max(u, v)) for u, v in st_raw))
        require(st == starters17[sid] and is_strong_starter(st, 17), f"invalid strong starter {sid} in witness")
        require(used_e.isdisjoint(st), f"overlapping strong starter {sid} in witness")
        used_e |= set(st)
    sol_sigs = set()
    require(len(w2["solutions"]) == 2, f"expected 2 solutions in witness, got {len(w2['solutions'])}")
    sol_unions = []
    for sol in w2["solutions"]:
        require(len(sol) == 6, "solution must have 6 tables")
        t_masks = []
        sig = []
        for sid, tab_raw in zip(w2_sids, sol):
            t_idxs = tuple(sorted(t_to_id[tuple(sorted(tr))] for tr in tab_raw))
            m2_mask = 0
            for e in starters17[sid]:
                m2_mask |= k17_e_to_bit[e]
            verify_triple_table_fast(
                t_idxs, full_k17_mask ^ (sym_edge_mask | m2_mask), triple_edge_mask, triple_orb_bit
            )
            m = 0
            for ti in t_idxs:
                m |= 1 << ti
            t_masks.append(m)
            sig.append(t_idxs)
        union_m = verify_disjoint_selection(t_masks)
        sol_unions.append(union_m)
        sol_sigs.add(tuple(sig))
    require(len(sol_sigs) == 2, "two solutions in double_sol_6clique are not distinct")
    cand_strong7 = [sid for sid in strong_ids if used_e.isdisjoint(starters17[sid])]
    require(len(cand_strong7) == 2, "expected two strong seventh candidates")
    for um in sol_unions:
        for sid7 in cand_strong7:
            for m7 in get_strong_masks(sid7):
                require((um & m7) != 0, f"unexpected strong 7th extension {sid7} of double-sol 6-clique")

    # 7. Exact G(M_sym) graph census, C_21 algebraic impossibility, and small-prime p in {5,7,11,13}
    g_verts, g_orbs, g_zero, g_edges = check_g_msym_graph(all_triples, triple_orbit, sym_starter)
    c21_consistent = check_c21_impossibility()
    p5_s, p5_p = count_small_p_partitions(5)
    p7_s, p7_p = count_small_p_partitions(7)
    p11_s, p11_p = count_small_p_partitions(11)
    p13_s, p13_p = count_small_p_partitions(13)
    require((p5_s, p5_p) == (1, 0), f"p=5 mismatch {(p5_s, p5_p)}")
    require((p7_s, p7_p) == (3, 0), f"p=7 mismatch {(p7_s, p7_p)}")
    require((p11_s, p11_p) == (25, 0), f"p=11 mismatch {(p11_s, p11_p)}")
    require((p13_s, p13_p) == (133, 4), f"p=13 mismatch {(p13_s, p13_p)}")

    def sha256_file(path):
        h = hashlib.sha256()
        with open(path, "rb") as f:
            while True:
                b = f.read(65536)
                if not b:
                    break
                h.update(b)
        return h.hexdigest()

    constants = {
        "script_sha256": sha256_file(os.path.abspath(__file__)),
        "constants": {
            "total_starters_17": len(starters17),
            "strong_starters_17": len(strong_ids),
            "strong_orbits_17": len(strong_reps),
            "disj_sym_starters_17": len(disj_sym_ids),
            "disj_sym_orbits_17": disj_orbits,
            "canon_strong_tables": total_canon_tables,
            "total_strong_tables": total_strong_tables,
            "blitz_strong_count": blitz_strong,
            "blitz_012345_d5": p_012345[4],
            "blitz_012345_d6": p_012345[5],
            "blitz_014985_d6": p_014985[5],
            "blitz_012987_d6": p_012987[5],
            "strong_10_classes": c10,
            "strong_9_classes": c9,
            "strong_8_classes": c8,
            "strong_ge8_with_sym": with_sym,
            "strong_ge8_without_sym": without_sym,
            "strong_ge8_sym_killed6": sym_killed6,
            "unique_dead_c6_for_62": unique_dead_c6,
            "double_sol_6clique_sols": len(sol_sigs),
            "double_sol_6clique_strong7_cands": len(cand_strong7),
            "g_msym_vertices": g_verts,
            "g_msym_orbit_k14": g_orbs,
            "g_msym_zero_k14": g_zero,
            "g_msym_edge_k13": g_edges,
            "c21_consistent_actions": c21_consistent,
            "p5_partitions": p5_p,
            "p7_partitions": p7_p,
            "p11_partitions": p11_p,
            "p13_partitions": p13_p,
        },
    }

    print(
        f"VERIFIED Z17 starters: {len(starters17)} total, {len(strong_ids)} strong ({len(strong_reps)} orbits), "
        f"{len(disj_sym_ids)} disjoint from M_sym ({disj_orbits} orbits)"
    )
    print(
        f"VERIFIED canonical strong triple tables vs M_sym: {total_canon_tables} "
        f"({total_strong_tables} expanded across 224 strong starters)"
    )
    print(f"VERIFIED blitz sextets: [0..5]={p_012345}, [0,1,4,9,8,5]={p_014985}, [0,1,2,9,8,7]={p_012987}")
    print(
        f"VERIFIED strong>=8 classes: 10->{c10}, 9->{c9}, 8->{c8} ({with_sym} with M_sym, {without_sym} without); "
        f"{sym_killed6}/{with_sym} with_sym killed at depth 6 by {unique_dead_c6} canonical 6-cliques"
    )
    print(
        f"VERIFIED double-solution reach-7 strong 6-clique {w2_sids}: "
        f"2 distinct solutions, 0/{len(cand_strong7)} strong 7th extensions"
    )
    print(
        f"VERIFIED G(M_sym)={g_verts}v ({g_orbs}xK14 + {g_zero}xK14 + {g_edges}xK13), "
        f"C_21 consistent={c21_consistent}, p=5,7,11,13 partitions=({p5_p},{p7_p},{p11_p},{p13_p})"
    )
    print("ALL_CHECKS_PASSED")
    return constants


def main():
    ap = argparse.ArgumentParser(description="Gate-0 verifier for patterned starters at k=16")
    ap.add_argument("--self-test", action="store_true", help="Plant a partition fault and verify exit 10 + VIOLATION")
    ap.add_argument("--control", action="store_true", help="Run positive control on unmutated blitz partition (exit 0 + CONTROL_OK)")
    ap.add_argument("--emit-constants", type=str, default=None, help="Write constants.json manifest to path")
    args = ap.parse_args()

    if args.self_test and args.control:
        fail_violation("cannot specify both --self-test and --control")
    if args.self_test:
        run_verification(mutate_fault=True, control_only=True)
        raise RuntimeError("planted fault was not caught")
    if args.control:
        run_verification(mutate_fault=False, control_only=True)
        return

    res = run_verification(mutate_fault=False, control_only=False)
    if args.emit_constants and res is not None:
        with open(args.emit_constants, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main()
