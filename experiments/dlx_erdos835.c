/*
 * Exact Orbit-Matrix & Cyclic-LS Dancing Links (DLX) Solver for Erdős #835 (k=16).
 *
 * Compiles cleanly with: gcc -O2 -Wall -Wextra -Werror dlx_erdos835.c -o dlx_erdos835
 * Supports --self-test with positive controls and >= 3 planted failure checks.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---------------- Exact Cover (Algorithm X / Dancing Links) ---------------- */

typedef struct {
    int L, R, U, D;
    int col;
    int row_id;
} Node;

typedef struct {
    int n_cols;
    int n_rows;
    int n_nodes;
    int max_nodes;
    Node *nodes;
    int *col_size;
    int *sol_rows;
    int sol_len;
    int *best_sol;
    int best_sol_len;
    long long nodes_visited;
    long long max_search_nodes;
    int solutions_found;
    int max_solutions;
    int timed_out;
    /* Optional: store all solutions up to cap */
    int store_cap;
    int *stored_lens;
    int **stored_sols;
} DLX;

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

static DLX *dlx_create(int n_cols, int max_nodes, long long max_search_nodes, int max_solutions, int store_cap) {
    DLX *d = (DLX *)calloc(1, sizeof(DLX));
    if (!d) die("oom DLX");
    d->n_cols = n_cols;
    d->max_nodes = max_nodes + n_cols + 16;
    d->nodes = (Node *)calloc((size_t)d->max_nodes, sizeof(Node));
    d->col_size = (int *)calloc((size_t)(n_cols + 1), sizeof(int));
    d->sol_rows = (int *)calloc((size_t)(n_cols + 1), sizeof(int));
    d->best_sol = (int *)calloc((size_t)(n_cols + 1), sizeof(int));
    if (!d->nodes || !d->col_size || !d->sol_rows || !d->best_sol) die("oom DLX arrays");
    d->max_search_nodes = max_search_nodes;
    d->max_solutions = max_solutions;
    d->store_cap = store_cap;
    if (store_cap > 0) {
        d->stored_lens = (int *)calloc((size_t)store_cap, sizeof(int));
        d->stored_sols = (int **)calloc((size_t)store_cap, sizeof(int *));
        if (!d->stored_lens || !d->stored_sols) die("oom store");
    }
    /* Header node is 0; column headers are 1..n_cols */
    for (int i = 0; i <= n_cols; i++) {
        d->nodes[i].L = (i == 0) ? n_cols : i - 1;
        d->nodes[i].R = (i == n_cols) ? 0 : i + 1;
        d->nodes[i].U = i;
        d->nodes[i].D = i;
        d->nodes[i].col = i;
        d->nodes[i].row_id = -1;
    }
    d->n_nodes = n_cols + 1;
    return d;
}

static void dlx_free(DLX *d) {
    if (!d) return;
    if (d->stored_sols) {
        for (int i = 0; i < d->store_cap; i++) free(d->stored_sols[i]);
        free(d->stored_sols);
        free(d->stored_lens);
    }
    free(d->nodes);
    free(d->col_size);
    free(d->sol_rows);
    free(d->best_sol);
    free(d);
}

static void dlx_add_row(DLX *d, int row_id, const int *cols, int len) {
    if (len <= 0) return;
    if (d->n_nodes + len >= d->max_nodes) die("DLX node pool overflow");
    int first = -1;
    for (int i = 0; i < len; i++) {
        int c = cols[i] + 1; /* 1-indexed */
        if (c < 1 || c > d->n_cols) die("DLX col out of range");
        int idx = d->n_nodes++;
        Node *n = &d->nodes[idx];
        n->col = c;
        n->row_id = row_id;
        /* Insert vertically at bottom of column c */
        int u = d->nodes[c].U;
        n->U = u;
        n->D = c;
        d->nodes[u].D = idx;
        d->nodes[c].U = idx;
        d->col_size[c]++;
        /* Insert horizontally */
        if (first == -1) {
            first = idx;
            n->L = idx;
            n->R = idx;
        } else {
            int l = d->nodes[first].L;
            n->L = l;
            n->R = first;
            d->nodes[l].R = idx;
            d->nodes[first].L = idx;
        }
    }
    d->n_rows++;
}

static inline void dlx_cover(DLX *d, int c) {
    Node *N = d->nodes;
    N[N[c].R].L = N[c].L;
    N[N[c].L].R = N[c].R;
    for (int i = N[c].D; i != c; i = N[i].D) {
        for (int j = N[i].R; j != i; j = N[j].R) {
            N[N[j].D].U = N[j].U;
            N[N[j].U].D = N[j].D;
            d->col_size[N[j].col]--;
        }
    }
}

static inline void dlx_uncover(DLX *d, int c) {
    Node *N = d->nodes;
    for (int i = N[c].U; i != c; i = N[i].U) {
        for (int j = N[i].L; j != i; j = N[j].L) {
            d->col_size[N[j].col]++;
            N[N[j].D].U = j;
            N[N[j].U].D = j;
        }
    }
    N[N[c].R].L = c;
    N[N[c].L].R = c;
}

static void dlx_search(DLX *d, int depth) {
    Node *N = d->nodes;
    if (d->timed_out) return;
    if (d->max_solutions > 0 && d->solutions_found >= d->max_solutions) return;
    if (d->max_search_nodes > 0 && d->nodes_visited >= d->max_search_nodes) {
        d->timed_out = 1;
        return;
    }
    d->nodes_visited++;
    if (N[0].R == 0) {
        if (d->solutions_found == 0) {
            memcpy(d->best_sol, d->sol_rows, (size_t)depth * sizeof(int));
            d->best_sol_len = depth;
        }
        if (d->solutions_found < d->store_cap) {
            d->stored_lens[d->solutions_found] = depth;
            d->stored_sols[d->solutions_found] = (int *)malloc((size_t)depth * sizeof(int));
            if (!d->stored_sols[d->solutions_found]) die("oom stored_sol");
            memcpy(d->stored_sols[d->solutions_found], d->sol_rows, (size_t)depth * sizeof(int));
        }
        d->solutions_found++;
        return;
    }
    /* MRV: choose column with smallest size */
    int best_c = -1;
    int best_sz = 1000000000;
    for (int c = N[0].R; c != 0; c = N[c].R) {
        int sz = d->col_size[c];
        if (sz < best_sz) {
            best_sz = sz;
            best_c = c;
            if (sz <= 1) break;
        }
    }
    if (best_sz == 0) return;
    dlx_cover(d, best_c);
    for (int r = N[best_c].D; r != best_c; r = N[r].D) {
        d->sol_rows[depth] = N[r].row_id;
        for (int j = N[r].R; j != r; j = N[j].R) {
            dlx_cover(d, N[j].col);
        }
        dlx_search(d, depth + 1);
        for (int j = N[r].L; j != r; j = N[j].L) {
            dlx_uncover(d, N[j].col);
        }
        if (d->timed_out) break;
        if (d->max_solutions > 0 && d->solutions_found >= d->max_solutions) break;
    }
    dlx_uncover(d, best_c);
}

/* ---------------- Subset & Permutation Group Utilities ---------------- */

static uint64_t comb_u64(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    uint64_t res = 1;
    for (int i = 1; i <= k; i++) {
        res = res * (uint64_t)(n - k + i) / (uint64_t)i;
    }
    return res;
}

static uint32_t apply_perm_mask(uint32_t mask, const int *perm, int v) {
    uint32_t out = 0;
    for (int i = 0; i < v; i++) {
        if ((mask >> i) & 1u) out |= (1u << perm[i]);
    }
    return out;
}

/* Enumerate all k-subsets of {0..v-1} into masks[] and lookup table mask2idx[] */
static void enum_subsets(int v, int k, uint32_t *masks, int *mask2idx, int *out_cnt) {
    int cnt = 0;
    uint32_t limit = 1u << v;
    for (uint32_t m = 0; m < limit; m++) mask2idx[m] = -1;
    if (k == 0) {
        masks[0] = 0;
        mask2idx[0] = 0;
        *out_cnt = 1;
        return;
    }
    uint32_t c = (1u << k) - 1u;
    while (c < limit) {
        masks[cnt] = c;
        mask2idx[c] = cnt;
        cnt++;
        uint32_t u = c & (~c + 1u);
        uint32_t r = c + u;
        if (r == 0) break;
        c = r | (((r ^ c) >> 2) / u);
    }
    *out_cnt = cnt;
}

/* Build orbits under generator list gens[0..n_gens-1] */
static int build_orbits(
    int v, int n_sub, const uint32_t *masks, const int *mask2idx,
    int n_gens, const int gens[][32],
    int *orb_id, int *orb_size, uint32_t *orb_rep
) {
    for (int i = 0; i < n_sub; i++) orb_id[i] = -1;
    int *queue = (int *)malloc((size_t)n_sub * sizeof(int));
    if (!queue) die("oom queue");
    int n_orbs = 0;
    for (int i = 0; i < n_sub; i++) {
        if (orb_id[i] != -1) continue;
        int qh = 0, qt = 0;
        queue[qt++] = i;
        orb_id[i] = n_orbs;
        orb_rep[n_orbs] = masks[i];
        while (qh < qt) {
            int cur = queue[qh++];
            uint32_t m = masks[cur];
            for (int g = 0; g < n_gens; g++) {
                uint32_t nm = apply_perm_mask(m, gens[g], v);
                int ni = mask2idx[nm];
                if (ni < 0) die("mask2idx miss");
                if (orb_id[ni] == -1) {
                    orb_id[ni] = n_orbs;
                    queue[qt++] = ni;
                }
            }
        }
        orb_size[n_orbs] = qt;
        n_orbs++;
    }
    free(queue);
    return n_orbs;
}

/* ---------------- Orbit Kramer-Mesner Exact Cover for S(t, k, v) ---------------- */

typedef struct {
    int n_t_orbs;
    int n_k_orbs;
    int valid_k_orbs;
    int uncovered_t_orbs;
    int solutions;
    long long nodes;
    int timed_out;
    double elapsed_sec;
} KMResult;

static KMResult solve_km_steiner(
    const char *label, int t, int k, int v,
    int n_gens, const int gens[][32],
    long long max_nodes, int max_sols, int store_cap,
    DLX **out_dlx, uint32_t **out_k_rep, int **out_k_orb_id, int *out_n_k_sub
) {
    clock_t t0 = clock();
    if (k != t + 1) die("only k = t + 1 supported");
    if (v > 23) die("v > 23 exceeds 2^v mask2idx table");

    int n_t = (int)comb_u64(v, t);
    int n_k = (int)comb_u64(v, k);
    uint32_t *t_masks = (uint32_t *)malloc((size_t)n_t * sizeof(uint32_t));
    uint32_t *k_masks = (uint32_t *)malloc((size_t)n_k * sizeof(uint32_t));
    int *t_m2i = (int *)malloc(((size_t)1 << v) * sizeof(int));
    int *k_m2i = (int *)malloc(((size_t)1 << v) * sizeof(int));
    if (!t_masks || !k_masks || !t_m2i || !k_m2i) die("oom subsets");

    int ct = 0, ck = 0;
    enum_subsets(v, t, t_masks, t_m2i, &ct);
    enum_subsets(v, k, k_masks, k_m2i, &ck);
    if (ct != n_t || ck != n_k) die("subset count mismatch");

    int *t_oid = (int *)malloc((size_t)n_t * sizeof(int));
    int *t_osz = (int *)malloc((size_t)n_t * sizeof(int));
    uint32_t *t_rep = (uint32_t *)malloc((size_t)n_t * sizeof(uint32_t));
    int *k_oid = (int *)malloc((size_t)n_k * sizeof(int));
    int *k_osz = (int *)malloc((size_t)n_k * sizeof(int));
    uint32_t *k_rep = (uint32_t *)malloc((size_t)n_k * sizeof(uint32_t));
    if (!t_oid || !t_osz || !t_rep || !k_oid || !k_osz || !k_rep) die("oom orbits");

    int n_to = build_orbits(v, n_t, t_masks, t_m2i, n_gens, gens, t_oid, t_osz, t_rep);
    int n_ko = build_orbits(v, n_k, k_masks, k_m2i, n_gens, gens, k_oid, k_osz, k_rep);

    /*
     * Build Kramer-Mesner columns (each k-orbit is a DLX row covering t-orbits).
     * For a k-orbit O_j with representative K_j (size k):
     * By double counting, for each t-orbit O_i:
     *   A_{i, j} * |O_i| = |O_j| * (# of t-subsets of K_j in O_i).
     * So A_{i, j} = (|O_j| * mult(K_j, O_i)) / |O_i|.
     * For a Steiner system (every t-subset covered EXACTLY ONCE), any k-orbit with
     * ANY A_{i, j} > 1 self-collides and is FORBIDDEN!
     * And if valid, A_{i, j} in {0, 1} for all i!
     */
    int *mult_t = (int *)calloc((size_t)n_to, sizeof(int));
    int *row_cols = (int *)malloc((size_t)k * sizeof(int));
    int *t_covered_by_any = (int *)calloc((size_t)n_to, sizeof(int));
    if (!mult_t || !row_cols || !t_covered_by_any) die("oom km");

    DLX *dlx = dlx_create(n_to, n_ko * k + 16, max_nodes, max_sols, store_cap);
    int valid_ko = 0;

    for (int j = 0; j < n_ko; j++) {
        uint32_t K = k_rep[j];
        int n_hit = 0;
        for (int b = 0; b < v; b++) {
            if ((K >> b) & 1u) {
                uint32_t T = K ^ (1u << b);
                int ti = t_m2i[T];
                int to = t_oid[ti];
                if (mult_t[to] == 0) {
                    row_cols[n_hit++] = to;
                }
                mult_t[to]++;
            }
        }
        int valid = 1;
        for (int h = 0; h < n_hit; h++) {
            int to = row_cols[h];
            uint64_t num = (uint64_t)k_osz[j] * (uint64_t)mult_t[to];
            if (num % (uint64_t)t_osz[to] != 0) die("KM integrality violated!");
            uint64_t aij = num / (uint64_t)t_osz[to];
            if (aij > 1) valid = 0;
        }
        for (int h = 0; h < n_hit; h++) mult_t[row_cols[h]] = 0;
        if (valid) {
            valid_ko++;
            for (int h = 0; h < n_hit; h++) t_covered_by_any[row_cols[h]] = 1;
            dlx_add_row(dlx, j, row_cols, n_hit);
        }
    }

    int uncov = 0;
    for (int i = 0; i < n_to; i++) {
        if (!t_covered_by_any[i]) uncov++;
    }

    if (uncov == 0) {
        dlx_search(dlx, 0);
    }

    /* Independent verification of the first found solution if any */
    if (dlx->solutions_found > 0) {
        int *in_design = (int *)calloc((size_t)n_ko, sizeof(int));
        int *t_cov = (int *)calloc((size_t)n_t, sizeof(int));
        if (!in_design || !t_cov) die("oom verify");
        for (int s = 0; s < dlx->best_sol_len; s++) in_design[dlx->best_sol[s]] = 1;
        int n_blocks = 0;
        for (int idx = 0; idx < n_k; idx++) {
            if (!in_design[k_oid[idx]]) continue;
            n_blocks++;
            uint32_t K = k_masks[idx];
            for (int b = 0; b < v; b++) {
                if ((K >> b) & 1u) {
                    t_cov[t_m2i[K ^ (1u << b)]]++;
                }
            }
        }
        for (int i = 0; i < n_t; i++) {
            if (t_cov[i] != 1) die("FOUND SOLUTION FAILED STEINER VERIFICATION!");
        }
        if (n_blocks * k != n_t) die("FOUND SOLUTION BLOCK COUNT MISMATCH!");
        free(in_design);
        free(t_cov);
    }

    KMResult res;
    res.n_t_orbs = n_to;
    res.n_k_orbs = n_ko;
    res.valid_k_orbs = valid_ko;
    res.uncovered_t_orbs = uncov;
    res.solutions = dlx->solutions_found;
    res.nodes = dlx->nodes_visited;
    res.timed_out = dlx->timed_out;
    res.elapsed_sec = (double)(clock() - t0) / CLOCKS_PER_SEC;

    int capped = (max_sols > 0 && res.solutions >= max_sols) ? 1 : 0;
    printf(
        "[KM] %-24s S(%d,%d,%d): t_orbs=%d k_orbs=%d valid=%d uncov=%d | sols=%d nodes=%lld to=%d cap=%d time=%.3fs\n",
        label, t, k, v, res.n_t_orbs, res.n_k_orbs, res.valid_k_orbs, res.uncovered_t_orbs,
        res.solutions, res.nodes, res.timed_out, capped, res.elapsed_sec
    );
    fflush(stdout);

    if (out_dlx) {
        *out_dlx = dlx;
        if (out_k_rep) *out_k_rep = k_rep;
        else free(k_rep);
        if (out_k_orb_id) *out_k_orb_id = k_oid;
        else free(k_oid);
        if (out_n_k_sub) *out_n_k_sub = n_k;
    } else {
        dlx_free(dlx);
        free(k_rep);
        free(k_oid);
    }

    free(t_masks);
    free(k_masks);
    free(t_m2i);
    free(k_m2i);
    free(t_oid);
    free(t_osz);
    free(t_rep);
    free(k_osz);
    free(mult_t);
    free(row_cols);
    free(t_covered_by_any);
    return res;
}

/* ---------------- Cyclic Z_p Large Set LS(t, t+1, p+f) with type (p^1, 1^f) ---------------- */
/*
 * Here g = (0, 1, ..., p-1) fixes f points {p, ..., p+f-1}, where p = v - f is prime
 * and g cycles the p colours of LS(t, t+1, v)!
 * Since v = p + f and k = t + 1, if f < k < p then EVERY k-subset has orbit size p!
 * A Z_p-cyclic LS(t, k, v) exists iff there is a single S(t, k, v) B_0 that picks
 * EXACTLY ONE k-subset from EACH of the C(v, k)/p orbits of Z_p on k-subsets!
 *
 * Exact cover formulation:
 *   Columns (constraints):
 *     0 .. n_t-1         : every t-subset of [v] covered exactly once by B_0
 *     n_t .. n_t+n_ko-1  : every Z_p-orbit of k-subsets picked exactly once by B_0
 *   Rows (choices):
 *     Every k-subset K of [v] covers its k t-subsets PLUS its Z_p-orbit!
 * Symmetry breaking:
 *   If f >= t, the t-subset F_0 = {p, ..., p+t-1} is fixed by g; its p extensions are
 *   F_0 u {x} (x in Z_p), forming one Z_p-orbit. By shifting colour 0 by Z_p, WLOG F_0 u {0} in B_0!
 *   (Further, multiplying Z_p by any nonzero residue in F_p^* fixes F_0 u {0} and acts on remaining pairs!)
 */
typedef struct {
    int n_t;
    int n_k;
    int n_ko;
    int solutions;
    long long nodes;
    int timed_out;
    double elapsed_sec;
} CyclicLSResult;

static CyclicLSResult solve_cyclic_ls(
    const char *label, int t, int k, int p, int f,
    long long max_nodes, int max_sols, int break_shift_sym
) {
    clock_t t0 = clock();
    int v = p + f;
    if (k != t + 1) die("cyclic_ls requires k = t + 1");
    if (f >= k || k >= p) die("cyclic_ls requires f < k < p so all k-orbits have size p");
    if (v > 21) die("cyclic_ls v > 21");

    int n_t = (int)comb_u64(v, t);
    int n_k = (int)comb_u64(v, k);
    if (n_k % p != 0) die("C(v,k) not divisible by p");
    int n_ko = n_k / p;

    uint32_t *t_masks = (uint32_t *)malloc((size_t)n_t * sizeof(uint32_t));
    uint32_t *k_masks = (uint32_t *)malloc((size_t)n_k * sizeof(uint32_t));
    int *t_m2i = (int *)malloc(((size_t)1 << v) * sizeof(int));
    int *k_m2i = (int *)malloc(((size_t)1 << v) * sizeof(int));
    if (!t_masks || !k_masks || !t_m2i || !k_m2i) die("oom cyclic");

    int ct = 0, ck = 0;
    enum_subsets(v, t, t_masks, t_m2i, &ct);
    enum_subsets(v, k, k_masks, k_m2i, &ck);

    int gen[1][32];
    for (int i = 0; i < p; i++) gen[0][i] = (i + 1) % p;
    for (int i = p; i < v; i++) gen[0][i] = i;

    int *k_oid = (int *)malloc((size_t)n_k * sizeof(int));
    int *k_osz = (int *)malloc((size_t)n_k * sizeof(int));
    uint32_t *k_rep = (uint32_t *)malloc((size_t)n_k * sizeof(uint32_t));
    if (!k_oid || !k_osz || !k_rep) die("oom cyclic orbits");
    int got_ko = build_orbits(v, n_k, k_masks, k_m2i, 1, gen, k_oid, k_osz, k_rep);
    if (got_ko != n_ko) die("cyclic orbit count mismatch");
    for (int i = 0; i < n_ko; i++) {
        if (k_osz[i] != p) die("unexpected short k-orbit");
    }

    int total_cols = n_t + n_ko;
    DLX *dlx = dlx_create(total_cols, n_k * (k + 1) + 16, max_nodes, max_sols, 0);

    /* Optional shift symmetry breaking: WLOG fixed t-subset {p..p+t-1} is paired with 0 in B_0 */
    uint32_t forced_mask = 0;
    int forced_orbit = -1;
    if (break_shift_sym && f >= t) {
        forced_mask = 1u; /* point 0 */
        for (int i = 0; i < t; i++) forced_mask |= (1u << (p + i));
        forced_orbit = k_oid[k_m2i[forced_mask]];
    }

    int cols[32];
    for (int idx = 0; idx < n_k; idx++) {
        uint32_t K = k_masks[idx];
        int ko = k_oid[idx];
        if (forced_orbit >= 0 && ko == forced_orbit && K != forced_mask) {
            continue; /* symmetry break: in forced_orbit, only allow forced_mask */
        }
        int nc = 0;
        for (int b = 0; b < v; b++) {
            if ((K >> b) & 1u) {
                cols[nc++] = t_m2i[K ^ (1u << b)];
            }
        }
        cols[nc++] = n_t + ko;
        dlx_add_row(dlx, idx, cols, nc);
    }

    dlx_search(dlx, 0);

    /* Independently verify found cyclic LS solution */
    if (dlx->solutions_found > 0) {
        int *t_cov = (int *)calloc((size_t)n_t, sizeof(int));
        int *o_cov = (int *)calloc((size_t)n_ko, sizeof(int));
        if (!t_cov || !o_cov) die("oom verify cyclic");
        if (dlx->best_sol_len != n_ko) die("cyclic sol length != n_ko");
        for (int s = 0; s < dlx->best_sol_len; s++) {
            int idx = dlx->best_sol[s];
            uint32_t K = k_masks[idx];
            o_cov[k_oid[idx]]++;
            for (int b = 0; b < v; b++) {
                if ((K >> b) & 1u) t_cov[t_m2i[K ^ (1u << b)]]++;
            }
        }
        for (int i = 0; i < n_t; i++) if (t_cov[i] != 1) die("cyclic LS t-cov verify failed!");
        for (int i = 0; i < n_ko; i++) if (o_cov[i] != 1) die("cyclic LS orbit-cov verify failed!");
        free(t_cov);
        free(o_cov);
    }

    CyclicLSResult res;
    res.n_t = n_t;
    res.n_k = n_k;
    res.n_ko = n_ko;
    res.solutions = dlx->solutions_found;
    res.nodes = dlx->nodes_visited;
    res.timed_out = dlx->timed_out;
    res.elapsed_sec = (double)(clock() - t0) / CLOCKS_PER_SEC;

    int capped = (max_sols > 0 && res.solutions >= max_sols) ? 1 : 0;
    printf(
        "[CYCLIC-LS] %-18s LS(%d,%d,%d) Z_%d+1^%d: cols=%d rows=%d | sols=%d nodes=%lld to=%d cap=%d time=%.3fs\n",
        label, t, k, v, p, f, total_cols, n_k, res.solutions, res.nodes, res.timed_out, capped, res.elapsed_sec
    );
    fflush(stdout);

    dlx_free(dlx);
    free(t_masks);
    free(k_masks);
    free(t_m2i);
    free(k_m2i);
    free(k_oid);
    free(k_osz);
    free(k_rep);
    return res;
}

/* ---------------- Group Generator Builders ---------------- */

static void make_cyclic_gen(int perm[32], int cycle_len, int n_cycles, int v) {
    for (int i = 0; i < v; i++) perm[i] = i;
    for (int c = 0; c < n_cycles; c++) {
        int base = c * cycle_len;
        for (int i = 0; i < cycle_len; i++) {
            perm[base + i] = base + (i + 1) % cycle_len;
        }
    }
}

/* Build PSL(2, 11) generators on {0..10} u {11=inf} */
static void build_psl2_11(int gens[3][32]) {
    /* g0: x -> x + 1 (mod 11), fix 11 */
    for (int i = 0; i < 11; i++) gens[0][i] = (i + 1) % 11;
    gens[0][11] = 11;
    /* g1: x -> 4*x (mod 11), fix 11 (4 is a square mod 11 of order 5) */
    for (int i = 0; i < 11; i++) gens[1][i] = (4 * i) % 11;
    gens[1][11] = 11;
    /* g2: x -> -1/x (mod 11), 0 <-> 11 */
    gens[2][0] = 11;
    gens[2][11] = 0;
    for (int i = 1; i < 11; i++) {
        int inv = 0;
        for (int j = 1; j < 11; j++) if ((i * j) % 11 == 1) inv = j;
        gens[2][i] = (11 - inv) % 11;
    }
}

/* Build F21 = Z_7 rtimes Z_3 acting regularly on 21 points (a, b) in Z_7 x Z_3, idx = 3*a + b */
static void build_f21_regular(int gens[2][32]) {
    /* Right regular action of (x, y) in Z_7 rtimes Z_3 with (a,b)*(c,d) = (a + 2^b * c, b + d) */
    /* Gen 0: multiply on right by (1, 0): (a, b) -> (a + 2^b, b) */
    int pow2[3] = {1, 2, 4};
    for (int a = 0; a < 7; a++) {
        for (int b = 0; b < 3; b++) {
            gens[0][3 * a + b] = 3 * ((a + pow2[b]) % 7) + b;
            /* Gen 1: multiply on right by (0, 1): (a, b) -> (a, (b+1)%3) */
            gens[1][3 * a + b] = 3 * a + ((b + 1) % 3);
        }
    }
}

/* ---------------- Self-Test with Positive Controls & >= 3 Planted Failures ---------------- */

static void run_self_test(void) {
    printf("=== Running dlx_erdos835 --self-test ===\n");
    int passed = 0;

    /* Control 1 (positive): W_12 = S(5, 6, 12) under PSL(2, 11) MUST find exact 2 solutions (2 copies of W_12!) */
    int psl11[3][32];
    build_psl2_11(psl11);
    KMResult w12 = solve_km_steiner("CTRL_W12_PSL2_11", 5, 6, 12, 3, psl11, 1000000, 10, 0, NULL, NULL, NULL, NULL);
    if (w12.solutions != 2 || w12.timed_out) die("self-test failed: expected exactly 2 W_12 solutions under PSL(2,11)");
    passed++;

    /* Control 2 (negative / planted impossibility): Z_5-cyclic LS(2, 3, 7) MUST be UNSAT */
    CyclicLSResult ls5 = solve_cyclic_ls("CTRL_Z5_LS237", 2, 3, 5, 2, 1000000, 1, 1);
    if (ls5.solutions != 0 || ls5.timed_out) die("self-test failed: Z_5 LS(2,3,7) should be UNSAT");
    passed++;

    /* Control 3 (positive): Z_7-cyclic LS(2, 3, 9) MUST be SAT */
    CyclicLSResult ls7_239 = solve_cyclic_ls("CTRL_Z7_LS239", 2, 3, 7, 2, 1000000, 1, 1);
    if (ls7_239.solutions != 1 || ls7_239.timed_out) die("self-test failed: Z_7 LS(2,3,9) should be SAT");
    passed++;

    /* Control 4 (negative / planted impossibility): Z_7-cyclic LS(4, 5, 11) MUST be UNSAT (Kramer-Mesner!) */
    CyclicLSResult ls7_4511 = solve_cyclic_ls("CTRL_Z7_LS4511", 4, 5, 7, 4, 1000000, 1, 1);
    if (ls7_4511.solutions != 0 || ls7_4511.timed_out) die("self-test failed: Z_7 LS(4,5,11) should be UNSAT");
    passed++;

    /* Control 5 (negative / planted impossibility): S(4, 5, 15) under Z_13+1^2 MUST be UNSAT (Mendelsohn-Hung!) */
    int z13[1][32];
    make_cyclic_gen(z13[0], 13, 1, 15);
    KMResult s4515 = solve_km_steiner("CTRL_S4515_Z13", 4, 5, 15, 1, z13, 1000000, 1, 0, NULL, NULL, NULL, NULL);
    if (s4515.solutions != 0 || s4515.timed_out) die("self-test failed: S(4,5,15) under Z_13 should be UNSAT");
    passed++;

    /* Planted-failure test 6: S(4, 5, 17) under Z_17 MUST be UNSAT (Ostergard-Pottonen!) */
    int z17_17[1][32];
    make_cyclic_gen(z17_17[0], 17, 1, 17);
    KMResult s4517 = solve_km_steiner("CTRL_S4517_Z17", 4, 5, 17, 1, z17_17, 5000000, 1, 0, NULL, NULL, NULL, NULL);
    if (s4517.solutions != 0 || s4517.timed_out) die("self-test failed: S(4,5,17) under Z_17 should be UNSAT");
    passed++;

    printf("SELF_TEST_PASS: %d/6 controls & planted impossibilities verified.\n", passed);
}

/* ---------------- Main Campaign for k = 16 (S(15, 16, 32) & LS(15, 16, 32)) ---------------- */

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--self-test") == 0) {
        run_self_test();
        return 0;
    }
    if (argc > 1 && strcmp(argv[1], "--z17") == 0) {
        printf("=== Targeted Z17-cyclic LS & Z23-S6723 search ===\n");
        solve_cyclic_ls("Z17_LS2319", 2, 3, 17, 2, 5000000LL, 1, 1);
        solve_cyclic_ls("Z17_LS3420", 3, 4, 17, 3, 10000000LL, 1, 1);
        solve_cyclic_ls("Z17_LS4521", 4, 5, 17, 4, 5000000LL, 1, 1);
        {
            int z23[1][32];
            make_cyclic_gen(z23[0], 23, 1, 23);
            solve_km_steiner("Z23_S6723", 6, 7, 23, 1, z23, 2000000LL, 1, 0, NULL, NULL, NULL, NULL);
        }
        return 0;
    }

    printf("=== Campaign: Surviving Prime/Group Eliminations & Hunts for k=16 ===\n");

    /* 1. Z_19 on S(3, 4, 20) (12-fold contraction of S(15,16,32) with (19^1, 1^13)) */
    {
        int z19_20[1][32];
        make_cyclic_gen(z19_20[0], 19, 1, 20);
        DLX *dlx = NULL;
        KMResult r = solve_km_steiner("Z19_fix1_S3420", 3, 4, 20, 1, z19_20, 10000000, 10000, 5000, &dlx, NULL, NULL, NULL);
        if (dlx) {
            printf("  -> Z19_fix1_S3420 found %d solutions (timed_out=%d, cap=10000)\n", r.solutions, r.timed_out);
            dlx_free(dlx);
        }
    }

    /* 2. Z_19 on S(4, 5, 21) (11-fold contraction of S(15,16,32) with (19^1, 1^13)) */
    {
        int z19_21[1][32];
        make_cyclic_gen(z19_21[0], 19, 1, 21);
        solve_km_steiner("Z19_fix2_S4521", 4, 5, 21, 1, z19_21, 50000000LL, 1, 0, NULL, NULL, NULL, NULL);
    }

    /* 3. F21_regular = Z_7 rtimes Z_3 on S(4, 5, 21) */
    {
        int f21[2][32];
        build_f21_regular(f21);
        solve_km_steiner("F21_regular_S4521", 4, 5, 21, 2, f21, 50000000LL, 1, 0, NULL, NULL, NULL, NULL);
    }

    /* 4. Z_17-cyclic LS(3, 4, 20) (12-fold contraction of Z_17-invariant LS(15,16,32)!) */
    {
        solve_cyclic_ls("Z17_LS3420", 3, 4, 17, 3, 50000000LL, 1, 1);
    }

    /* 5. Z_17-cyclic LS(4, 5, 21) (11-fold contraction of Z_17-invariant LS(15,16,32)!) */
    {
        solve_cyclic_ls("Z17_LS4521", 4, 5, 17, 4, 20000000LL, 1, 1);
    }

    /* 6. Z_23 on S(6, 7, 23) (9-fold contraction of S(15,16,32) with (23^1, 1^9)!) */
    {
        int z23[1][32];
        make_cyclic_gen(z23[0], 23, 1, 23);
        solve_km_steiner("Z23_S6723", 6, 7, 23, 1, z23, 10000000LL, 1, 0, NULL, NULL, NULL, NULL);
    }

    return 0;
}
