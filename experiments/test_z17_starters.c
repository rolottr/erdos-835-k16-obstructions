/*
 * Exact Starter-Partition & Z_17-Cyclic LS Solver for Erdős #835 (k=16).
 *
 * A Z_p-invariant LS(p-2, p-1, 2p-2) (with g of cycle type (p^1, 1^{p-2}) cycling all p colours)
 * forces p-2 pairwise edge-disjoint starters of Z_p on Z_p \ {0}, partitioning all C(p-1, 2) edges
 * of K_{p-1}!
 *
 * Compiles with: gcc -O2 -Wall -Wextra -Werror test_z17_starters.c -o test_z17_starters
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

/* ---------------- DLX for Starter Partition ---------------- */

typedef struct {
    int L, R, U, D;
    int col;
    int row_id;
} Node;

typedef struct {
    int n_cols;
    int n_nodes;
    int max_nodes;
    Node *nodes;
    int *col_size;
    int *sol_rows;
    long long nodes_visited;
    long long max_search_nodes;
    int solutions_found;
    int max_solutions;
    int timed_out;
} DLX;

static DLX *dlx_create(int n_cols, int max_nodes, long long max_search_nodes, int max_solutions) {
    DLX *d = (DLX *)calloc(1, sizeof(DLX));
    if (!d) die("oom dlx");
    d->n_cols = n_cols;
    d->max_nodes = max_nodes + n_cols + 16;
    d->nodes = (Node *)calloc((size_t)d->max_nodes, sizeof(Node));
    d->col_size = (int *)calloc((size_t)(n_cols + 1), sizeof(int));
    d->sol_rows = (int *)calloc((size_t)(n_cols + 1), sizeof(int));
    if (!d->nodes || !d->col_size || !d->sol_rows) die("oom dlx arr");
    d->max_search_nodes = max_search_nodes;
    d->max_solutions = max_solutions;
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
    free(d->nodes);
    free(d->col_size);
    free(d->sol_rows);
    free(d);
}

static void dlx_add_row(DLX *d, int row_id, const int *cols, int len) {
    if (d->n_nodes + len >= d->max_nodes) die("dlx pool overflow");
    int first = -1;
    for (int i = 0; i < len; i++) {
        int c = cols[i] + 1;
        int idx = d->n_nodes++;
        Node *n = &d->nodes[idx];
        n->col = c;
        n->row_id = row_id;
        int u = d->nodes[c].U;
        n->U = u;
        n->D = c;
        d->nodes[u].D = idx;
        d->nodes[c].U = idx;
        d->col_size[c]++;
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
        d->solutions_found++;
        return;
    }
    int best_c = -1, best_sz = 1000000000;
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
        for (int j = N[r].R; j != r; j = N[j].R) dlx_cover(d, N[j].col);
        dlx_search(d, depth + 1);
        for (int j = N[r].L; j != r; j = N[j].L) dlx_uncover(d, N[j].col);
        if (d->timed_out) break;
        if (d->max_solutions > 0 && d->solutions_found >= d->max_solutions) break;
    }
    dlx_uncover(d, best_c);
}

/* Enumerate all starters of Z_p (odd p, 3 <= p <= 31; at most C(30,2)=435 edges and m<=15) on {1..p-1} */
#define MAX_STARTER_EDGES 512
typedef struct {
    int p;
    int m; /* (p-1)/2 <= 15 */
    int n_edges;
    int edge_id[32][32];
    int n_starters;
    int cap;
    int (*starters)[16]; /* each starter is m edge ids */
    int cur[16];
    int edge_cov_cnt[MAX_STARTER_EDGES];
} StarterEnum;

static void enum_starters_rec(StarterEnum *se, int diff_idx, uint32_t used_mask) {
    if (diff_idx > se->m) {
        if (se->n_starters >= se->cap) {
            se->cap = se->cap ? se->cap * 2 : 1024;
            se->starters = (int (*)[16])realloc(se->starters, (size_t)se->cap * sizeof(*se->starters));
            if (!se->starters) die("oom starters");
        }
        for (int i = 0; i < se->m; i++) {
            int e = se->cur[i];
            se->starters[se->n_starters][i] = e;
            se->edge_cov_cnt[e]++;
        }
        se->n_starters++;
        return;
    }
    /* Try all pairs {a, b} in {1..p-1} with (b - a) mod p == diff_idx */
    int p = se->p;
    for (int a = 1; a < p; a++) {
        if ((used_mask >> a) & 1u) continue;
        int b = a + diff_idx;
        if (b >= p) b -= p;
        if (b == 0) continue;
        if ((used_mask >> b) & 1u) continue;
        int lo = a < b ? a : b;
        int hi = a < b ? b : a;
        se->cur[diff_idx - 1] = se->edge_id[lo][hi];
        enum_starters_rec(se, diff_idx + 1, used_mask | (1u << a) | (1u << b));
    }
}

/* Even faster: choose smallest unused vertex first, then pair with unused vertex whose diff is unused! */
static void enum_starters_fast(StarterEnum *se, uint32_t used_v, uint32_t used_d, int depth) {
    if (depth == se->m) {
        if (se->n_starters >= se->cap) {
            se->cap = se->cap ? se->cap * 2 : 4096;
            se->starters = (int (*)[16])realloc(se->starters, (size_t)se->cap * sizeof(*se->starters));
            if (!se->starters) die("oom starters");
        }
        for (int i = 0; i < se->m; i++) {
            int e = se->cur[i];
            se->starters[se->n_starters][i] = e;
            se->edge_cov_cnt[e]++;
        }
        se->n_starters++;
        return;
    }
    int p = se->p;
    int a = 1;
    while (a < p && ((used_v >> a) & 1u)) a++;
    for (int b = a + 1; b < p; b++) {
        if ((used_v >> b) & 1u) continue;
        int d = b - a;
        if (d > se->m) d = p - d;
        if ((used_d >> d) & 1u) continue;
        se->cur[depth] = se->edge_id[a][b];
        enum_starters_fast(se, used_v | (1u << a) | (1u << b), used_d | (1u << d), depth + 1);
    }
}

typedef struct {
    int p;
    int n_starters;
    int min_edge_cov;
    int max_edge_cov;
    int solutions;
    long long nodes;
    int timed_out;
    double elapsed_sec;
} StarterPartResult;

static StarterPartResult test_starter_partition(int p, long long max_nodes) {
    if (p < 3 || p > 31 || (p % 2) == 0) die("p must be odd in [3, 31]");
    clock_t t0 = clock();
    StarterEnum se;
    memset(&se, 0, sizeof(se));
    se.p = p;
    se.m = (p - 1) / 2;
    if (se.m > 16) die("m exceeds fixed starter width");
    int eid = 0;
    for (int a = 1; a < p; a++) {
        for (int b = a + 1; b < p; b++) {
            if (eid >= MAX_STARTER_EDGES) die("edge count exceeds MAX_STARTER_EDGES");
            se.edge_id[a][b] = eid++;
        }
    }
    se.n_edges = eid;
    if (p <= 9) {
        enum_starters_rec(&se, 1, 0u);
    } else {
        enum_starters_fast(&se, 0u, 0u, 0);
    }
    int min_c = 1000000000, max_c = 0;
    for (int e = 0; e < se.n_edges; e++) {
        if (se.edge_cov_cnt[e] < min_c) min_c = se.edge_cov_cnt[e];
        if (se.edge_cov_cnt[e] > max_c) max_c = se.edge_cov_cnt[e];
    }

    int sols = 0, to = 0;
    long long nodes = 0;
    if (min_c > 0) {
        DLX *dlx = dlx_create(se.n_edges, se.n_starters * se.m + 16, max_nodes, 1);
        for (int i = 0; i < se.n_starters; i++) {
            dlx_add_row(dlx, i, se.starters[i], se.m);
        }
        dlx_search(dlx, 0);
        sols = dlx->solutions_found;
        nodes = dlx->nodes_visited;
        to = dlx->timed_out;
        dlx_free(dlx);
    }

    StarterPartResult res;
    res.p = p;
    res.n_starters = se.n_starters;
    res.min_edge_cov = min_c;
    res.max_edge_cov = max_c;
    res.solutions = sols;
    res.nodes = nodes;
    res.timed_out = to;
    res.elapsed_sec = (double)(clock() - t0) / CLOCKS_PER_SEC;

    int capped = (sols >= 1) ? 1 : 0;
    printf(
        "[STARTER-PART] p=%2d (K_%2d -> %2d starters): n_starters=%d edge_cov=[%d,%d] | sols=%d nodes=%lld to=%d cap=%d time=%.3fs\n",
        p, p - 1, p - 2, res.n_starters, res.min_edge_cov, res.max_edge_cov,
        res.solutions, res.nodes, res.timed_out, capped, res.elapsed_sec
    );
    fflush(stdout);
    free(se.starters);
    return res;
}

/* Verify controls and cross-check fast vs recursive starter counts on p=9 */
static void run_self_test(void) {
    printf("=== Running test_z17_starters --self-test ===\n");
    /* Positive control: p=3 (K_2 -> 1 starter) MUST be SAT */
    StarterPartResult r3 = test_starter_partition(3, 10000);
    if (r3.solutions != 1 || r3.n_starters != 1) die("self-test p=3 failed");
    /* Negative control 1 (planted impossibility): p=5 MUST be UNSAT (min_edge_cov=0) */
    StarterPartResult r5 = test_starter_partition(5, 10000);
    if (r5.solutions != 0 || r5.min_edge_cov != 0) die("self-test p=5 failed");
    /* Negative control 2 (planted impossibility): p=7 MUST be UNSAT (min_edge_cov=0, {1,2} uncovered!) */
    StarterPartResult r7 = test_starter_partition(7, 10000);
    if (r7.solutions != 0 || r7.min_edge_cov != 0) die("self-test p=7 failed");
    /* Cross-check fast vs recursive starter counts on p=9 (exact count is 9 starters of Z_9) */
    StarterEnum s1, s2;
    memset(&s1, 0, sizeof(s1));
    memset(&s2, 0, sizeof(s2));
    s1.p = s2.p = 9;
    s1.m = s2.m = 4;
    int eid = 0;
    for (int a = 1; a < 9; a++)
        for (int b = a + 1; b < 9; b++)
            s1.edge_id[a][b] = s2.edge_id[a][b] = eid++;
    enum_starters_rec(&s1, 1, 0u);
    enum_starters_fast(&s2, 0u, 0u, 0);
    if (s1.n_starters != 9 || s2.n_starters != 9) die("self-test fast vs rec count mismatch on p=9");
    free(s1.starters);
    free(s2.starters);
    /* Control 4: verify p=7 has 3 starters total yet 0 partition */
    if (r7.n_starters != 3) die("self-test p=7 starter count expected 3");
    printf("SELF_TEST_PASS: 4/4 controls & cross-checks passed.\n");
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--self-test") == 0) {
        run_self_test();
        return 0;
    }
    test_starter_partition(11, 5000000LL);
    test_starter_partition(13, 5000000LL);
    test_starter_partition(17, 10000000LL);
    return 0;
}
