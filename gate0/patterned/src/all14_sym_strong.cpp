#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;

// Enumerate ALL exact-cover triple tables for ALL 14 Z17*-orbits of strong starters paired with M_sym!
// Since M_sym is fixed by ALL of Z17*, multiplying these 14 table families by a in {1..16}
// gives EVERY SINGLE triple table for EVERY SINGLE ONE of the 224 strong starters paired with M_sym!

struct Triple { int a, b, c; };
vector<Triple> all_triples;
int triple_orbit[680];
int mult_triple[17][680];

int edge_id[17][17];
pair<int,int> id_edge[120];
int edge_sum[120];
int mult_edge[17][120];

struct Mask120 {
    uint64_t lo = 0, hi = 0;
    void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    bool disjoint(const Mask120& o) const { return ((lo & o.lo) | (hi & o.hi)) == 0; }
    Mask120 operator|(const Mask120& o) const { return {lo | o.lo, hi | o.hi}; }
    bool operator<(const Mask120& o) const { return lo != o.lo ? lo < o.lo : hi < o.hi; }
};

struct Mask680 {
    uint64_t w[11] = {};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    bool disjoint(const Mask680& o) const {
        uint64_t acc = 0;
        for (int i = 0; i < 11; ++i) acc |= (w[i] & o.w[i]);
        return acc == 0;
    }
    Mask680 operator|(const Mask680& o) const {
        Mask680 r;
        for (int i = 0; i < 11; ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }
};

struct Starter { array<int, 8> e; Mask120 m; bool strong, sym; };
vector<Starter> all_starters;
vector<int> strong_ids;
vector<array<int, 17>> mult_starter;
map<Mask120, int> mask_to_id;

int circ_diff(int a, int b) { int d = (a - b + 17) % 17; return d <= 8 ? d : 17 - d; }

void init_all() {
    map<array<int,3>, int> t_to_id, orb_id;
    for (int a = 0; a < 17; ++a)
        for (int b = a + 1; b < 17; ++b)
            for (int c = b + 1; c < 17; ++c) {
                int idx = (int)all_triples.size();
                all_triples.push_back({a, b, c});
                t_to_id[{a, b, c}] = idx;
                array<int,3> best = {99, 99, 99};
                for (int s = 0; s < 17; ++s) {
                    array<int,3> cur = {(a + s) % 17, (b + s) % 17, (c + s) % 17};
                    sort(cur.begin(), cur.end());
                    if (cur < best) best = cur;
                }
                auto it = orb_id.find(best);
                triple_orbit[idx] = (it == orb_id.end()) ? (orb_id[best] = (int)orb_id.size()) : it->second;
            }
    for (int i = 0; i < 680; ++i) {
        auto [a, b, c] = all_triples[i];
        for (int m = 1; m <= 16; ++m) {
            array<int,3> t = {(a * m) % 17, (b * m) % 17, (c * m) % 17};
            sort(t.begin(), t.end());
            mult_triple[m][i] = t_to_id.at(t);
        }
    }
    int idx = 0;
    for (int u = 1; u <= 16; ++u)
        for (int v = u + 1; v <= 16; ++v) {
            edge_id[u][v] = edge_id[v][u] = idx;
            id_edge[idx] = {u, v};
            edge_sum[idx] = (u + v) % 17;
            idx++;
        }
    for (int a = 1; a <= 16; ++a)
        for (int i = 0; i < 120; ++i) {
            int u = (id_edge[i].first * a) % 17, v = (id_edge[i].second * a) % 17;
            if (u > v) swap(u, v);
            mult_edge[a][i] = edge_id[u][v];
        }
    bool used[17] = {};
    array<int, 8> cur;
    function<void(int)> bt = [&](int d) {
        if (d == 9) {
            Starter s; s.e = cur; sort(s.e.begin(), s.e.end());
            int smask = 0; bool ok = true, is_sym = true;
            for (int eid : s.e) {
                s.m.set(eid); int sm = edge_sum[eid];
                if (sm == 0 || (smask & (1 << sm))) ok = false;
                smask |= (1 << sm);
                if (sm != 0) is_sym = false;
            }
            s.strong = ok; s.sym = is_sym;
            int id = (int)all_starters.size();
            all_starters.push_back(s);
            mask_to_id[s.m] = id;
            if (ok) strong_ids.push_back(id);
            return;
        }
        for (int u = 1; u <= 16; ++u) {
            if (used[u]) continue;
            for (int v : {(u + d) % 17, (u - d + 17) % 17}) {
                if (v > u && v != 0 && !used[v]) {
                    used[u] = used[v] = true; cur[d - 1] = edge_id[u][v]; bt(d + 1); used[u] = used[v] = false;
                }
            }
        }
    };
    bt(1);
    mult_starter.resize(all_starters.size());
    for (size_t i = 0; i < all_starters.size(); ++i) {
        for (int a = 1; a <= 16; ++a) {
            Mask120 nm;
            for (int eid : all_starters[i].e) nm.set(mult_edge[a][eid]);
            mult_starter[i][a] = mask_to_id.at(nm);
        }
    }
}

struct FastSolver {
    int nrows = 0;
    int row_to_tidx[456];
    int col_deg[160];
    int col_rows[160][16];
    struct alignas(64) RowMask { uint16_t ka[160]; uint16_t ko[160]; };
    RowMask rmask[456];
    uint64_t nodes = 0;
    vector<array<int, 40>> solutions;
    int cur_sol[40];

    void build(const set<pair<int,int>>& M1, const set<pair<int,int>>& M2) {
        set<pair<int,int>> forb = M1;
        for (auto e : M2) forb.insert(e);
        int edge_col[17][17];
        memset(edge_col, -1, sizeof(edge_col));
        int cidx = 0;
        for (int u = 0; u < 17; ++u)
            for (int v = u + 1; v < 17; ++v)
                if (!forb.count({u, v})) edge_col[u][v] = cidx++;
        nrows = 0;
        memset(col_deg, 0, sizeof(col_deg));
        int row_cols[456][4];
        for (int ti = 0; ti < 680; ++ti) {
            auto [a, b, c] = all_triples[ti];
            int c0 = edge_col[a][b], c1 = edge_col[a][c], c2 = edge_col[b][c];
            if (c0 < 0 || c1 < 0 || c2 < 0) continue;
            int c3 = 120 + triple_orbit[ti];
            int r = nrows++;
            row_to_tidx[r] = ti;
            row_cols[r][0] = c0; row_cols[r][1] = c1; row_cols[r][2] = c2; row_cols[r][3] = c3;
            for (int k = 0; k < 4; ++k) col_rows[row_cols[r][k]][col_deg[row_cols[r][k]]++] = r;
        }
        for (int r = 0; r < nrows; ++r) {
            for (int col = 0; col < 160; ++col) { rmask[r].ka[col] = 0xFFFF; rmask[r].ko[col] = 0; }
            bool dead[456] = {};
            for (int k = 0; k < 4; ++k) {
                int col = row_cols[r][k];
                rmask[r].ko[col] = 0x8000;
                for (int p = 0; p < col_deg[col]; ++p) dead[col_rows[col][p]] = true;
            }
            for (int col = 0; col < 160; ++col) {
                uint16_t mask = 0xFFFF;
                for (int p = 0; p < col_deg[col]; ++p) if (dead[col_rows[col][p]]) mask &= ~(1u << p);
                rmask[r].ka[col] = mask;
            }
        }
    }

    static bool verify_solution(const array<int, 40>& sol, const set<pair<int,int>>& M1, const set<pair<int,int>>& M2) {
        set<pair<int,int>> forb = M1;
        for (auto e : M2) forb.insert(e);
        bool orb_seen[40] = {};
        set<pair<int,int>> cov;
        for (int ti : sol) {
            int o = triple_orbit[ti];
            if (orb_seen[o]) return false;
            orb_seen[o] = true;
            auto [a, b, c] = all_triples[ti];
            pair<int,int> es[3] = {{a, b}, {a, c}, {b, c}};
            for (auto e : es) {
                if (forb.count(e)) return false;
                if (!cov.insert(e).second) return false;
            }
        }
        return cov.size() == 120;
    }

    void dfs(int depth, __m512i s0, __m512i s1, __m512i s2, __m512i s3, __m512i s4) {
        const __m512i zero  = _mm512_setzero_si512();
        const __m512i ones  = _mm512_set1_epi16(1);
        const __m512i low15 = _mm512_set1_epi16(0x7FFF);
        const __m512i hi1   = _mm512_set1_epi16((short)0x8000);
        const __m512i idx0  = _mm512_set_epi16(31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0);
        const __m512i idx1  = _mm512_add_epi16(idx0, _mm512_set1_epi16(32));
        const __m512i idx2  = _mm512_add_epi16(idx0, _mm512_set1_epi16(64));
        const __m512i idx3  = _mm512_add_epi16(idx0, _mm512_set1_epi16(96));
        const __m512i idx4  = _mm512_add_epi16(idx0, _mm512_set1_epi16(128));

        while (true) {
            nodes++;
            if (depth == 40) {
                array<int, 40> out;
                for (int i = 0; i < 40; ++i) out[i] = row_to_tidx[cur_sol[i]];
                sort(out.begin(), out.end());
                solutions.push_back(out);
                return;
            }
            if (_mm512_cmpeq_epi16_mask(s0, zero) | _mm512_cmpeq_epi16_mask(s1, zero) |
                _mm512_cmpeq_epi16_mask(s2, zero) | _mm512_cmpeq_epi16_mask(s3, zero) |
                _mm512_cmpeq_epi16_mask(s4, zero)) return;

            auto unit_mask = [&](__m512i s) -> __mmask32 {
                __m512i t = _mm512_or_si512(_mm512_and_si512(s, _mm512_sub_epi16(s, ones)), _mm512_and_si512(s, hi1));
                return _mm512_cmpeq_epi16_mask(t, zero);
            };
            int ucol = -1;
            __mmask32 u;
            if ((u = unit_mask(s0))) ucol = __builtin_ctz(u);
            else if ((u = unit_mask(s1))) ucol = 32 + __builtin_ctz(u);
            else if ((u = unit_mask(s2))) ucol = 64 + __builtin_ctz(u);
            else if ((u = unit_mask(s3))) ucol = 96 + __builtin_ctz(u);
            else if ((u = unit_mask(s4))) ucol = 128 + __builtin_ctz(u);

            if (ucol >= 0) {
                alignas(64) uint16_t arr[32];
                int blk = ucol >> 5, off = ucol & 31;
                if (blk == 0) _mm512_store_si512(arr, s0);
                else if (blk == 1) _mm512_store_si512(arr, s1);
                else if (blk == 2) _mm512_store_si512(arr, s2);
                else if (blk == 3) _mm512_store_si512(arr, s3);
                else _mm512_store_si512(arr, s4);
                int r = col_rows[ucol][__builtin_ctz(arr[off])];
                cur_sol[depth++] = r;
                const __m512i* ka = (const __m512i*)rmask[r].ka;
                const __m512i* ko = (const __m512i*)rmask[r].ko;
                s0 = _mm512_or_si512(_mm512_and_si512(s0, ka[0]), ko[0]);
                s1 = _mm512_or_si512(_mm512_and_si512(s1, ka[1]), ko[1]);
                s2 = _mm512_or_si512(_mm512_and_si512(s2, ka[2]), ko[2]);
                s3 = _mm512_or_si512(_mm512_and_si512(s3, ka[3]), ko[3]);
                s4 = _mm512_or_si512(_mm512_and_si512(s4, ka[4]), ko[4]);
                continue;
            }
            break;
        }

        auto score = [&](__m512i s, __m512i id) -> __m512i {
            __m512i cnt = _mm512_popcnt_epi16(_mm512_and_si512(s, low15));
            __m512i cov = _mm512_and_si512(s, hi1);
            return _mm512_or_si512(_mm512_or_si512(_mm512_slli_epi16(cnt, 8), cov), id);
        };
        __m512i mn = _mm512_min_epu16(
            _mm512_min_epu16(_mm512_min_epu16(score(s0, idx0), score(s1, idx1)),
                             _mm512_min_epu16(score(s2, idx2), score(s3, idx3))),
            score(s4, idx4));
        __m256i mn256 = _mm256_min_epu16(_mm512_castsi512_si256(mn), _mm512_extracti64x4_epi64(mn, 1));
        __m128i mn128 = _mm_min_epu16(_mm256_castsi256_si128(mn256), _mm256_extracti128_si256(mn256, 1));
        int best_col = (uint16_t)_mm_extract_epi16(_mm_minpos_epu16(mn128), 0) & 0xFF;

        alignas(64) uint16_t arr[32];
        int blk = best_col >> 5, off = best_col & 31;
        if (blk == 0) _mm512_store_si512(arr, s0);
        else if (blk == 1) _mm512_store_si512(arr, s1);
        else if (blk == 2) _mm512_store_si512(arr, s2);
        else if (blk == 3) _mm512_store_si512(arr, s3);
        else _mm512_store_si512(arr, s4);

        uint16_t bits = arr[off] & 0x7FFF;
        while (bits) {
            int p = __builtin_ctz(bits);
            bits &= bits - 1;
            int r = col_rows[best_col][p];
            cur_sol[depth] = r;
            const __m512i* ka = (const __m512i*)rmask[r].ka;
            const __m512i* ko = (const __m512i*)rmask[r].ko;
            dfs(depth + 1,
                _mm512_or_si512(_mm512_and_si512(s0, ka[0]), ko[0]),
                _mm512_or_si512(_mm512_and_si512(s1, ka[1]), ko[1]),
                _mm512_or_si512(_mm512_and_si512(s2, ka[2]), ko[2]),
                _mm512_or_si512(_mm512_and_si512(s3, ka[3]), ko[3]),
                _mm512_or_si512(_mm512_and_si512(s4, ka[4]), ko[4]));
        }
    }

    void solve(const set<pair<int,int>>& M1, const set<pair<int,int>>& M2) {
        build(M1, M2);
        alignas(64) uint16_t init[160];
        for (int c = 0; c < 160; ++c) init[c] = (uint16_t)((1u << col_deg[c]) - 1u);
        const __m512i* v = (const __m512i*)init;
        nodes = 0; solutions.clear();
        dfs(0, v[0], v[1], v[2], v[3], v[4]);
        for (auto& sol : solutions) {
            if (!verify_solution(sol, M1, M2)) { cerr << "VERIFY FAIL!\n"; exit(1); }
        }
    }
};

set<pair<int,int>> starter_to_set(int sid) {
    set<pair<int,int>> res;
    for (int eid : all_starters[sid].e) res.insert(id_edge[eid]);
    return res;
}

int main() {
    init_all();
    int sym_id = -1;
    for (size_t i = 0; i < all_starters.size(); ++i) if (all_starters[i].sym) sym_id = (int)i;
    auto M_sym = starter_to_set(sym_id);

    // Find the 14 Z17*-orbit representatives of strong starters
    set<int> seen;
    vector<int> strong_reps;
    for (int sid : strong_ids) {
        if (seen.count(sid)) continue;
        strong_reps.push_back(sid);
        for (int a = 1; a <= 16; ++a) seen.insert(mult_starter[sid][a]);
    }
    assert(strong_reps.size() == 14);

    // Enumerate ALL 14 strong-starter orbits paired with M_sym across 2 threads!
    vector<vector<array<int, 40>>> rep_sols(14);
    vector<uint64_t> rep_nodes(14);
    atomic<int> next_o{0};
    auto worker = [&]() {
        while (true) {
            int o = next_o.fetch_add(1);
            if (o >= 14) break;
            auto t0 = chrono::steady_clock::now();
            FastSolver fs;
            fs.solve(M_sym, starter_to_set(strong_reps[o]));
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            rep_sols[o] = std::move(fs.solutions);
            rep_nodes[o] = fs.nodes;
            fprintf(stderr, "orb %2d (sid=%4d): tables=%zu nodes=%llu dt=%.2fs\n",
                    o, strong_reps[o], rep_sols[o].size(), (unsigned long long)rep_nodes[o], dt);
            fflush(stderr);
        }
    };
    thread t0(worker), t1(worker);
    t0.join(); t1.join();

    // Save ALL 14 canonical strong-orbit table families!
    ofstream tf("sym_14strong_tables.txt");
    size_t total_rep_tables = 0;
    for (int o = 0; o < 14; ++o) {
        total_rep_tables += rep_sols[o].size();
        tf << "ORB " << o << " " << strong_reps[o] << " " << rep_sols[o].size() << "\n";
        for (auto& sol : rep_sols[o]) {
            for (int k = 0; k < 40; ++k) tf << (k ? " " : "") << sol[k];
            tf << "\n";
        }
    }
    cout << "Enumerated ALL 14 strong-starter orbits vs M_sym! Total canonical tables: " << total_rep_tables << "\n";

    // Expand to ALL 224 strong starters (mapping sid -> Mask680 vector) and verify from scratch!
    map<int, vector<Mask680>> strong_masks;
    for (int o = 0; o < 14; ++o) {
        int rep = strong_reps[o];
        for (int a = 1; a <= 16; ++a) {
            int sid = mult_starter[rep][a];
            if (strong_masks.count(sid)) continue;
            auto M2 = starter_to_set(sid);
            vector<Mask680> ms;
            ms.reserve(rep_sols[o].size());
            for (const auto& sol : rep_sols[o]) {
                array<int, 40> nsol;
                Mask680 m;
                for (int k = 0; k < 40; ++k) {
                    int nt = mult_triple[a][sol[k]];
                    nsol[k] = nt;
                    m.set(nt);
                }
                if (!FastSolver::verify_solution(nsol, M_sym, M2)) { cerr << "MULT VERIFY FAIL!\n"; exit(1); }
                ms.push_back(m);
            }
            strong_masks[sid] = std::move(ms);
        }
    }
    assert(strong_masks.size() == 224);

    // Helper: test whether an ordered list of strong starters has ANY pairwise-disjoint triple tables with M_sym!
    auto has_compat = [&](const vector<int>& sids) -> uint64_t {
        vector<int> ord = sids;
        sort(ord.begin(), ord.end(), [&](int a, int b) { return strong_masks[a].size() < strong_masks[b].size(); });
        uint64_t cnt = 0;
        function<void(int, Mask680)> rec = [&](int idx, Mask680 used) {
            int sid = ord[idx];
            for (const auto& m : strong_masks[sid]) {
                if (used.disjoint(m)) {
                    if (idx + 1 == (int)ord.size()) cnt++;
                    else rec(idx + 1, used | m);
                }
            }
        };
        Mask680 empty;
        rec(0, empty);
        return cnt;
    };

    // 1. Test ALL 62 with_sym partitions from all69_parts.txt (strong >= 8)!
    ifstream pf("all69_parts.txt");
    int p_idx = 0, sym_tested = 0, sym_killed_by_6 = 0, sym_killed_by_7 = 0, sym_killed_by_8 = 0, sym_survived = 0;
    string line;
    while (getline(pf, line)) {
        stringstream ss(line);
        vector<int> p;
        int x;
        while (ss >> x) p.push_back(x);
        if (p.size() != 15) continue;
        bool has_sym = false;
        vector<int> s_nbrs;
        for (int sid : p) {
            if (sid == sym_id) has_sym = true;
            else if (all_starters[sid].strong) s_nbrs.push_back(sid);
        }
        if (has_sym) {
            sym_tested++;
            // Test all strong neighbors simultaneously (first 6, then 7, then all 8..10)
            bool dead6 = false;
            // Try first 6 strong starters first (fast!)
            if (has_compat(vector<int>(s_nbrs.begin(), s_nbrs.begin() + 6)) == 0) {
                dead6 = true;
                sym_killed_by_6++;
            } else {
                // Check if ANY 6-subset of s_nbrs fails, else check 7, else check all s_nbrs!
                bool found_dead6 = false;
                int m = (int)s_nbrs.size();
                vector<int> sub(6);
                function<void(int,int)> try6 = [&](int st, int k) {
                    if (found_dead6) return;
                    if (k == 6) { if (has_compat(sub) == 0) found_dead6 = true; return; }
                    for (int i = st; i <= m - (6 - k); ++i) { sub[k] = s_nbrs[i]; try6(i + 1, k + 1); }
                };
                try6(0, 0);
                if (found_dead6) { dead6 = true; sym_killed_by_6++; }
                else if (has_compat(vector<int>(s_nbrs.begin(), s_nbrs.begin() + 7)) == 0) sym_killed_by_7++;
                else if (has_compat(s_nbrs) == 0) sym_killed_by_8++;
                else { sym_survived++; cout << "  SURVIVED with_sym part #" << p_idx << "!\n"; }
            }
        }
        p_idx++;
    }
    cout << "62 with_sym strong>=8 partitions: tested=" << sym_tested
         << " killed_by_6=" << sym_killed_by_6
         << " killed_by_7=" << sym_killed_by_7
         << " killed_by_8=" << sym_killed_by_8
         << " SURVIVED=" << sym_survived << "\n" << flush;

    return sym_tested != 62 || sym_survived != 0;
}
