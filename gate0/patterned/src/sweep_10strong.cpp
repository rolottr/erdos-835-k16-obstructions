#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;

struct Triple { int a, b, c; };
vector<Triple> all_triples;
int triple_orbit[680];
int neg_triple[680];
int mult_triple[17][680];

int circ_diff(int a, int b) {
    int d = (a - b + 17) % 17;
    return d <= 8 ? d : 17 - d;
}

void init_triples() {
    all_triples.clear();
    map<array<int,3>, int> t_to_id;
    map<array<int,3>, int> orb_id;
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
                int oid = (it == orb_id.end()) ? (orb_id[best] = (int)orb_id.size()) : it->second;
                triple_orbit[idx] = oid;
            }
    assert(all_triples.size() == 680 && orb_id.size() == 40);
    for (int i = 0; i < 680; ++i) {
        auto [a, b, c] = all_triples[i];
        for (int m = 1; m <= 16; ++m) {
            array<int,3> t = {(a * m) % 17, (b * m) % 17, (c * m) % 17};
            sort(t.begin(), t.end());
            mult_triple[m][i] = t_to_id.at(t);
        }
        neg_triple[i] = mult_triple[16][i];
    }
}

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

struct PairSolver {
    int nrows = 0;
    int row_to_tidx[456];
    int col_deg[160];
    int col_rows[160][16];
    alignas(64) uint16_t kill_and[456][160];
    alignas(64) uint16_t kill_or[456][160];
    uint64_t nodes = 0;
    vector<array<int, 40>> solutions;
    int cur_sol[40];
    bool stop_at_first = false;

    bool build(const set<pair<int,int>>& M1, const set<pair<int,int>>& M2, const Mask680* banned = nullptr) {
        set<pair<int,int>> forb = M1;
        for (auto e : M2) forb.insert(e);
        if (forb.size() != 16) return false;

        int edge_col[17][17];
        memset(edge_col, -1, sizeof(edge_col));
        int cidx = 0;
        for (int u = 0; u < 17; ++u)
            for (int v = u + 1; v < 17; ++v)
                if (!forb.count({u, v})) edge_col[u][v] = cidx++;
        assert(cidx == 120);

        nrows = 0;
        memset(col_deg, 0, sizeof(col_deg));
        int row_cols[456][4];

        for (int ti = 0; ti < 680; ++ti) {
            if (banned && banned->test(ti)) continue;
            auto [a, b, c] = all_triples[ti];
            int c0 = edge_col[a][b], c1 = edge_col[a][c], c2 = edge_col[b][c];
            if (c0 < 0 || c1 < 0 || c2 < 0) continue;
            int c3 = 120 + triple_orbit[ti];
            int r = nrows++;
            row_to_tidx[r] = ti;
            row_cols[r][0] = c0; row_cols[r][1] = c1; row_cols[r][2] = c2; row_cols[r][3] = c3;
            for (int k = 0; k < 4; ++k) {
                int col = row_cols[r][k];
                int pos = col_deg[col]++;
                assert(pos < 15);
                col_rows[col][pos] = r;
            }
        }
        for (int c = 0; c < 160; ++c) if (col_deg[c] == 0) return false;

        for (int r = 0; r < nrows; ++r) {
            for (int col = 0; col < 160; ++col) {
                kill_and[r][col] = 0xFFFF;
                kill_or[r][col] = 0;
            }
            bool dead[456] = {};
            for (int k = 0; k < 4; ++k) {
                int col = row_cols[r][k];
                kill_or[r][col] = 0x8000;
                for (int p = 0; p < col_deg[col]; ++p) dead[col_rows[col][p]] = true;
            }
            for (int col = 0; col < 160; ++col) {
                uint16_t mask = 0xFFFF;
                for (int p = 0; p < col_deg[col]; ++p) {
                    if (dead[col_rows[col][p]]) mask &= ~(1u << p);
                }
                kill_and[r][col] = mask;
            }
        }
        return true;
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
        nodes++;
        if (depth == 40) {
            array<int, 40> out;
            for (int i = 0; i < 40; ++i) out[i] = row_to_tidx[cur_sol[i]];
            sort(out.begin(), out.end());
            solutions.push_back(out);
            return;
        }
        const __m512i low15 = _mm512_set1_epi16(0x7FFF);
        const __m512i hi1   = _mm512_set1_epi16((short)0x8000);
        const __m512i idx0  = _mm512_set_epi16(31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0);
        const __m512i idx1  = _mm512_add_epi16(idx0, _mm512_set1_epi16(32));
        const __m512i idx2  = _mm512_add_epi16(idx0, _mm512_set1_epi16(64));
        const __m512i idx3  = _mm512_add_epi16(idx0, _mm512_set1_epi16(96));
        const __m512i idx4  = _mm512_add_epi16(idx0, _mm512_set1_epi16(128));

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
        uint16_t best_val = (uint16_t)_mm_extract_epi16(_mm_minpos_epu16(mn128), 0);

        int best_deg = (best_val >> 8) & 0x7F;
        if (best_deg == 0) return;
        int best_col = best_val & 0xFF;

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
            const __m512i* ka = (const __m512i*)kill_and[r];
            const __m512i* ko = (const __m512i*)kill_or[r];
            dfs(depth + 1,
                _mm512_or_si512(_mm512_and_si512(s0, ka[0]), ko[0]),
                _mm512_or_si512(_mm512_and_si512(s1, ka[1]), ko[1]),
                _mm512_or_si512(_mm512_and_si512(s2, ka[2]), ko[2]),
                _mm512_or_si512(_mm512_and_si512(s3, ka[3]), ko[3]),
                _mm512_or_si512(_mm512_and_si512(s4, ka[4]), ko[4]));
            if (stop_at_first && !solutions.empty()) return;
        }
    }

    void solve(const set<pair<int,int>>& M1, const set<pair<int,int>>& M2, const Mask680* banned = nullptr, bool first_only = false) {
        nodes = 0;
        solutions.clear();
        stop_at_first = first_only;
        if (!build(M1, M2, banned)) return;
        alignas(64) uint16_t init[160];
        for (int c = 0; c < 160; ++c) init[c] = (uint16_t)((1u << col_deg[c]) - 1u);
        const __m512i* v = (const __m512i*)init;
        dfs(0, v[0], v[1], v[2], v[3], v[4]);
        for (auto& sol : solutions) {
            if (!verify_solution(sol, M1, M2)) { cerr << "VERIFY FAIL!\n"; exit(1); }
        }
    }
};

vector<set<pair<int,int>>> parse_partition(const string& path) {
    ifstream f(path);
    string s((istreambuf_iterator<char>(f)), {});
    vector<int> nums;
    for (size_t i = 0; i < s.size(); ) {
        if (isdigit(s[i])) {
            int x = 0;
            while (i < s.size() && isdigit(s[i])) x = x * 10 + (s[i++] - '0');
            nums.push_back(x);
        } else i++;
    }
    assert(nums.size() == 15 * 8 * 2);
    vector<set<pair<int,int>>> res(15);
    int idx = 0;
    for (int k = 0; k < 15; ++k)
        for (int e = 0; e < 8; ++e) {
            int u = nums[idx++], v = nums[idx++];
            if (u > v) swap(u, v);
            res[k].insert({u, v});
        }
    return res;
}

vector<set<pair<int,int>>> enum_all_starters() {
    vector<set<pair<int,int>>> res;
    bool used[17] = {};
    vector<pair<int,int>> cur;
    function<void(int)> bt = [&](int d) {
        if (d == 9) {
            res.emplace_back(cur.begin(), cur.end());
            return;
        }
        for (int u = 1; u <= 16; ++u) {
            if (used[u]) continue;
            for (int v : {(u + d) % 17, (u - d + 17) % 17}) {
                if (v > u && v != 0 && !used[v]) {
                    used[u] = used[v] = true;
                    cur.push_back({u, v});
                    bt(d + 1);
                    cur.pop_back();
                    used[u] = used[v] = false;
                }
            }
        }
    };
    bt(1);
    return res;
}

int main() {
    init_triples();
    auto part = parse_partition("blitz_partition.json");
    auto all_s = enum_all_starters();

    // Canonical 7 pairs for blitz_partition around center 14 (M_sym): {0,1,2,3,4,10,12}
    // Their negations are {9,8,7,6,5,11,13}
    vector<pair<int,int>> neg_pairs = {{0,9},{1,8},{2,7},{3,6},{4,5},{10,11},{12,13}};
    vector<vector<array<int, 40>>> all_sols(14);
    vector<uint64_t> all_nodes(14, 0);

    atomic<int> next_idx{0};
    auto worker = [&]() {
        while (true) {
            int idx = next_idx.fetch_add(1);
            if (idx >= (int)neg_pairs.size()) break;
            int y = neg_pairs[idx].first;
            int ny = neg_pairs[idx].second;
            auto t0 = chrono::steady_clock::now();
            PairSolver ps;
            ps.solve(part[14], part[y]);
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            all_sols[y] = ps.solutions;
            all_nodes[y] = ps.nodes;
            // Construct negated tables for ny and verify EVERY ONE from scratch!
            all_sols[ny].reserve(ps.solutions.size());
            for (const auto& sol : ps.solutions) {
                array<int, 40> nsol;
                for (int k = 0; k < 40; ++k) nsol[k] = neg_triple[sol[k]];
                sort(nsol.begin(), nsol.end());
                if (!PairSolver::verify_solution(nsol, part[14], part[ny])) {
                    cerr << "NEG VERIFY FAILED for " << ny << "\n";
                    exit(1);
                }
                all_sols[ny].push_back(nsol);
            }
            sort(all_sols[ny].begin(), all_sols[ny].end());
            fprintf(stderr, "done pair (14,%d) & neg (14,%d): tables=%zu nodes=%llu dt=%.2fs\n",
                    y, ny, all_sols[y].size(), (unsigned long long)ps.nodes, dt);
            fflush(stderr);
        }
    };
    thread th0(worker), th1(worker);
    th0.join(); th1.join();

    cout << "=== ALL 14 PAIRS AROUND CENTER 14 (M_sym) IN BLITZ PARTITION ===\n";
    for (int y = 0; y < 14; ++y) {
        cout << "pair (14," << y << "): tables=" << all_sols[y].size() << "\n";
    }

    // Build 680-bit masks
    vector<vector<Mask680>> masks(14);
    for (int y = 0; y < 14; ++y) {
        masks[y].resize(all_sols[y].size());
        for (size_t i = 0; i < all_sols[y].size(); ++i)
            for (int ti : all_sols[y][i]) masks[y][i].set(ti);
    }

    // Check the three sextets with exact prefix counts
    auto count_compat = [&](const vector<int>& nbrs, bool print_prefixes, vector<Mask680>* out_unions = nullptr) -> uint64_t {
        vector<uint64_t> counts(nbrs.size(), 0);
        function<void(int, Mask680)> rec = [&](int idx, Mask680 used) {
            int y = nbrs[idx];
            for (const auto& m : masks[y]) {
                if (used.disjoint(m)) {
                    counts[idx]++;
                    Mask680 nxt = used | m;
                    if (idx + 1 < (int)nbrs.size()) rec(idx + 1, nxt);
                    else if (out_unions) out_unions->push_back(nxt);
                }
            }
        };
        Mask680 empty;
        rec(0, empty);
        if (print_prefixes) {
            cout << "  nbrs [";
            for (size_t i = 0; i < nbrs.size(); ++i) cout << (i ? "," : "") << nbrs[i];
            cout << "] -> prefixes: ";
            for (size_t i = 0; i < counts.size(); ++i) cout << (i ? "," : "") << counts[i];
            cout << "\n";
        }
        return counts.back();
    };

    cout << "\n=== CHECKING THREE STAR PREFIXES ===\n";
    count_compat({0,1,2,3,4,5}, true);
    count_compat({0,1,4,9,8,5}, true);
    count_compat({0,1,2,9,8,7}, true);

    cout << "\n=== EXHAUSTIVE CHECK OF ALL C(14, 6) = 3003 SEXTETS AROUND CENTER 14 ===\n" << flush;
    int nonzero_6 = 0, nonzero_7_in_part = 0, nonzero_7_global = 0;
    uint64_t total_6_sols = 0;
    vector<pair<vector<int>, vector<Mask680>>> good6_all;

    // Pre-filter starters disjoint from part[14] (2240 starters)
    vector<set<pair<int,int>>> disj_sym;
    for (const auto& st : all_s) {
        bool ok = true;
        for (auto e : st) if (part[14].count(e)) { ok = false; break; }
        if (ok) disj_sym.push_back(st);
    }
    cout << "Starters disjoint from M_sym: " << disj_sym.size() << "\n" << flush;

    vector<int> comb(6);
    function<void(int, int)> gen6 = [&](int start, int k) {
        if (k == 6) {
            vector<int> ord = comb;
            sort(ord.begin(), ord.end(), [&](int a, int b){ return masks[a].size() < masks[b].size(); });
            vector<Mask680> unions;
            uint64_t cnt = count_compat(ord, false, &unions);
            if (cnt > 0) {
                nonzero_6++;
                total_6_sols += cnt;
                good6_all.push_back({comb, unions});
                // Check all 8 other blitz neighbors
                for (int z = 0; z < 14; ++z) {
                    if (find(comb.begin(), comb.end(), z) != comb.end()) continue;
                    for (const auto& u : unions) {
                        for (const auto& m : masks[z]) {
                            if (u.disjoint(m)) {
                                nonzero_7_in_part++;
                                cout << "  FOUND IN-PARTITION 7-NEIGHBOR! z=" << z << "\n";
                            }
                        }
                    }
                }
            }
            return;
        }
        for (int i = start; i <= 14 - (6 - k); ++i) {
            comb[k] = i;
            gen6(i + 1, k + 1);
        }
    };
    gen6(0, 0);
    cout << "Compatible 6-neighbor sets around center 14: " << nonzero_6 << " / 3003 (total 6-table solutions=" << total_6_sols << ")\n";
    cout << "In-partition 7-neighbor extensions: " << nonzero_7_in_part << "\n" << flush;

    // NOW TEST EVERY SINGLE COMPATIBLE 6-TABLE SOLUTION AGAINST ALL 2240 STARTERS DISJOINT FROM M_sym!
    int tested_ext = 0;
    for (size_t gi = 0; gi < good6_all.size(); ++gi) {
        const auto& sextet = good6_all[gi].first;
        const auto& unions = good6_all[gi].second;
        set<pair<int,int>> used_edges = part[14];
        for (int y : sextet) for (auto e : part[y]) used_edges.insert(e);
        // Find all starters disjoint from used_edges!
        vector<int> cand_s;
        for (size_t si = 0; si < disj_sym.size(); ++si) {
            bool ok = true;
            for (auto e : disj_sym[si]) if (used_edges.count(e)) { ok = false; break; }
            if (ok) cand_s.push_back((int)si);
        }
        for (size_t ui = 0; ui < unions.size(); ++ui) {
            for (int si : cand_s) {
                tested_ext++;
                PairSolver ps;
                ps.solve(part[14], disj_sym[si], &unions[ui], true);
                if (!ps.solutions.empty()) {
                    nonzero_7_global++;
                    cout << "  !!! GLOBAL 7-NEIGHBOR EXTENSION FOUND !!! sextet=";
                    for (int y : sextet) cout << y << ",";
                    cout << " starter_idx=" << si << "\n" << flush;
                }
            }
        }
        if (gi < 20) {
            cout << "  good6[" << gi << "] = [";
            for (size_t j = 0; j < 6; ++j) cout << (j ? "," : "") << sextet[j];
            cout << "] sols=" << unions.size() << " cand_7th_starters=" << cand_s.size() << "\n" << flush;
        }
    }
    cout << "Total (6-sol, cand-7th-starter) pairs tested globally: " << tested_ext << ", GLOBAL 7-neighbor extensions found: " << nonzero_7_global << "\n";
    return 0;
}
