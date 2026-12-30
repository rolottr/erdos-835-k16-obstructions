#include <bits/stdc++.h>
using namespace std;

// Exhaustively test ALL 1,407,664 orbit-reduced strong 7-cliques (and ALL 772,066 reach-7 strong 6-cliques)
// against M_sym using precomputed 512-bit table-disjointness bitsets!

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
    bool disjoint(const Mask120& o) const { return ((lo & o.lo) | (hi & o.hi)) == 0; }
    bool operator<(const Mask120& o) const { return lo != o.lo ? lo < o.lo : hi < o.hi; }
};

struct Mask680 {
    uint64_t w[11] = {};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool disjoint(const Mask680& o) const {
        for (int i = 0; i < 11; ++i) if (w[i] & o.w[i]) return false;
        return true;
    }
};

struct Bits512 {
    uint64_t w[8] = {};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool any() const {
        return (w[0] | w[1] | w[2] | w[3] | w[4] | w[5] | w[6] | w[7]) != 0;
    }
    Bits512 operator&(const Bits512& o) const {
        Bits512 r;
        for (int i = 0; i < 8; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
};

struct Starter { array<int, 8> e; Mask120 m; bool strong, sym; };
vector<Starter> all_starters;
vector<int> strong_ids;
vector<array<int, 17>> mult_starter;
map<Mask120, int> mask_to_id;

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

int main() {
    auto T_start = chrono::steady_clock::now();
    init_all();
    const int NS = 224;
    if (strong_ids.size() != NS) return 2;
    vector<int> s_to_local(all_starters.size(), -1);
    for (int i = 0; i < NS; ++i) s_to_local[strong_ids[i]] = i;

    vector<vector<Mask680>> masks(NS);
    ifstream tf("sym_14strong_tables.txt");
    string tag;
    while (tf >> tag) {
        int o, rep, nsol;
        if (!(tf >> o >> rep >> nsol) || tag != "ORB" || rep < 0 ||
            rep >= (int)all_starters.size() || s_to_local[rep] < 0 ||
            nsol <= 0 || nsol > 512) return 2;
        vector<array<int, 40>> sols(nsol);
        for (int i = 0; i < nsol; ++i)
            for (int k = 0; k < 40; ++k) if (!(tf >> sols[i][k]) || sols[i][k] < 0 || sols[i][k] >= 680) return 2;
        for (int a = 1; a <= 16; ++a) {
            int loc = s_to_local[mult_starter[rep][a]];
            if (!masks[loc].empty()) continue;
            masks[loc].reserve(nsol);
            for (const auto& sol : sols) {
                Mask680 m;
                for (int k = 0; k < 40; ++k) m.set(mult_triple[a][sol[k]]);
                masks[loc].push_back(m);
            }
        }
    }

    // Build adjacency + edge index for precomputed Bits512 compatibility tables!
    for (const auto& domain : masks) if (domain.empty()) return 2;
    vector<bitset<256>> adj(NS);
    int pair_id[NS][NS];
    memset(pair_id, -1, sizeof(pair_id));
    vector<pair<int,int>> ordered_pairs;
    for (int i = 0; i < NS; ++i)
        for (int j = 0; j < NS; ++j)
            if (i != j && all_starters[strong_ids[i]].m.disjoint(all_starters[strong_ids[j]].m)) {
                adj[i].set(j);
                pair_id[i][j] = (int)ordered_pairs.size();
                ordered_pairs.push_back({i, j});
            }
    cout << "Ordered edge-disjoint strong pairs: " << ordered_pairs.size() << "\n" << flush;

    // Precompute ok_bits[pid][ti] = Bits512 of tables of v compatible with table ti of u
    vector<vector<Bits512>> ok_bits(ordered_pairs.size());
    {
        auto tb0 = chrono::steady_clock::now();
        // Fill unordered pairs (u < v) in parallel on 2 threads, setting both (u,v) and (v,u)!
        vector<pair<int,int>> upairs;
        for (int u = 0; u < NS; ++u)
            for (int v = u + 1; v < NS; ++v)
                if (adj[u].test(v)) upairs.push_back({u, v});
        for (size_t pid = 0; pid < ordered_pairs.size(); ++pid)
            ok_bits[pid].resize(masks[ordered_pairs[pid].first].size());

        atomic<size_t> nxt{0};
        auto bworker = [&]() {
            while (true) {
                size_t k = nxt.fetch_add(1);
                if (k >= upairs.size()) break;
                int u = upairs[k].first, v = upairs[k].second;
                int pid_uv = pair_id[u][v], pid_vu = pair_id[v][u];
                const auto& mu = masks[u];
                const auto& mv = masks[v];
                int nu = (int)mu.size(), nv = (int)mv.size();
                for (int i = 0; i < nu; ++i) {
                    Bits512 b;
                    for (int j = 0; j < nv; ++j) {
                        if (mu[i].disjoint(mv[j])) {
                            b.set(j);
                            ok_bits[pid_vu][j].set(i);
                        }
                    }
                    ok_bits[pid_uv][i] = b;
                }
            }
        };
        thread bt0(bworker), bt1(bworker);
        bt0.join(); bt1.join();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - tb0).count();
        cout << "Built all Bits512 compatibility tables in " << fixed << setprecision(2) << dt << "s\n" << flush;
    }

    // Orbit decomposition of strong starters
    vector<bool> seen(NS, false);
    vector<int> orb_reps, orb_of(NS, -1);
    for (int i = 0; i < NS; ++i) {
        if (seen[i]) continue;
        int oid = (int)orb_reps.size();
        orb_reps.push_back(i);
        for (int a = 1; a <= 16; ++a) {
            int loc = s_to_local[mult_starter[strong_ids[i]][a]];
            seen[loc] = true; orb_of[loc] = oid;
        }
    }

    auto color_bound = [&](const vector<int>& cand) -> int {
        int n = (int)cand.size();
        bitset<256> rem;
        for (int i = 0; i < n; ++i) rem.set(i);
        int colors = 0;
        while (rem.any()) {
            colors++;
            bitset<256> cur_set = rem;
            while (cur_set.any()) {
                int i = cur_set._Find_first();
                rem.reset(i); cur_set.reset(i);
                int u = cand[i];
                for (int j = cur_set._Find_first(); j < n; j = cur_set._Find_next(j))
                    if (adj[u].test(cand[j])) cur_set.reset(j);
            }
        }
        return colors;
    };

    // Generate all reach-7 depth-2 tasks (v0, v1, cand2) to parallelize cleanly across 2 threads!
    struct Task { int v0, v1; vector<int> cand2; };
    vector<Task> tasks;
    for (int oid = 0; oid < 14; ++oid) {
        int v0 = orb_reps[oid];
        vector<int> cand1;
        for (int j = 0; j < NS; ++j)
            if (adj[v0].test(j) && (orb_of[j] > oid || (orb_of[j] == oid && j > v0))) cand1.push_back(j);
        if ((int)cand1.size() < 6 || color_bound(cand1) < 6) continue;
        for (size_t i = 0; i + 6 <= cand1.size(); ++i) {
            int v1 = cand1[i];
            vector<int> cand2;
            for (size_t j = i + 1; j < cand1.size(); ++j)
                if (adj[v1].test(cand1[j])) cand2.push_back(cand1[j]);
            if ((int)cand2.size() >= 5 && color_bound(cand2) >= 5)
                tasks.push_back({v0, v1, std::move(cand2)});
        }
    }
    cout << "Reach-7 depth-2 tasks: " << tasks.size() << "\n" << flush;

    atomic<size_t> next_task{0};
    atomic<uint64_t> tot_d6_tested{0}, tot_d6_sat{0}, tot_d6_sols{0};
    atomic<uint64_t> tot_d7_tested{0}, tot_d7_sat{0};
    mutex out_mtx;
    vector<array<int, 7>> found7;
    vector<array<int, 6>> sample6;

    // Shared-prefix table tuple representation at depth d:
    // At depth 2: (t0, t1)
    // At depth 3: (t0, t1, t2)
    // At depth 4: (t0, t1, t2, t3)
    // At depth 5: (t0, t1, t2, t3, t4)
    // At depth 6: (t0, t1, t2, t3, t4, t5)
    struct Tup2 { uint16_t t0, t1; };
    struct Tup3 { uint16_t t0, t1, t2; };
    struct Tup4 { uint16_t t0, t1, t2, t3; };
    struct Tup5 { uint16_t t0, t1, t2, t3, t4; };
    struct Tup6 { uint16_t t0, t1, t2, t3, t4, t5; };

    auto run_worker = [&]() {
        vector<Tup2> L2; L2.reserve(20000);
        vector<Tup3> L3; L3.reserve(45000);
        vector<Tup4> L4; L4.reserve(8000);
        vector<Tup5> L5; L5.reserve(256);
        vector<Tup6> L6; L6.reserve(32);

        while (true) {
            size_t tid = next_task.fetch_add(1);
            if (tid >= tasks.size()) break;
            const auto& tk = tasks[tid];
            int v0 = tk.v0, v1 = tk.v1;
            const auto& cand2 = tk.cand2;

            // Build L2 for (v0, v1)
            L2.clear();
            int pid01 = pair_id[v0][v1];
            int n0 = (int)masks[v0].size();
            for (int t0 = 0; t0 < n0; ++t0) {
                const Bits512& b = ok_bits[pid01][t0];
                for (int w = 0; w < 8; ++w) {
                    uint64_t x = b.w[w];
                    while (x) {
                        int t1 = (w << 6) + __builtin_ctzll(x);
                        x &= x - 1;
                        L2.push_back({(uint16_t)t0, (uint16_t)t1});
                    }
                }
            }
            if (L2.empty()) continue;

            for (size_t i2 = 0; i2 + 5 <= cand2.size(); ++i2) {
                int v2 = cand2[i2];
                vector<int> cand3;
                for (size_t j = i2 + 1; j < cand2.size(); ++j)
                    if (adj[v2].test(cand2[j])) cand3.push_back(cand2[j]);
                if ((int)cand3.size() < 4 || color_bound(cand3) < 4) continue;

                // Build L3 for (v0, v1, v2)
                L3.clear();
                int pid02 = pair_id[v0][v2], pid12 = pair_id[v1][v2];
                for (const auto& u : L2) {
                    const Bits512& b0 = ok_bits[pid02][u.t0];
                    const Bits512& b1 = ok_bits[pid12][u.t1];
                    for (int w = 0; w < 8; ++w) {
                        uint64_t x = b0.w[w] & b1.w[w];
                        while (x) {
                            int t2 = (w << 6) + __builtin_ctzll(x);
                            x &= x - 1;
                            L3.push_back({u.t0, u.t1, (uint16_t)t2});
                        }
                    }
                }
                if (L3.empty()) continue;

                for (size_t i3 = 0; i3 + 4 <= cand3.size(); ++i3) {
                    int v3 = cand3[i3];
                    vector<int> cand4;
                    for (size_t j = i3 + 1; j < cand3.size(); ++j)
                        if (adj[v3].test(cand3[j])) cand4.push_back(cand3[j]);
                    if ((int)cand4.size() < 3 || color_bound(cand4) < 3) continue;

                    // Build L4 for (v0, v1, v2, v3)
                    L4.clear();
                    int pid03 = pair_id[v0][v3], pid13 = pair_id[v1][v3], pid23 = pair_id[v2][v3];
                    for (const auto& u : L3) {
                        const Bits512& b0 = ok_bits[pid03][u.t0];
                        const Bits512& b1 = ok_bits[pid13][u.t1];
                        const Bits512& b2 = ok_bits[pid23][u.t2];
                        for (int w = 0; w < 8; ++w) {
                            uint64_t x = b0.w[w] & b1.w[w] & b2.w[w];
                            while (x) {
                                int t3 = (w << 6) + __builtin_ctzll(x);
                                x &= x - 1;
                                L4.push_back({u.t0, u.t1, u.t2, (uint16_t)t3});
                            }
                        }
                    }
                    if (L4.empty()) continue;

                    for (size_t i4 = 0; i4 + 3 <= cand4.size(); ++i4) {
                        int v4 = cand4[i4];
                        vector<int> cand5;
                        for (size_t j = i4 + 1; j < cand4.size(); ++j)
                            if (adj[v4].test(cand4[j])) cand5.push_back(cand4[j]);
                        if ((int)cand5.size() < 2 || color_bound(cand5) < 2) continue;

                        // Build L5 for (v0..v4)
                        L5.clear();
                        int pid04 = pair_id[v0][v4], pid14 = pair_id[v1][v4], pid24 = pair_id[v2][v4], pid34 = pair_id[v3][v4];
                        for (const auto& u : L4) {
                            const Bits512& b0 = ok_bits[pid04][u.t0];
                            const Bits512& b1 = ok_bits[pid14][u.t1];
                            const Bits512& b2 = ok_bits[pid24][u.t2];
                            const Bits512& b3 = ok_bits[pid34][u.t3];
                            for (int w = 0; w < 8; ++w) {
                                uint64_t x = b0.w[w] & b1.w[w] & b2.w[w] & b3.w[w];
                                while (x) {
                                    int t4 = (w << 6) + __builtin_ctzll(x);
                                    x &= x - 1;
                                    L5.push_back({u.t0, u.t1, u.t2, u.t3, (uint16_t)t4});
                                }
                            }
                        }
                        if (L5.empty()) continue;

                        for (size_t i5 = 0; i5 + 2 <= cand5.size(); ++i5) {
                            int v5 = cand5[i5];
                            vector<int> cand6;
                            for (size_t j = i5 + 1; j < cand5.size(); ++j)
                                if (adj[v5].test(cand5[j])) cand6.push_back(cand5[j]);
                            if (cand6.empty()) continue;

                            tot_d6_tested.fetch_add(1, memory_order_relaxed);
                            L6.clear();
                            int pid05 = pair_id[v0][v5], pid15 = pair_id[v1][v5], pid25 = pair_id[v2][v5],
                                pid35 = pair_id[v3][v5], pid45 = pair_id[v4][v5];
                            for (const auto& u : L5) {
                                const Bits512& b0 = ok_bits[pid05][u.t0];
                                const Bits512& b1 = ok_bits[pid15][u.t1];
                                const Bits512& b2 = ok_bits[pid25][u.t2];
                                const Bits512& b3 = ok_bits[pid35][u.t3];
                                const Bits512& b4 = ok_bits[pid45][u.t4];
                                for (int w = 0; w < 8; ++w) {
                                    uint64_t x = b0.w[w] & b1.w[w] & b2.w[w] & b3.w[w] & b4.w[w];
                                    while (x) {
                                        int t5 = (w << 6) + __builtin_ctzll(x);
                                        x &= x - 1;
                                        L6.push_back({u.t0, u.t1, u.t2, u.t3, u.t4, (uint16_t)t5});
                                    }
                                }
                            }
                            if (L6.empty()) continue;
                            tot_d6_sat.fetch_add(1, memory_order_relaxed);
                            tot_d6_sols.fetch_add(L6.size(), memory_order_relaxed);
                            {
                                lock_guard<mutex> lk(out_mtx);
                                if (sample6.size() < 10)
                                    sample6.push_back({strong_ids[v0], strong_ids[v1], strong_ids[v2], strong_ids[v3], strong_ids[v4], strong_ids[v5]});
                            }
                            // Check EVERY 7th neighbor v6 in cand6!
                            for (int v6 : cand6) {
                                tot_d7_tested.fetch_add(1, memory_order_relaxed);
                                int pid06 = pair_id[v0][v6], pid16 = pair_id[v1][v6], pid26 = pair_id[v2][v6],
                                    pid36 = pair_id[v3][v6], pid46 = pair_id[v4][v6], pid56 = pair_id[v5][v6];
                                bool ok7 = false;
                                for (const auto& u : L6) {
                                    const Bits512& b0 = ok_bits[pid06][u.t0];
                                    const Bits512& b1 = ok_bits[pid16][u.t1];
                                    const Bits512& b2 = ok_bits[pid26][u.t2];
                                    const Bits512& b3 = ok_bits[pid36][u.t3];
                                    const Bits512& b4 = ok_bits[pid46][u.t4];
                                    const Bits512& b5 = ok_bits[pid56][u.t5];
                                    for (int w = 0; w < 8; ++w) {
                                        if (b0.w[w] & b1.w[w] & b2.w[w] & b3.w[w] & b4.w[w] & b5.w[w]) {
                                            ok7 = true; break;
                                        }
                                    }
                                    if (ok7) break;
                                }
                                if (ok7) {
                                    tot_d7_sat.fetch_add(1, memory_order_relaxed);
                                    lock_guard<mutex> lk(out_mtx);
                                    found7.push_back({strong_ids[v0], strong_ids[v1], strong_ids[v2], strong_ids[v3], strong_ids[v4], strong_ids[v5], strong_ids[v6]});
                                    cout << "  !!! FOUND COMPATIBLE STRONG 7-CLIQUE WITH M_sym !!!\n" << flush;
                                }
                            }
                        }
                    }
                }
            }
            if ((tid + 1) % 100 == 0 || tid + 1 == tasks.size()) {
                lock_guard<mutex> lk(out_mtx);
                fprintf(stderr, "progress %zu/%zu tasks: d6_tested=%llu d6_sat=%llu d7_sat=%llu\n",
                        tid + 1, tasks.size(),
                        (unsigned long long)tot_d6_tested.load(),
                        (unsigned long long)tot_d6_sat.load(),
                        (unsigned long long)tot_d7_sat.load());
                fflush(stderr);
            }
        }
    };

    thread w0(run_worker), w1(run_worker);
    w0.join(); w1.join();

    double total_dt = chrono::duration<double>(chrono::steady_clock::now() - T_start).count();
    cout << "\n=== UNIVERSAL M_sym + STRONG 7-CLIQUE EXHAUSTIVE RESULT (" << fixed << setprecision(2) << total_dt << "s) ===\n";
    cout << "Reach-7 strong 6-cliques tested: " << tot_d6_tested.load() << "\n";
    cout << "Compatible reach-7 strong 6-cliques: " << tot_d6_sat.load() << " (total 6-table solutions: " << tot_d6_sols.load() << ")\n";
    cout << "Strong 7-cliques extending compatible 6-cliques tested: " << tot_d7_tested.load() << "\n";
    cout << "COMPATIBLE STRONG 7-CLIQUES WITH M_sym: " << tot_d7_sat.load() << "\n";
    for (size_t i = 0; i < sample6.size(); ++i) {
        cout << "  sample compatible 6-clique[" << i << "]:";
        for (int sid : sample6[i]) cout << " " << sid;
        cout << "\n";
    }
    return tot_d7_sat.load() != 0;
}
