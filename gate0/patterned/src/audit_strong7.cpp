#include <bits/stdc++.h>
using namespace std;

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
    init_all();
    // Re-run and verify:
    // (a) count exact d5-empty reach-7 nodes and skipped d6 children
    // (b) independently verify EVERY ONE of the 1262 6-table solutions directly against raw Mask680 triples
    // (c) find and export the unique 2-solution 6-clique as a compact JSON witness!
    const int NS = 224;
    if (strong_ids.size() != NS) return 2;
    vector<int> s_to_local(all_starters.size(), -1);
    for (int i = 0; i < NS; ++i) s_to_local[strong_ids[i]] = i;

    vector<vector<array<int, 40>>> raw_tables(NS);
    vector<vector<Mask680>> masks(NS);
    ifstream tf("sym_14strong_tables.txt");
    string tag;
    while (tf >> tag) {
        int o, rep, nsol; if (!(tf >> o >> rep >> nsol) || tag != "ORB" || rep < 0 ||
            rep >= (int)all_starters.size() || s_to_local[rep] < 0 ||
            nsol <= 0 || nsol > 512) return 2;
        vector<array<int, 40>> sols(nsol);
        for (int i = 0; i < nsol; ++i) for (int k = 0; k < 40; ++k) if (!(tf >> sols[i][k]) || sols[i][k] < 0 || sols[i][k] >= 680) return 2;
        for (int a = 1; a <= 16; ++a) {
            int loc = s_to_local[mult_starter[rep][a]];
            if (!masks[loc].empty()) continue;
            raw_tables[loc].reserve(nsol);
            masks[loc].reserve(nsol);
            for (const auto& sol : sols) {
                array<int, 40> ns; Mask680 m;
                for (int k = 0; k < 40; ++k) { ns[k] = mult_triple[a][sol[k]]; m.set(ns[k]); }
                sort(ns.begin(), ns.end());
                raw_tables[loc].push_back(ns);
                masks[loc].push_back(m);
            }
        }
    }

    for (const auto& domain : masks) if (domain.empty()) return 2;
    vector<bitset<256>> adj(NS);
    int pair_id[NS][NS]; memset(pair_id, -1, sizeof(pair_id));
    vector<pair<int,int>> ordered_pairs;
    for (int i = 0; i < NS; ++i)
        for (int j = 0; j < NS; ++j)
            if (i != j && all_starters[strong_ids[i]].m.disjoint(all_starters[strong_ids[j]].m)) {
                adj[i].set(j); pair_id[i][j] = (int)ordered_pairs.size(); ordered_pairs.push_back({i, j});
            }

    vector<vector<Bits512>> ok_bits(ordered_pairs.size());
    for (size_t pid = 0; pid < ordered_pairs.size(); ++pid)
        ok_bits[pid].resize(masks[ordered_pairs[pid].first].size());
    vector<pair<int,int>> upairs;
    for (int u = 0; u < NS; ++u) for (int v = u + 1; v < NS; ++v) if (adj[u].test(v)) upairs.push_back({u, v});
    atomic<size_t> nxt{0};
    auto bw = [&]() {
        while (true) {
            size_t k = nxt.fetch_add(1); if (k >= upairs.size()) break;
            int u = upairs[k].first, v = upairs[k].second;
            int puv = pair_id[u][v], pvu = pair_id[v][u];
            for (size_t i = 0; i < masks[u].size(); ++i) {
                Bits512 b;
                for (size_t j = 0; j < masks[v].size(); ++j)
                    if (masks[u][i].disjoint(masks[v][j])) { b.set(j); ok_bits[pvu][j].set(i); }
                ok_bits[puv][i] = b;
            }
        }
    };
    thread b0(bw), b1(bw); b0.join(); b1.join();

    vector<bool> seen(NS, false);
    vector<int> orb_reps, orb_of(NS, -1);
    for (int i = 0; i < NS; ++i) {
        if (seen[i]) continue;
        int oid = (int)orb_reps.size(); orb_reps.push_back(i);
        for (int a = 1; a <= 16; ++a) { int loc = s_to_local[mult_starter[strong_ids[i]][a]]; seen[loc] = true; orb_of[loc] = oid; }
    }
    auto color_bound = [&](const vector<int>& cand) -> int {
        int n = (int)cand.size(); bitset<256> rem; for (int i = 0; i < n; ++i) rem.set(i);
        int colors = 0;
        while (rem.any()) {
            colors++; bitset<256> cur_set = rem;
            while (cur_set.any()) {
                int i = cur_set._Find_first(); rem.reset(i); cur_set.reset(i); int u = cand[i];
                for (int j = cur_set._Find_first(); j < n; j = cur_set._Find_next(j)) if (adj[u].test(cand[j])) cur_set.reset(j);
            }
        }
        return colors;
    };

    struct Task { int v0, v1; vector<int> cand2; };
    vector<Task> tasks;
    for (int oid = 0; oid < 14; ++oid) {
        int v0 = orb_reps[oid]; vector<int> cand1;
        for (int j = 0; j < NS; ++j) if (adj[v0].test(j) && (orb_of[j] > oid || (orb_of[j] == oid && j > v0))) cand1.push_back(j);
        if ((int)cand1.size() < 6 || color_bound(cand1) < 6) continue;
        for (size_t i = 0; i + 6 <= cand1.size(); ++i) {
            int v1 = cand1[i]; vector<int> cand2;
            for (size_t j = i + 1; j < cand1.size(); ++j) if (adj[v1].test(cand1[j])) cand2.push_back(cand1[j]);
            if ((int)cand2.size() >= 5 && color_bound(cand2) >= 5) tasks.push_back({v0, v1, std::move(cand2)});
        }
    }

    atomic<size_t> nt{0};
    atomic<uint64_t> d5_empty{0}, d6_skipped{0}, d6_tested{0}, d6_sat{0}, d6_sols_verified{0}, d7_tested{0}, d7_sat{0};
    mutex mtx;
    string witness2_json;

    struct T2 { uint16_t t0, t1; };
    struct T3 { uint16_t t0, t1, t2; };
    struct T4 { uint16_t t0, t1, t2, t3; };
    struct T5 { uint16_t t0, t1, t2, t3, t4; };
    struct T6 { uint16_t t0, t1, t2, t3, t4, t5; };

    auto worker = [&]() {
        vector<T2> L2; vector<T3> L3; vector<T4> L4; vector<T5> L5; vector<T6> L6;
        while (true) {
            size_t tid = nt.fetch_add(1); if (tid >= tasks.size()) break;
            const auto& tk = tasks[tid]; int v0 = tk.v0, v1 = tk.v1; const auto& cand2 = tk.cand2;
            L2.clear(); int p01 = pair_id[v0][v1];
            for (size_t t0 = 0; t0 < masks[v0].size(); ++t0)
                for (int w = 0; w < 8; ++w) { uint64_t x = ok_bits[p01][t0].w[w]; while (x) { int t1 = (w << 6) + __builtin_ctzll(x); x &= x - 1; L2.push_back({(uint16_t)t0, (uint16_t)t1}); } }
            for (size_t i2 = 0; i2 + 5 <= cand2.size(); ++i2) {
                int v2 = cand2[i2]; vector<int> cand3;
                for (size_t j = i2 + 1; j < cand2.size(); ++j) if (adj[v2].test(cand2[j])) cand3.push_back(cand2[j]);
                if ((int)cand3.size() < 4 || color_bound(cand3) < 4) continue;
                L3.clear(); int p02 = pair_id[v0][v2], p12 = pair_id[v1][v2];
                for (const auto& u : L2) for (int w = 0; w < 8; ++w) { uint64_t x = ok_bits[p02][u.t0].w[w] & ok_bits[p12][u.t1].w[w]; while (x) { int t2 = (w << 6) + __builtin_ctzll(x); x &= x - 1; L3.push_back({u.t0, u.t1, (uint16_t)t2}); } }
                for (size_t i3 = 0; i3 + 4 <= cand3.size(); ++i3) {
                    int v3 = cand3[i3]; vector<int> cand4;
                    for (size_t j = i3 + 1; j < cand3.size(); ++j) if (adj[v3].test(cand3[j])) cand4.push_back(cand3[j]);
                    if ((int)cand4.size() < 3 || color_bound(cand4) < 3) continue;
                    L4.clear(); int p03 = pair_id[v0][v3], p13 = pair_id[v1][v3], p23 = pair_id[v2][v3];
                    for (const auto& u : L3) for (int w = 0; w < 8; ++w) { uint64_t x = ok_bits[p03][u.t0].w[w] & ok_bits[p13][u.t1].w[w] & ok_bits[p23][u.t2].w[w]; while (x) { int t3 = (w << 6) + __builtin_ctzll(x); x &= x - 1; L4.push_back({u.t0, u.t1, u.t2, (uint16_t)t3}); } }
                    for (size_t i4 = 0; i4 + 3 <= cand4.size(); ++i4) {
                        int v4 = cand4[i4]; vector<int> cand5;
                        for (size_t j = i4 + 1; j < cand4.size(); ++j) if (adj[v4].test(cand4[j])) cand5.push_back(cand4[j]);
                        if ((int)cand5.size() < 2 || color_bound(cand5) < 2) continue;
                        L5.clear(); int p04 = pair_id[v0][v4], p14 = pair_id[v1][v4], p24 = pair_id[v2][v4], p34 = pair_id[v3][v4];
                        for (const auto& u : L4) for (int w = 0; w < 8; ++w) { uint64_t x = ok_bits[p04][u.t0].w[w] & ok_bits[p14][u.t1].w[w] & ok_bits[p24][u.t2].w[w] & ok_bits[p34][u.t3].w[w]; while (x) { int t4 = (w << 6) + __builtin_ctzll(x); x &= x - 1; L5.push_back({u.t0, u.t1, u.t2, u.t3, (uint16_t)t4}); } }
                        if (L5.empty()) {
                            d5_empty.fetch_add(1, memory_order_relaxed);
                            for (size_t i5 = 0; i5 + 2 <= cand5.size(); ++i5) {
                                int v5 = cand5[i5];
                                bool has6 = false;
                                for (size_t j = i5 + 1; j < cand5.size(); ++j) if (adj[v5].test(cand5[j])) { has6 = true; break; }
                                if (has6) d6_skipped.fetch_add(1, memory_order_relaxed);
                            }
                            continue;
                        }
                        for (size_t i5 = 0; i5 + 2 <= cand5.size(); ++i5) {
                            int v5 = cand5[i5]; vector<int> cand6;
                            for (size_t j = i5 + 1; j < cand5.size(); ++j) if (adj[v5].test(cand5[j])) cand6.push_back(cand5[j]);
                            if (cand6.empty()) continue;
                            d6_tested.fetch_add(1, memory_order_relaxed);
                            L6.clear(); int p05 = pair_id[v0][v5], p15 = pair_id[v1][v5], p25 = pair_id[v2][v5], p35 = pair_id[v3][v5], p45 = pair_id[v4][v5];
                            for (const auto& u : L5) for (int w = 0; w < 8; ++w) { uint64_t x = ok_bits[p05][u.t0].w[w] & ok_bits[p15][u.t1].w[w] & ok_bits[p25][u.t2].w[w] & ok_bits[p35][u.t3].w[w] & ok_bits[p45][u.t4].w[w]; while (x) { int t5 = (w << 6) + __builtin_ctzll(x); x &= x - 1; L6.push_back({u.t0, u.t1, u.t2, u.t3, u.t4, (uint16_t)t5}); } }
                            if (L6.empty()) continue;
                            d6_sat.fetch_add(1, memory_order_relaxed);
                            // Directly re-verify EVERY ONE of L6 on raw triple sets (size 240 distinct triples!)
                            int vs[6] = {v0, v1, v2, v3, v4, v5};
                            for (const auto& u : L6) {
                                int ts[6] = {u.t0, u.t1, u.t2, u.t3, u.t4, u.t5};
                                bool used_t[680] = {};
                                for (int k = 0; k < 6; ++k)
                                    for (int tr : raw_tables[vs[k]][ts[k]]) {
                                        if (used_t[tr]) { cerr << "RAW DISJOINTNESS FAIL!\n"; exit(1); }
                                        used_t[tr] = true;
                                    }
                                d6_sols_verified.fetch_add(1, memory_order_relaxed);
                            }
                            if (L6.size() >= 2) {
                                lock_guard<mutex> lk(mtx);
                                cout << "FOUND >=2-SOLUTIONS 6-CLIQUE! count=" << L6.size() << " sids:";
                                for (int k = 0; k < 6; ++k) cout << " " << strong_ids[vs[k]];
                                cout << "\n";
                                ostringstream js;
                                js << "{\"sids\":[";
                                for (int k = 0; k < 6; ++k) js << (k ? "," : "") << strong_ids[vs[k]];
                                js << "],\"starters\":[";
                                for (int k = 0; k < 6; ++k) {
                                    js << (k ? "," : "") << "[";
                                    for (int e = 0; e < 8; ++e) {
                                        auto [a, b] = id_edge[all_starters[strong_ids[vs[k]]].e[e]];
                                        js << (e ? "," : "") << "[" << a << "," << b << "]";
                                    }
                                    js << "]";
                                }
                                js << "],\"solutions\":[";
                                for (size_t si = 0; si < L6.size(); ++si) {
                                    int ts[6] = {L6[si].t0, L6[si].t1, L6[si].t2, L6[si].t3, L6[si].t4, L6[si].t5};
                                    js << (si ? "," : "") << "[";
                                    for (int k = 0; k < 6; ++k) {
                                        js << (k ? "," : "") << "[";
                                        for (int r = 0; r < 40; ++r) {
                                            auto [a, b, c] = all_triples[raw_tables[vs[k]][ts[k]][r]];
                                            js << (r ? "," : "") << "[" << a << "," << b << "," << c << "]";
                                        }
                                        js << "]";
                                    }
                                    js << "]";
                                }
                                js << "]}";
                                witness2_json = js.str();
                            }
                            for (int v6 : cand6) {
                                d7_tested.fetch_add(1, memory_order_relaxed);
                                int p06 = pair_id[v0][v6], p16 = pair_id[v1][v6], p26 = pair_id[v2][v6], p36 = pair_id[v3][v6], p46 = pair_id[v4][v6], p56 = pair_id[v5][v6];
                                for (const auto& u : L6)
                                    for (int w = 0; w < 8; ++w)
                                        if (ok_bits[p06][u.t0].w[w] & ok_bits[p16][u.t1].w[w] & ok_bits[p26][u.t2].w[w] & ok_bits[p36][u.t3].w[w] & ok_bits[p46][u.t4].w[w] & ok_bits[p56][u.t5].w[w])
                                            d7_sat.fetch_add(1, memory_order_relaxed);
                            }
                        }
                    }
                }
            }
        }
    };
    thread w0(worker), w1(worker); w0.join(); w1.join();
    cout << "AUDIT: d5_empty=" << d5_empty.load()
         << " d6_skipped=" << d6_skipped.load()
         << " d6_tested=" << d6_tested.load()
         << " sum(skipped+tested)=" << (d6_skipped.load() + d6_tested.load())
         << " d6_sat=" << d6_sat.load()
         << " d6_sols_raw_verified=" << d6_sols_verified.load()
         << " d7_tested=" << d7_tested.load()
         << " d7_sat=" << d7_sat.load() << "\n";
    if (!witness2_json.empty()) {
        ofstream wf("double_sol_6clique.json");
        wf << witness2_json << "\n";
    }
    return d7_sat.load() != 0;
}
