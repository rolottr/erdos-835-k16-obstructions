#include <bits/stdc++.h>
using namespace std;

int edge_id[17][17];
pair<int,int> id_edge[120];
int edge_diff[120], edge_sum[120];

struct Mask120 {
    uint64_t lo = 0, hi = 0;
    void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    bool disjoint(const Mask120& o) const { return ((lo & o.lo) | (hi & o.hi)) == 0; }
    Mask120 operator|(const Mask120& o) const { return {lo | o.lo, hi | o.hi}; }
    bool operator<(const Mask120& o) const { return lo != o.lo ? lo < o.lo : hi < o.hi; }
};

struct Starter {
    array<int, 8> e;
    Mask120 m;
    bool strong;
    bool sym;
};

vector<Starter> all_starters;
vector<int> strong_ids;
int mult_edge[17][120];
vector<array<int, 17>> mult_starter;
map<Mask120, int> mask_to_id;
vector<int> starters_by_edge[120];

int circ_diff(int a, int b) {
    int d = (a - b + 17) % 17;
    return d <= 8 ? d : 17 - d;
}

void init() {
    int idx = 0;
    for (int u = 1; u <= 16; ++u)
        for (int v = u + 1; v <= 16; ++v) {
            edge_id[u][v] = edge_id[v][u] = idx;
            id_edge[idx] = {u, v};
            edge_diff[idx] = circ_diff(u, v);
            edge_sum[idx] = (u + v) % 17;
            idx++;
        }
    for (int a = 1; a <= 16; ++a)
        for (int i = 0; i < 120; ++i) {
            int u = (id_edge[i].first * a) % 17;
            int v = (id_edge[i].second * a) % 17;
            if (u > v) swap(u, v);
            mult_edge[a][i] = edge_id[u][v];
        }
    bool used[17] = {};
    array<int, 8> cur;
    function<void(int)> bt = [&](int d) {
        if (d == 9) {
            Starter s;
            s.e = cur;
            sort(s.e.begin(), s.e.end());
            int smask = 0;
            bool ok = true, is_sym = true;
            for (int eid : s.e) {
                s.m.set(eid);
                int sm = edge_sum[eid];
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
                    used[u] = used[v] = true;
                    cur[d - 1] = edge_id[u][v];
                    bt(d + 1);
                    used[u] = used[v] = false;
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
        for (int eid : all_starters[i].e) starters_by_edge[eid].push_back((int)i);
    }
}

// Complete a partial set of starters to 15 starters, restricting remaining starters to non-strong if `only_nonstrong`
void find_completions(Mask120 used, vector<int>& cur, bool only_nonstrong, vector<vector<int>>& out) {
    if ((int)cur.size() == 15) {
        out.push_back(cur);
        return;
    }
    int best_e = -1, best_cnt = 1e9;
    for (int e = 0; e < 120; ++e) {
        if (used.test(e)) continue;
        int cnt = 0;
        for (int sid : starters_by_edge[e]) {
            if (only_nonstrong && all_starters[sid].strong) continue;
            if (used.disjoint(all_starters[sid].m)) cnt++;
        }
        if (cnt == 0) return;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_e = e;
            if (cnt == 1) break;
        }
    }
    for (int sid : starters_by_edge[best_e]) {
        if (only_nonstrong && all_starters[sid].strong) continue;
        if (used.disjoint(all_starters[sid].m)) {
            cur.push_back(sid);
            find_completions(used | all_starters[sid].m, cur, only_nonstrong, out);
            cur.pop_back();
        }
    }
}

int main() {
    init();
    int sym_id = -1;
    for (size_t i = 0; i < all_starters.size(); ++i) if (all_starters[i].sym) sym_id = (int)i;
    int NS = (int)strong_ids.size();
    vector<bitset<256>> adj(NS);
    for (int i = 0; i < NS; ++i)
        for (int j = i + 1; j < NS; ++j)
            if (all_starters[strong_ids[i]].m.disjoint(all_starters[strong_ids[j]].m)) {
                adj[i].set(j); adj[j].set(i);
            }

    vector<int> s_to_local(all_starters.size(), -1);
    for (int i = 0; i < NS; ++i) s_to_local[strong_ids[i]] = i;
    vector<bool> seen(NS, false);
    vector<int> orb_reps;
    vector<int> orb_of(NS, -1);
    for (int i = 0; i < NS; ++i) {
        if (seen[i]) continue;
        int oid = (int)orb_reps.size();
        orb_reps.push_back(i);
        for (int a = 1; a <= 16; ++a) {
            int loc = s_to_local[mult_starter[strong_ids[i]][a]];
            seen[loc] = true;
            orb_of[loc] = oid;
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

    uint64_t anchored_sevens = 0;
    vector<vector<int>> cliques[16];
    vector<int> cur_c;
    function<void(const vector<int>&)> search_ge8 = [&](const vector<int>& cand) {
        int sz = (int)cur_c.size();
        if (sz == 7) ++anchored_sevens;
        if (sz >= 12) throw logic_error("unexpected 12-clique");
        if (sz >= 8) cliques[sz].push_back(cur_c);
        int need = max(0, 7 - sz);
        if ((int)cand.size() < need) return;
        if (need > 0 && color_bound(cand) < need) return;
        for (size_t i = 0; i < cand.size() && i + need <= cand.size(); ++i) {
            int v = cand[i];
            vector<int> nxt;
            nxt.reserve(cand.size() - i - 1);
            for (size_t j = i + 1; j < cand.size(); ++j)
                if (adj[v].test(cand[j])) nxt.push_back(cand[j]);
            cur_c.push_back(v);
            search_ge8(nxt);
            cur_c.pop_back();
        }
    };

    auto t0 = chrono::steady_clock::now();
    for (int oid = 0; oid < (int)orb_reps.size(); ++oid) {
        int r = orb_reps[oid];
        vector<int> cand;
        for (int j = 0; j < NS; ++j) {
            if (!adj[r].test(j)) continue;
            if (orb_of[j] > oid || (orb_of[j] == oid && j > r)) cand.push_back(j);
        }
        cur_c = {r};
        search_ge8(cand);
    }
    cout << "Anchored strong 7-cliques: " << anchored_sevens << "\n";
    double t1 = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "Clique enumeration done in " << fixed << setprecision(2) << t1 << "s:\n";
    for (int s = 8; s <= 11; ++s) cout << "  raw strong " << s << "-cliques: " << cliques[s].size() << "\n";
    cout << flush;

    for (int s = 11; s >= 8; --s) {
        set<vector<int>> uniq_cliques;
        for (auto& c : cliques[s]) {
            vector<int> best(s, 1e9);
            for (int a = 1; a <= 16; ++a) {
                vector<int> tmp(s);
                for (int k = 0; k < s; ++k) tmp[k] = mult_starter[strong_ids[c[k]]][a];
                sort(tmp.begin(), tmp.end());
                if (tmp < best) best = tmp;
            }
            uniq_cliques.insert(best);
        }
        set<array<int, 15>> uniq_parts;
        int with_sym = 0, without_sym = 0;
        for (auto& c : uniq_cliques) {
            Mask120 used;
            vector<int> cur(c.begin(), c.end());
            for (int sid : c) used = used | all_starters[sid].m;
            vector<vector<int>> comps;
            find_completions(used, cur, true, comps);
            for (auto& p : comps) {
                array<int, 15> best;
                best.fill(1e9);
                for (int a = 1; a <= 16; ++a) {
                    array<int, 15> tmp;
                    for (int k = 0; k < 15; ++k) tmp[k] = mult_starter[p[k]][a];
                    sort(tmp.begin(), tmp.end());
                    if (tmp < best) best = tmp;
                }
                uniq_parts.insert(best);
            }
        }
        for (auto& p : uniq_parts) {
            bool hs = false;
            for (int sid : p) if (sid == sym_id) hs = true;
            if (hs) with_sym++; else without_sym++;
        }
        cout << "strong=" << s << ": uniq_cliques=" << uniq_cliques.size()
             << " -> uniq_15parts=" << uniq_parts.size()
             << " (with_sym=" << with_sym << ", without_sym=" << without_sym << ")\n" << flush;
    }
    return 0;
}
