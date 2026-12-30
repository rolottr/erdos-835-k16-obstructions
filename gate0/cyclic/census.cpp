#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>

using Mask = unsigned __int128;
using Set = std::array<uint64_t,4>;
using Family = std::array<Mask,15>;
constexpr Mask full = (Mask(1)<<120)-1;
int index_of[17][17], left_end[120], right_end[120];
std::vector<Mask> starters, strong, through[120];
Set later[256];
using Choices = std::array<uint64_t,8>;
Choices allowed[224];
Family family;
unsigned long long leaves;

int first(Mask bits) {
    auto lo=uint64_t(bits);
    return lo ? std::countr_zero(lo) : 64+std::countr_zero(uint64_t(bits>>64));
}
Mask edge(int x,int y) { return Mask(1)<<index_of[x][y]; }

void match(unsigned vertices, unsigned distances, unsigned sums, Mask s) {
    if(!vertices) {
        starters.push_back(s);
        if(std::popcount(sums)==9) strong.push_back(s);
        for(Mask t=s;t;t&=t-1) through[first(t)].push_back(s);
        return;
    }
    int x=std::countr_zero(vertices);
    vertices^=1u<<x;
    for(unsigned q=vertices;q;q&=q-1) {
        int y=std::countr_zero(q);
        unsigned d=1u<<std::min(y-x,17+x-y);
        if(!(d&distances)) match(vertices^(1u<<y),distances|d,
                                  sums|(1u<<((x+y)%17)),s|edge(x,y));
    }
}

Mask scale(Mask s,int u) {
    Mask t=0;
    for(;s;s&=s-1) {
        int i=first(s);
        t|=edge(u*left_end[i]%17,u*right_end[i]%17);
    }
    return t;
}

void complete(Mask free,int depth) {
    if(!free) {
        for(auto s:family) std::printf("%014llx%016llx ",(unsigned long long)(s>>64),
                                       (unsigned long long)s);
        std::puts("");
        return;
    }
    int pivot=first(free);
    for(Mask s:through[pivot]) if((s&free)==s) {
        family[depth]=s;
        complete(free^s,depth+1);
    }
}

void clique(int depth,Set choices,Mask free,const Choices& options) {
    if(depth==8) {
        ++leaves;
        auto& candidates=through[index_of[1][16]];
        for(int k=0;k<8;k++) for(auto q=options[k];q;q&=q-1) {
            Mask s=candidates[k*64+std::countr_zero(q)];
            family[depth]=s;
            complete(free^s,depth+1);
        }
        return;
    }
    int available=0;
    for(auto q:choices) available+=std::popcount(q);
    for(int k=0;k<4;k++) for(auto q=choices[k];q;q&=q-1) {
        if(available--<8-depth) return;
        int i=64*k+std::countr_zero(q);
        Set next;
        for(int j=0;j<4;j++) next[j]=choices[j]&later[i][j];
        family[depth]=strong[i];
        Choices new_options;
        for(int j=0;j<8;j++) new_options[j]=options[j]&allowed[i][j];
        clique(depth+1,next,free^strong[i],new_options);
    }
}

int main() {
    int index=0;
    for(int x=1;x<17;x++) for(int y=x+1;y<17;y++) {
        left_end[index]=x;
        right_end[index]=y;
        index_of[x][y]=index_of[y][x]=index++;
    }
    match(131070,0,1,0);
    if(strong.size()!=224 || starters.size()!=3857) return 2;
    std::sort(strong.begin(),strong.end());
    auto& candidates=through[index_of[1][16]];
    if(candidates.size()>512) return 2;
    for(unsigned i=0;i<strong.size();i++) for(unsigned j=0;j<candidates.size();j++)
        if(!(strong[i]&candidates[j])) allowed[i][j/64]|=uint64_t(1)<<(j%64);
    for(unsigned i=0;i<strong.size();i++) for(unsigned j=i+1;j<strong.size();j++)
        if(!(strong[i]&strong[j])) later[i][j/64]|=uint64_t(1)<<(j%64);
    for(unsigned i=0;i<strong.size();i++) {
        bool least=true;
        for(int u=2;u<17;u++) if(scale(strong[i],u)<strong[i]) least=false;
        if(!least) continue;
        family[0]=strong[i];
        clique(1,later[i],full^strong[i],allowed[i]);
    }
    std::fprintf(stderr,"%llu anchored 8-cliques\n",leaves);
}
