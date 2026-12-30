#include <immintrin.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Row = std::array<int,4>;
struct alignas(64) State { uint16_t bits[160]; };
struct Solver {
    State active{}, keep[456]{}, mark[456]{}, index{};
    int id[160][15]{}, count[160]{}, path[40]{}, labels[456]{};
    unsigned long long nodes = 0, solutions = 0;
    int target;
    bool output;
    void prepare(int columns, const std::vector<Row>& rows) {
        if (columns > 160 || columns%4 || rows.size()>456) std::exit(2);
        target=columns/4;
        for(int i=0;i<160;i++) {
            index.bits[i]=i;
            if (i>=columns) active.bits[i]=0x8000;
        }
        for(int r=0;r<int(rows.size());r++) {
            for(int c:rows[r]) {
                if(c<0 || c>=columns || count[c]>=15) std::exit(2);
                id[c][count[c]]=r;
                active.bits[c]|=1u<<count[c]++;
                mark[r].bits[c]=0x8000;
            }
        }
        for(int r=0;r<int(rows.size());r++) for(int c=0;c<160;c++) {
            uint16_t bits=0x8000;
            for(int j=0;j<count[c];j++) {
                bool conflict=false;
                for(int d:rows[id[c][j]]) conflict|=mark[r].bits[d]!=0;
                if(!conflict) bits|=1u<<j;
            }
            keep[r].bits[c]=bits;
        }
    }
    void visit(const State& s,int depth) {
        ++nodes;
        if(depth==target) {
            solutions++;
            if(output) for(int j=0;j<depth;j++)
                std::printf("%d%c",labels[path[j]],j+1==depth?'\n':' ');
            return;
        }
        __m512i best=_mm512_set1_epi16(-1);
        for(int j=0;j<160;j+=32) {
            auto a=_mm512_load_si512(s.bits+j);
            auto d=_mm512_slli_epi16(_mm512_popcnt_epi16(a),8);
            auto score=_mm512_or_si512(d,_mm512_load_si512(index.bits+j));
            best=_mm512_mask_min_epu16(best,~_mm512_movepi16_mask(a),best,score);
        }
        auto half=_mm256_min_epu16(_mm512_castsi512_si256(best),_mm512_extracti64x4_epi64(best,1));
        auto quarter=_mm_min_epu16(_mm256_castsi256_si128(half),_mm256_extracti128_si256(half,1));
        int c=_mm_extract_epi16(_mm_minpos_epu16(quarter),0)&255;
        if(c>=160) std::exit(2);
        for(unsigned bits=s.bits[c];bits;bits&=bits-1) {
            int r=id[c][std::countr_zero(bits)];
            path[depth]=r;
            State next;
            for(int j=0;j<160;j+=32)
                _mm512_store_si512(next.bits+j,_mm512_ternarylogic_epi32(
                    _mm512_load_si512(s.bits+j),_mm512_load_si512(keep[r].bits+j),
                    _mm512_load_si512(mark[r].bits+j),0xea));
            visit(next,depth+1);
        }
    }
};
int main(int argc,char **argv) {
    Solver s{};
    bool partial=argc==2 && std::string(argv[1])=="--partial";
    if(argc>1 && !partial) {
        std::vector<Row> test={{0,1,2,3},{4,5,6,7},{0,1,4,5},{2,3,6,7}};
        if(std::string(argv[1])=="--self-test") test.pop_back();
        else if(std::string(argv[1])!="--control") return 2;
        s.prepare(8,test);
        s.visit(s.active,0);
        if(s.solutions!=2) {std::puts("VIOLATION: missing exact cover"); return 10;}
        std::puts("CONTROL_OK");
        return 0;
    }
    std::vector<Row> rows(456);
    for(int i=0;i<456;i++) {
        if(!(std::cin>>s.labels[i])) {
            if(!partial || !std::cin.eof()) return 2;
            rows.resize(i);
            break;
        }
        for(int& c:rows[i]) if(!(std::cin>>c)) return 2;
    }
    s.output=true;
    s.prepare(160,rows);
    s.visit(s.active,0);
    std::fprintf(stderr,"%llu nodes %llu tables\n",s.nodes,s.solutions);
}
