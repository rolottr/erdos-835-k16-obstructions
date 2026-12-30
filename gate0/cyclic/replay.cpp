#include <immintrin.h>
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <vector>

// The labels of this search are 17-bit subsets. Each constraint gets
// a sentinel bit with value 1 when no row has yet met that constraint.
using namespace std;
struct alignas(64) Mask {uint16_t cell[160];};
Mask lit[680], clear_on[680], start;
int which[160][15], degree[160], answer[40], code[680];
unsigned long long iterations, solutions;
int total;
void run(const Mask& m, int left) {
    ++iterations;
    if(!left) {
        ++solutions;
        for(int i=0;i<total;i++) printf("%d%c",answer[i],i+1==total?'\n':' ');
        return;
    }
    __m512i counts[5], low=_mm512_set1_epi16(16);
    for(int k=0;k<5;k++) {
        auto x=_mm512_load_si512(m.cell+32*k);
        // Covered columns are entirely zero. Give them weight 16.
        counts[k]=_mm512_mask_popcnt_epi16(_mm512_set1_epi16(16),
            _mm512_test_epi16_mask(x,x), x);
        low=_mm512_min_epu16(low,counts[k]);
    }
    auto v=_mm256_min_epu16(_mm512_castsi512_si256(low),_mm512_extracti64x4_epi64(low,1));
    auto w=_mm_min_epu16(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));
    int value=_mm_extract_epi16(_mm_minpos_epu16(w),0);
    if(value==1) return;
    if(value==16) exit(3);
    int c=0;
    for(int k=0;k<5;k++) {
        auto matches=_mm512_cmpeq_epi16_mask(counts[k],_mm512_set1_epi16(value));
        if(matches) { c=32*k+countr_zero(matches); break; }
    }
    unsigned choices=m.cell[c]&32767;
    while(choices) {
        int row=which[c][countr_zero(choices)];
        choices&=choices-1;
        answer[total-left]=code[row];
        Mask out;
        for(int k=0;k<160;k+=32)
            _mm512_store_si512(out.cell+k,_mm512_andnot_si512(
                    _mm512_load_si512(clear_on[row].cell+k),
                    _mm512_load_si512(m.cell+k)));
        run(out,left-1);
    }
}
int main(int argc,char**argv) {
    if(argc>1) {
        bool mutation=strcmp(argv[1],"--self-test")==0;
        if(!mutation && strcmp(argv[1],"--control")!=0) return 2;
        total=1;
        for(int c=0;c<4;c++) {
            start.cell[c]=mutation?32768:32769;
            clear_on[0].cell[c]=65535;
        }
        run(start,1);
        if(solutions!=1) {puts("VIOLATION: uncovered column");return 10;}
        puts("CONTROL_OK");
        return 0;
    }
    map<int,int> columns;
    for(int a=0,b=0,i=0;i<16;i++){
        if(scanf("%d%d",&a,&b)!=2 || a<=0 || a>=b || b>16) return 2;
        columns[(1<<a)|(1<<b)]=-1;
    }
    for(int m=0;m<131072;m++) if(popcount(unsigned(m))==3) {
        int v=m;
        for(int i=0;i<16;i++) {
            v=(v>>1)|((v&1)<<16);
            if(v<m) break;
        }
        if(v>=m) columns[m]=0;
    }
    int num=0;
    for(auto& [key,v]:columns) if(v==0) v=num++;
    if(num!=40) return 2;
    for(int m=0;m<131072;m++) if(popcount(unsigned(m))==2 && !columns.count(m)) columns[m]=num++;
    if(num!=160) return 2;
    int rows=0;
    for(int m=0;m<131072;m++) if(popcount(unsigned(m))==3) {
        int v=m;
        while(!columns.count(v)) v=(v>>1)|((v&1)<<16);
        vector<int> idx{columns[v]};
        for(int b=m;b;b&=b-1) idx.push_back(columns.at(m^(b&-b)));
        if(*min_element(idx.begin(),idx.end())<0) continue;
        code[rows]=m;
        for(int c:idx) {
            if(degree[c]>=14) return 2;
            which[c][degree[c]]=rows;
            lit[rows].cell[c]=1u<<degree[c]++;
            start.cell[c]|=32768|lit[rows].cell[c];
        }
        rows++;
    }
    if(rows!=456) return 2;
    for(int c=0;c<160;c++) for(int a=0;a<degree[c];a++) {
        int r=which[c][a];
        clear_on[r].cell[c]=65535;
        for(int j=0;j<degree[c];j++) for(int b=0;b<160;b++)
            clear_on[r].cell[b]|=lit[which[c][j]].cell[b];
    }
    total=40;
    run(start,total);
    fprintf(stderr,"%llu nodes %llu tables\n",iterations,solutions);
}
