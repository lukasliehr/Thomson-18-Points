// Alternative to numerical reconstruction of one-box factors. Integer arithmetic only.
// Raw graph6 and degree-5/6 witnesses are paired by their positions in each block.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <limits>
using i64=std::int64_t;
using wide=__int128;
using byte=unsigned char;
constexpr int ranks[]={9,3,4,3,2,4};
constexpr i64 unit=i64(1)<<30;
constexpr i64 failure=-1;

template<int L>
i64 lower_bound(const i64 *table, const byte *f, const unsigned *a){
    // Coefficients already rounded down in units 2^-26, including the potential.
    constexpr int rows=16*(2*L+2);
    i64 gram[L][18][18]={};
    for(int k=0;k<L;k++) for(int r=0;r<ranks[k];r++){
        std::int16_t v[18]; std::memcpy(v,f,sizeof(v)); f+=sizeof(v);
        for(int i=0;i<18;i++)for(int j=i;j<18;j++)gram[k][i][j]+=i64(v[i])*v[j];
    }
    unsigned q[18]={};
    for(int i=0;i<18;i++) for(int j=0;j<18;j++)
        if(((a[i]>>j)&1) && std::popcount(a[i]&a[j])<=1)q[i]|=1u<<j;
    wide sum=0;
    for(int i=0;i<18;i++){
        for(int k=0;k<L;k++)sum-=wide(gram[k][i][i])*(1<<26);
        for(int j=i+1;j<18;j++){
            int c=std::popcount(a[i]&a[j]);
            bool contact=(a[i]>>j)&1;
            if(c>6 || (contact && c>2))return failure;
            int box=contact?c:(3+c+5*(std::popcount(q[i]&q[j])>=2));
            if(box<0||box>=15)return failure;
            auto p=table+box*(L+1)*rows;
            i64 z[L],norm=unit,loss=0;
            for(int k=0;k<L;k++){
                z[k]=gram[k][i][j];
                norm+=z[k]<0?-z[k]:z[k];
                if(z[k]<0)loss+=z[k];
            }
            if(norm>=(i64(1)<<34))return failure;
            i64 best=std::numeric_limits<i64>::max();
            for(int row=0;row<rows;row++){
                i64 value=unit*p[row];
                for(int k=0;k<L;k++)value+=z[k]*p[(k+1)*rows+row];
                best=std::min(best,value);
            }
            sum+=wide(best)+loss;
        }
    }
    if(sum<=0||sum>=(wide(1)<<76))return failure;
    return i64(sum/(1<<14));
}
extern "C" i64 verify_whole(int n, const byte *graphs, const byte *certs, int length,
                            const i64 *t5,const i64 *t6,byte *tags){
    if(n<=0||n>4096||length<n)return failure;
    i64 least=i64(1)<<62;
    for(int index=0;index<n;index++,graphs+=28){
        if(!length || graphs[0]!='Q'||graphs[27]!='\n'||((graphs[26]-63)&7))return failure;
        for(int i=1;i<=26;i++) if(graphs[i]<63||graphs[i]>126)return failure;
        unsigned edges[18]={};int pos=0;
        for(int j=1;j<18;j++)for(int i=0;i<j;i++,pos++)
            if(((graphs[1+pos/6]-63)>>(5-pos%6))&1){
                edges[i]|=1u<<j;edges[j]|=1u<<i;
            }
        for(unsigned v:edges) if(std::popcount(v)<4||std::popcount(v)>6)return failure;
        int L=tags[index]=*certs++;length--;
        if(L==0)continue;
        if(L!=5&&L!=6)return failure;
        int used=36*(L==5?21:25);
        if(length<used)return failure;
        i64 value=L==5?lower_bound<5>(t5,certs,edges):lower_bound<6>(t6,certs,edges);
        if(wide(value)*1000000000<=wide(120084467448LL)*(wide(1)<<42))return failure;
        least=std::min(least,value);certs+=used;length-=used;
    }
    return length?failure:least;
}
