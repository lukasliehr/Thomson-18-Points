// The N16 kernel zonal/minimum16.cpp, with 18 labels, six degrees and the
// Bernstein columns stored contiguously. See replay.py and zonal/table.py.
#include <cstdint>
#include <cstring>
#include <limits>
#include <algorithm>
using std::int64_t;
using wide = __int128;
constexpr int64_t scale = int64_t(1) << 30;
static constexpr int64_t bad = std::numeric_limits<int64_t>::min();

extern "C" int64_t check_bound(int d, int rows, int types,
    const int64_t* table, const unsigned char* slots,
    const unsigned char* ranks, const char* packed, const unsigned char* cuts) {
    if (d != 6 || rows != 448 || types <= 0) return bad;
    int64_t gram[6][18][18] = {};
    for (int l=0; l<d; ++l) {
        if (ranks[l]>18) return bad;
        for (int k=0; k<ranks[l]; ++k, packed+=36) {
            std::int16_t factors[18];
            std::memcpy(factors,packed,36);
            for (int i=0; i<18; ++i)
                for (int j=i; j<18; ++j)
                    gram[l][i][j] += int64_t(factors[i])*factors[j];
        }
    }
    wide sum=0;
    for (int i=0; i<18; ++i) {
        for (int l=0; l<d; ++l) sum-=wide(gram[l][i][i])*(1<<26);
        for (int j=i+1; j<18; ++j) {
            unsigned box=*slots++;
            if (box>=unsigned(types)) return bad;
            const int64_t* p=table + int64_t(box)*rows*(d+1);
            int first=0, stop=rows;
            if (cuts) {
                first=(*cuts++)*(2*d+2);
                stop=(*cuts++)*(2*d+2);
                if (first>=stop || stop>rows) return bad;
            }
            // The input table is bounded in absolute value by 2^28.
            // With the following test every sum in the loop fits int64.
            int64_t coeff[6], size=scale, loss=0;
            for (int l=0; l<d; ++l) {
                int64_t z=gram[l][i][j];
                coeff[l]=z;
                size+=z<0 ? -z:z;
                loss+=std::min(int64_t(0),z);
            }
            if (size>=(int64_t(1)<<34)) return bad;
            int64_t minimum=std::numeric_limits<int64_t>::max();
            for (int r=first; r<stop; ++r) {
                int64_t value=scale*p[r];
                for (int l=0; l<6; ++l) value+=coeff[l]*p[r+rows*(l+1)];
                minimum=std::min(minimum,value);
            }
            sum+=wide(minimum)+loss;
        }
    }
    // Return the lower bound rounded down, in units of 2^-42.
    if (sum<=0 || sum>=(wide(1)<<76)) return bad;
    return int64_t(sum/(1<<14));
}
