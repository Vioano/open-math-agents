// Independent exhaustive verifier. All seven divisor counts are obtained by
// pairing divisors up to the square root, with no exponent-pattern search.
// A block stores exact divisor counts for EVERY odd integer in it.
// Usage: ./verify-range FIRST_START LAST_START
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
constexpr U limit = 213536830501ULL;
constexpr U block_odd_count = 1 << 17;

unsigned divisor_count(U n) {
    unsigned count=0;
    for (U d=1;d*d<=n;++d) {
        if (n%d==0) count+= d*d==n ? 1 : 2;
    }
    return count;
}

// For odd numbers x in [lo,hi] count each small odd divisor d with d*d<=x.
// Each (d, x/d) contributes twice except when they coincide.
void odd_tau_block(U lo,U hi,std::vector<std::uint32_t>& counts) {
    counts.assign((hi-lo)/2+1,0);
    for (U d=1;d*d<=hi;d+=2) {
        U quotient=std::max(d,(lo+d-1)/d);
        if (!(quotient&1)) ++quotient;
        U first=d*quotient;
        if (first>hi) continue;
        U i=(first-lo)/2;
        if (first==d*d) {
            ++counts[i];
            i+=d;
        }
        for (;i<counts.size();i+=d) counts[i]+=2;
    }
}

int main(int argc,char** argv) {
    if (argc!=3) {std::cerr<<"usage: verify-range FIRST_START LAST_START\n";return 1;}
    U first=std::stoull(argv[1]),last=std::stoull(argv[2]);
    if (!first || first>last || last>limit) return 1;
    // tau(n) <= 2*floor(sqrt(n)) < 1,000,000 over this range.
    std::vector<std::uint32_t> counts;
    std::array<U,3> passed{};
    U hits=0,blocks=0;
    auto start=std::chrono::steady_clock::now();
    // Retain the previous three odd numbers across the block edge.
    U begin=first|1;
    // For a start m, its largest odd member q is m+5 (even) or m+6 (odd).
    for (U lo=begin;lo<=last+6;lo+=2*block_odd_count) {
        U hi=std::min(lo+2*(block_odd_count-1),(last+6)-((last+6)%2==0));
        U base=lo>=7?lo-6:1;
        odd_tau_block(base,hi,counts);
        auto tau=[&](U v) -> unsigned {return counts[(v-base)/2];};
        for (U q=lo;q<=hi;q+=2) {
            if (q<7 || tau(q)%32) continue;
            if (tau(q)!=4*tau(q-2) || tau(q)!=16*tau(q-4)) continue;
            ++passed[0];
            for (unsigned j:{5u,6u}) {
                U m=q-j;
                if (m<first || m>last) continue;
                if (j==6 && tau(q)!=64*tau(q-6)) continue;
                ++passed[1];
                unsigned base_tau=tau(q)>>j;
                bool ok=true;
                // For even start, the previous three odd checks fix tau(q)/32
                // even when it is odd. For odd start, the fourth odd check
                // also pins down tau(m) exactly.
                for (int i=6;i>=0;--i) if (((m+i)&1)==0) {
                    if (divisor_count(m+i)!=(base_tau<<i)){ok=false;break;}
                }
                if (ok) {++hits;std::cout<<"hit "<<m<<" tau0 "<<base_tau<<"\n"<<std::flush;}
            }
        }
        if (++blocks%4096==0) {
            double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::cout<<"through_odd "<<hi<<" seconds "<<sec<<"\n"<<std::flush;
        }
    }
    std::cout<<"range "<<first<<" "<<last<<" matched_three_odd "<<passed[0]
             <<" checked_even_terms "<<passed[1]<<" hits "<<hits<<"\n";
}
