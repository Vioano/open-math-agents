// Exhaustive search for A340230(7). Build with a C++17 compiler.
// Run: ./search [last_start]   (the last start is included).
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
using Time = std::chrono::steady_clock;
constexpr U candidate = 213536830501ULL;
constexpr std::array<unsigned,12> first_odd_primes{3,5,7,11,13,17,19,23,29,31,37,41};

struct Pattern {
    std::vector<unsigned> exponents;
    unsigned tau;
};

// Returns upper+1 on overflow past upper. All callers have upper < 2^63.
U capped_power(U base, unsigned exponent, U upper) {
    U value = 1;
    while (exponent--) {
        if (value > upper / base) return upper+1;
        value *= base;
    }
    return value;
}

U floor_root(U n, unsigned e) {
    if (e == 1 || n < 2) return n;
    // The floating estimate only initializes an integer-checked search.
    U r = std::max<U>(1, static_cast<U>(std::pow(static_cast<double>(n), 1.0/e)));
    while (capped_power(r,e,n) > n) --r;
    while (capped_power(r+1,e,n) <= n) ++r;
    return r;
}

struct AnchorSummary {
    U sum=0, xor_all=0;
    std::array<U,32> by_base{};
    void add(U anchor,unsigned tau0) {
        if (tau0%2 || tau0/2>=by_base.size()) throw std::runtime_error("unexpected starting tau");
        sum+=anchor;
        xor_all^=anchor;
        ++by_base[tau0/2];
    }
    void print() const {
        std::cout<<"sum_mod_2_64 "<<sum<<" xor "<<xor_all<<"\n";
        for(size_t j=0;j<by_base.size();++j) if(by_base[j])
            std::cout<<"tau0 "<<2*j<<" count "<<by_base[j]<<"\n";
    }
};

struct Search {
    const U last_start, limit;
    std::vector<Pattern> patterns;
    std::vector<unsigned> primes;
    std::vector<bool> isprime;
    // least_possible[h][i] = min(limit+1, primes[i]^h)
    std::array<std::vector<U>,20> least_possible;
    U odd_anchors=0, odd_candidates=0, even_candidates=0, square_candidates=0;
    AnchorSummary odd_summary,even_summary;
    std::array<U,8> passed{};
    std::vector<U> hits;

    explicit Search(U upper) : last_start(upper), limit(upper+6) {
        std::vector<unsigned> e;
        make_patterns(1,e,1,63);
        U bound = std::max<U>(100,floor_root(limit,2)+1);
        for (const Pattern& pt:patterns) if (pt.exponents.back() == 1) {
            U core=1;
            for (size_t i=0;i+1<pt.exponents.size();++i)
                core *= capped_power(first_odd_primes[i],pt.exponents[i],limit);
            bound=std::max(bound,limit/core);
        }
        isprime.assign(bound+1,true);
        isprime[0]=isprime[1]=false;
        for (U p=2;p*p<=bound;++p) if (isprime[p])
            for (U m=p*p;m<=bound;m+=p) isprime[m]=false;
        for (unsigned p=2;p<=bound;++p) if (isprime[p]) primes.push_back(p);
        auto cut=std::upper_bound(primes.begin(),primes.end(),floor_root(limit,2));
        for (unsigned h=2;h<least_possible.size();++h) {
            for (auto it=primes.begin();it!=cut;++it)
                least_possible[h].push_back(capped_power(*it,h,limit));
        }
        std::cout<<"limit "<<last_start<<" patterns "<<patterns.size()
                 <<" prime_sieve_limit "<<bound<<"\n"<<std::flush;
    }

    void make_patterns(U product,std::vector<unsigned>& e,unsigned tau,unsigned max_e) {
        if (tau%128==0 || tau%192==0) patterns.push_back({e,tau});
        if (e.size() >= first_odd_primes.size()) {
            throw std::runtime_error("expand the list of initial primes");
        }
        U p=first_odd_primes[e.size()];
        for (unsigned j=1;j<=max_e && product<=limit/p;++j) {
            product*=p;
            e.push_back(j);
            make_patterns(product,e,tau*(j+1),j);
            e.pop_back();
        }
    }

    bool prime_after(U n,size_t first) const {
        if (n < isprime.size()) return isprime[n];
        for (size_t i=first;i<primes.size();++i) {
            U p=primes[i];
            if (p*p>n) break;
            if (n%p==0) return false;
        }
        return true;
    }

    bool tau_equals(U n,unsigned wanted) const {
        size_t first=0;
        while (wanted>1 && n>1) {
            if (wanted==2) return prime_after(n,first);
            // With Ω prime factors counted with multiplicity, tau(n) <= 2^Ω.
            // So the least prime factor of n is <= n^(1/ceil(log2(wanted))).
            unsigned h=0;
            while ((1u<<h)<wanted) ++h;
            if (h>=least_possible.size()) throw std::runtime_error("unsupported target");
            const auto& minima=least_possible[h];
            bool found=false;
            for (size_t i=first;i<minima.size() && minima[i]<=n;++i) {
                unsigned p=primes[i];
                if (n%p) continue;
                unsigned multiplicity=0;
                do { n/=p; ++multiplicity; } while (n%p==0);
                if (wanted%(multiplicity+1)) return false;
                wanted/=multiplicity+1;
                first=i+1;
                found=true;
                break;
            }
            if (!found) return false;
        }
        return n==1 && wanted==1;
    }

    void check_run(U m,unsigned tau0,int known_offset) {
        if (m%8!=5 && tau0%3!=0) return;
        ++passed[0];
        unsigned completed=0;
        for (int i=6;i>=0;--i) {
            if (i==known_offset) continue;
            if (!tau_equals(m+i,tau0<<i)) return;
            ++passed[++completed];
        }
        hits.push_back(m);
        std::cout<<"hit "<<m<<" tau0 "<<tau0<<"\n"<<std::flush;
    }

    void odd_anchor(U q,unsigned tau) {
        ++odd_anchors;
        if (tau%128==0 && q>=7 && q-6<=last_start) {
            ++odd_candidates;
            odd_summary.add(q,tau/64);
            check_run(q-6,tau/64,6);
        }
        if (tau%192==0 && q>=7 && q-5<=last_start) {
            ++even_candidates;
            even_summary.add(q,tau/32);
            check_run(q-5,tau/32,5);
        }
    }

    // Assign increasing odd primes. Equal exponents at this depth give a single
    // choice. The remaining exponents are always in decreasing order.
    void assign(U product,size_t first,const std::vector<unsigned>& exps,unsigned tau) {
        if (exps.size()==1) {
            unsigned e=exps.front();
            U max_prime=floor_root(limit/product,e);
            auto stop=std::upper_bound(primes.begin(),primes.end(),max_prime);
            for (auto it=primes.begin()+first;it<stop;++it) {
                U p=*it;
                odd_anchor(product*(e==1?p:capped_power(p,e,limit/product)),tau);
            }
            return;
        }
        for (size_t j=0;j<exps.size();++j) {
            if (j && exps[j]==exps[j-1]) continue;
            unsigned e=exps[j];
            std::vector<unsigned> rest=exps;
            rest.erase(rest.begin()+j);
            for (size_t i=first;i+rest.size()<primes.size();++i) {
                U room=limit/product;
                U factor=capped_power(primes[i],e,room);
                if (factor>room) break;
                room/=factor;
                bool fits=true;
                for (size_t r=0;r<rest.size();++r) {
                    U min_factor=capped_power(primes[i+r+1],rest[r],room);
                    if (min_factor>room) { fits=false; break; }
                    room/=min_factor;
                }
                if (!fits) break;
                assign(product*factor,i+1,rest,tau);
            }
        }
    }

    unsigned square_tau(U root) const {
        unsigned count=1;
        for (U p:primes) {
            if (p*p>root) break;
            if (root%p) continue;
            unsigned e=0;
            do {root/=p; ++e;} while(root%p==0);
            count*=2*e+1;
        }
        if (root>1) count*=3;
        return count;
    }

    void run() {
        auto start=Time::now();
        for (U r=1;r*r<=last_start;++r) {
            ++square_candidates;
            check_run(r*r,square_tau(r),0);
        }
        for (size_t i=0;i<patterns.size();++i) {
            const Pattern& p=patterns[i];
            assign(1,1,p.exponents,p.tau); // skip prime 2
            if ((i+1)%16==0 || i+1==patterns.size()) {
                double elapsed=std::chrono::duration<double>(Time::now()-start).count();
                std::cout<<"patterns_done "<<(i+1)<<"/"<<patterns.size()<<" anchors "<<odd_anchors
                         <<" elapsed_seconds "<<elapsed<<"\n"<<std::flush;
            }
        }
        std::sort(hits.begin(),hits.end());
        std::cout<<"squares "<<square_candidates<<" odd_anchors "<<odd_anchors
                 <<" odd_starts "<<odd_candidates<<" even_starts "<<even_candidates<<"\n";
        std::cout<<"odd_anchor_summary "; odd_summary.print();
        std::cout<<"even_anchor_summary "; even_summary.print();
        std::cout<<"passed";
        for (size_t j=0;j<=6;++j) std::cout<<" "<<passed[j];
        std::cout<<"\nall_hits";
        for (U h:hits) std::cout<<" "<<h;
        std::cout<<"\n";
    }
};

int main(int argc,char** argv) {
    U upper=argc>1?std::stoull(argv[1]):candidate;
    if (!upper || upper>candidate || argc>2) {
        std::cerr<<"usage: search [upper in 1..213536830501]\n"; return 1;
    }
    Search(upper).run();
}
