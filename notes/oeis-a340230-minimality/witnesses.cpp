// Second full-domain certificate: enumerate divisibility witnesses, NOT the
// complete limiting prime-exponent pattern of a number. Only the final odd
// anchor values are checked here. The separate range checker checks all terms.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
constexpr U last = 213536830501ULL;
constexpr U bound = last+6;
constexpr std::array<unsigned,12> small{3,5,7,11,13,17,19,23,29,31,37,41};

U capped(U p,unsigned e,U max) {
    U v=1;
    for (unsigned i=0;i<e;++i) {
        if (v>max/p) return max+1;
        v*=p;
    }
    return v;
}
U root(U n,unsigned e) {
    if (e==1 || n<2) return n;
    U t=static_cast<U>(std::pow(double(n),1.0/e));
    while(capped(t,e,n)>n) --t;
    while(capped(t+1,e,n)<=n) ++t;
    return t;
}
U least_product(const std::vector<unsigned>& exps,size_t begin=0,size_t end=~size_t(0)) {
    U z=1;
    for(size_t j=begin;j<std::min(end,exps.size());++j) {
        U p=capped(small.at(j-begin),exps[j],bound/z);
        if(p>bound/z) return bound+1;
        z*=p;
    }
    return z;
}
void partitions(unsigned s,unsigned max,std::vector<unsigned>& parts,std::set<std::vector<unsigned>>& out,bool ternary) {
    if(!s) {
        std::vector<unsigned> es;
        for(auto b:parts) es.push_back((1u<<b)-1);
        if(!ternary) {out.insert(es);return;}
        for(size_t j=0;j<=es.size();++j) {
            auto t=es;
            if(j==es.size()) t.push_back(2); else t[j]=3*(t[j]+1)-1;
            std::sort(t.rbegin(),t.rend());out.insert(t);
        }
        return;
    }
    for(unsigned i=1;i<=std::min(max,s);++i) {
        parts.push_back(i);partitions(s-i,i,parts,out,ternary);parts.pop_back();
    }
}
struct Spectrum {
    std::array<U,32> bins{};
    U count=0,sum_mod_2_64=0,xor_all=0;
    void include(U q,unsigned tau,int offset) {
        unsigned k=tau/(1u<<offset);
        if(k/2>=bins.size() || k%2) throw std::runtime_error("unexpected starting factor");
        ++bins[k/2];++count;sum_mod_2_64+=q;xor_all^=q;
    }
    void report() const {
        std::cout<<"anchor_count "<<count<<" sum_mod_2_64 "<<sum_mod_2_64<<" xor "<<xor_all<<"\n";
        for(size_t i=0;i<bins.size();++i) if(bins[i]) std::cout<<"tau0 "<<2*i<<" count "<<bins[i]<<"\n";
    }
};
struct Factor {unsigned prime,exp,template_exp;};
struct WitnessSearch {
    unsigned bits;bool ternary;
    std::set<std::vector<unsigned>> templates;
    std::vector<unsigned> primes,spf;
    std::array<Factor,16> chosen{};
    Spectrum totals;
    U visited=0;
    WitnessSearch(unsigned bits,bool ternary):bits(bits),ternary(ternary) {
        std::vector<unsigned> part;
        partitions(bits,bits,part,templates,ternary);
        U prime_bound=root(bound,2)+1, max_cofactor=1;
        for(auto it=templates.begin();it!=templates.end();) {
            U d=least_product(*it);
            if(d>bound) {it=templates.erase(it);continue;}
            max_cofactor=std::max(max_cofactor,bound/d);
            if(it->back()==1) prime_bound=std::max(prime_bound,bound/least_product(*it,0,it->size()-1));
            ++it;
        }
        // Eratosthenes also gives a smallest prime factor for every cofactor.
        spf.assign(prime_bound+1,0);
        for(U p=2;p<=prime_bound;++p) if(!spf[p]){
            if(p!=2) primes.push_back(p);
            for(U m=p;m<=prime_bound;m+=p) if(!spf[m])spf[m]=p;
        }
        if(max_cofactor>=spf.size()) throw std::runtime_error("cofactor sieve too short");
        std::cout<<"bits "<<bits<<" ternary "<<ternary<<" templates "<<templates.size()
                 <<" max_cofactor "<<max_cofactor<<" prime_sieve_limit "<<prime_bound<<"\n";
    }
    void examine(U q,unsigned h,size_t len,unsigned template_tau) {
        ++visited;
        unsigned tau=template_tau;
        if(h!=1) {
            auto factors=chosen;
            size_t count=len;
            while(h>1) {
                unsigned p=spf[h],e=0;
                do{h/=p;++e;}while(h%p==0);
                size_t i=0;while(i<count && factors[i].prime!=p)++i;
                if(i==count) {if(count==factors.size())throw std::runtime_error("too many factors");
                    factors[count++]={p,0,0};}
                factors[i].exp+=e;
            }
            std::sort(factors.begin(),factors.begin()+count,[](const auto& a,const auto& b){return a.prime<b.prime;});
            unsigned need=bits;bool need3=ternary;tau=1;
            for(size_t i=0;i<count;++i) {
                const auto& f=factors[i];unsigned v=f.exp+1;tau*=v;
                unsigned b=0;while(b<need && !(v&1u)){v/=2;++b;}
                need-=b;
                bool take3=need3 && (f.exp+1)%3==0;
                if(take3) need3=false;
                unsigned forced=(1u<<b)*(take3?3:1)-1;
                if(forced!=f.template_exp)return;
            }
            if(need || need3)return;
        }
        unsigned offset=ternary?5u:6u;
        if(q>=7 && q-offset<=last) totals.include(q,tau,offset);
    }
    // Unlike the main program, fill slots in DECREASING EXPONENT order;
    // order the primes within each run of equal exponents only.
    void assign(const std::vector<unsigned>& es,size_t j,U d,size_t previous,unsigned tau) {
        if(j==es.size()) {
            for(unsigned h=1;h<=bound/d;h+=2) examine(d*h,h,j,tau);
            return;
        }
        size_t run=j+1;while(run<es.size() && es[run]==es[j])++run;
        size_t start=j && es[j-1]==es[j] ? previous+1 : 0;
        U room=(bound/d)/least_product(es,run);
        U max_prime=root(room,es[j]*(run-j));
        auto stop=std::upper_bound(primes.begin(),primes.end(),max_prime);
        for(size_t i=start;i<size_t(stop-primes.begin());++i) {
            unsigned p=primes[i];
            bool used=false;
            for(size_t k=0;k<j;++k) if(chosen[k].prime==p){used=true;break;}
            if(used)continue;
            chosen[j]={p,es[j],es[j]};
            assign(es,j+1,d*capped(p,es[j],bound/d),i,tau*(es[j]+1));
        }
    }
    void run() {
        for(const auto& es:templates) assign(es,0,1,0,1);
        std::cout<<"witness_multiples "<<visited<<"\n";totals.report();
    }
};
int main(){
    WitnessSearch(7,false).run();
    WitnessSearch(6,true).run();
}
