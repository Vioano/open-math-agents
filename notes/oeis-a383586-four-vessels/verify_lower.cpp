// Verify individual lower-bound witnesses for the four-vessel pouring problem.
// The modular lookup only excludes impossible suffixes. Each surviving query
// is tested using the legal integer moves, including early termination at zero.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using State = std::array<int,4>;
constexpr int prime = 61;
constexpr int tailDepth = 5;

int residue(int value) {
    int r = value % prime;
    return r < 0 ? r + prime : r;
}

State primitiveNormal(State v) {
    int g = 0;
    for (int c : v) g = std::gcd(g,c);
    for (int &c : v) c /= g;
    if (*std::find_if(v.begin(),v.end(),[](int x){return x!=0;}) < 0)
        for (int &c : v) c = -c;
    return v;
}

std::vector<State> suffixNormals() {
    std::set<State> known;
    std::vector<State> front;
    for (int i=0;i<4;++i) {
        State v{}; v[i]=1; known.insert(v); front.push_back(v);
    }
    for (int k=0;k<tailDepth;++k) {
        std::vector<State> next;
        for (const auto& v : front) for (int i=0;i<4;++i) for (int j=0;j<4;++j) {
            if (i==j || v[i]==v[j]) continue;
            State w=v;
            w[i]=2*v[i]-v[j];
            w=primitiveNormal(w);
            if (known.insert(w).second) next.push_back(w);
        }
        front.swap(next);
    }
    std::vector<State> result;
    for (auto v:known) if (*std::min_element(v.begin(),v.end())<0)
        result.push_back(v); // v already has a positive coefficient.
    return result;
}

struct TailIndex {
    std::vector<State> normals=suffixNormals();
    std::array<int,prime> inverse{};
    std::vector<unsigned> offsets;
    std::vector<unsigned short> entries;

    template<class F> void buckets(const State& normal,F emit) const {
        int k=0;
        while(k<3 && !residue(normal[k])) ++k;
        if(k==3) return; // primitive normal implies the constant is nonzero mod prime
        int i=(k+1)%3, j=(k+2)%3;
        const int slope1=residue(-normal[i]*inverse[residue(normal[k])]);
        const int slope2=residue(-normal[j]*inverse[residue(normal[k])]);
        const int offset=residue(-normal[3]*inverse[residue(normal[k])]);
        for(int a=0;a<prime;++a) {
            int t=residue(offset+slope1*a);
            for(int b=0;b<prime;++b) {
                State q{}; q[k]=t; q[i]=a; q[j]=b;
                emit((q[0]*prime+q[1])*prime+q[2]);
                t+=slope2;
                if (t>=prime) t-=prime;
            }
        }
    }
    TailIndex() {
        if(normals.size()>=65536) std::abort();
        for(int a=1;a<prime;++a) for(int b=1;b<prime;++b)
            if(a*b%prime==1) inverse[a]=b;
        offsets.resize(prime*prime*prime+1);
        for(const auto& normal:normals) buckets(normal,[&](int i){++offsets[i+1];});
        std::partial_sum(offsets.begin(),offsets.end(),offsets.begin());
        entries.resize(offsets.back());
        auto cursor=offsets;
        for(unsigned s=0;s<normals.size();++s)
            buckets(normals[s],[&](int i){entries[cursor[i]++]=s;});
    }
    bool possible(State x) const {
        while(x[3]%prime==0) {
            int i=0;
            while(i<3 && x[i]%prime==0) ++i;
            if(i<3) {std::swap(x[i],x[3]);break;}
            for(int& u:x)u/=prime; // all coordinates are positive here
        }
        const int inv=inverse[x[3]%prime];
        int bucket=0;
        for(int i=0;i<3;++i) bucket=bucket*prime+(x[i]%prime)*inv%prime;
        for(unsigned e=offsets[bucket]; e<offsets[bucket+1]; ++e) {
            const auto& h=normals[entries[e]];
            if(1LL*h[0]*x[0]+1LL*h[1]*x[1]+1LL*h[2]*x[2]+1LL*h[3]*x[3]==0)
                return true;
        }
        return false;
    }
};

constexpr int pairs[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

bool canEmpty(const TailIndex& index,const State& x,int depth,int previous=-1) {
    if(std::find(x.begin(),x.end(),0)!=x.end()) return true;
    if(depth==0) return false;
    if(depth==tailDepth && !index.possible(x)) return false;
    for(int p=0;p<6;++p) if(x[pairs[p][0]]==x[pairs[p][1]]) return true;
    if(depth==1) return false;
    for(int p=0;p<6;++p) {
        // Disjoint pairs commute. The two opposite pairs in this ordering
        // have index sum five, so retain their increasing order.
        if(previous+p==5 && p<previous) continue;
        int i=pairs[p][0], j=pairs[p][1];
        if(x[i]>x[j]) std::swap(i,j);
        State y=x;
        y[j]-=x[i]; y[i]+=x[i];
        if(canEmpty(index,y,depth-1,p)) return true;
    }
    return false;
}

int main(int argc,char** argv) {
    if(argc!=2) {std::cerr<<"Usage: verify_lower witnesses.tsv\nEach line: S depth x y z w\n";return 2;}
    std::ifstream in(argv[1]);
    if(!in) return 2;
    auto t=std::chrono::steady_clock::now();
    TailIndex index;
    std::cerr<<"tail normals "<<index.normals.size()<<" modular entries "<<index.entries.size()<<"\n";
    int s,d; State x{}; unsigned rows=0,failed=0;
    while(in>>s) {
        if(!(in>>d>>x[0]>>x[1]>>x[2]>>x[3])) return 2;
        // Avoid overflows in x[i]+x[j], and in the deliberately bounded form search.
        if(s<1 || s>100000000 || d<0 || d>10 || *std::min_element(x.begin(),x.end())<0 ||
            std::accumulate(x.begin(),x.end(),0LL)!=s) {
            std::cerr<<"Malformed witness at row "<<rows+1<<"\n";return 2;
        }
        ++rows;
        if(canEmpty(index,x,d)) {
            ++failed;
            std::cout<<s<<" "<<d<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3]<<"\n";
        }
        if(rows%1000==0) std::cerr<<rows<<" rows in "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<" s\n";
    }
    if(!in.eof()||!rows) return 2;
    std::cerr<<"rows "<<rows<<" failures "<<failed<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
    return failed!=0;
}
