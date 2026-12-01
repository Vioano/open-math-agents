// Compute, for every cell, the last time it can get to infinity. A dual edge
// has capacity equal to the birth time of the toothpick wall that blocks it.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <iostream>
#include <stdexcept>
#include <vector>
using Age=std::uint16_t;
struct Start{int point;bool vertical;};
struct Grid{
 int n, radius, side, size;
 std::vector<Age> east,north;
 std::vector<unsigned char> touches;
 explicit Grid(int stage):n(stage),radius(n/2+4),side(2*radius+1),size(side*side),
  east(size,n+1),north(size,n+1),touches(size){}
 int id(int x,int y)const{return (y+radius)*side+x+radius;}
 int x(int i)const{return i%side-radius;}
 int y(int i)const{return i/side-radius;}
 void grow(){
  std::vector<Start> curr{{id(0,0),true}}, candidates;
  for(int t=1;t<=n;t++){
   candidates.clear();
   for(auto [p,vertical]:curr){
    if(std::abs(x(p))>=radius-2||std::abs(y(p))>=radius-2)throw std::runtime_error("grid too small");
    int shift=vertical?side:1;
    for(int k:{p-shift,p,p+shift})++touches[k];
    candidates.push_back({p-shift,!vertical});candidates.push_back({p+shift,!vertical});
    if(vertical){east[p-1]=std::min<Age>(east[p-1],t);east[p-side-1]=std::min<Age>(east[p-side-1],t);}
    else{north[p-side]=std::min<Age>(north[p-side],t);north[p-side-1]=std::min<Age>(north[p-side-1],t);}
   }
   curr.clear();
   for(auto c:candidates)if(touches[c.point]==1)curr.push_back(c);
  }
 }
 std::vector<Age> ages()const{
  std::vector<Age> best(size);
  std::vector<std::vector<int>> buckets(n+2);
  best[0]=n+1;buckets[n+1].push_back(0);
  auto relax=[&](int target,Age candidate){
   if(candidate>best[target]){best[target]=candidate;buckets[candidate].push_back(target);}
  };
  for(int t=n+1;t>0;t--){
   auto& bucket=buckets[t];
   for(std::size_t i=0;i<bucket.size();i++){
    int p=bucket[i];if(best[p]!=t)continue;Age now=t;
    if(p%side>0)relax(p-1,std::min(now,east[p-1]));
    if(p%side<side-1)relax(p+1,std::min(now,east[p]));
    if(p>=side)relax(p-side,std::min(now,north[p-side]));
    if(p<size-side)relax(p+side,std::min(now,north[p]));
   }
  }
  return best;
 }
};
int main(int argc,char**argv){
 int n=argc==2?std::atoi(argv[1]):512;
 if(n<4||n>4096||(n&(n-1)))return 2;
 Grid g(n);g.grow();auto b=g.ages();
 auto a=[&](int x,int y){return b[g.id(x,y)];};
 int cells=0;long long even=0,odd=0,comparisons=0;
 for(int p=0;p<g.size;p++){
  int x=g.x(p),y=g.y(p);
  bool inside=x>=-(n/2-1)&&x<(n/2-1)&&y>=-n/2&&y<n/2;
  if((b[p]<=n)!=inside){std::cerr<<"box mismatch "<<x<<' '<<y<<'\n';return 1;}
  if(!inside)continue;
  ++cells;if(b[p]%2)++odd;else ++even;
  if(b[p]!=a(-x-1,y)||b[p]!=a(x,-y-1))return 1;
 }
 auto check=[&](bool cond){++comparisons;if(!cond)throw std::runtime_error("birth-time identity failed");};
 for(int L=2;4*L<=n;L*=2){
  for(int u=0;u<L-1;u++)for(int v=0;v<L;v++){
   check(a(L-1-u,L+v)==a(u,v)+2*L);
   check(a(L+u,L+v)==a(u,v)+2*L);
   check(a(L-1+v,L-1-u)==a(u,v)+2*L-1);
  }
  for(int i=0;i<L;i++){check(a(L-1+i,0)==4*L-1);check(a(0,L+i)==4*L);}
 }
 std::cout<<"stage "<<n<<" enclosed "<<cells<<" odd "<<odd<<" even "<<even<<" exact birth checks "<<comparisons<<"\n";
}
