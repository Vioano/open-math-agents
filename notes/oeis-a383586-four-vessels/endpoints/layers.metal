#include <metal_stdlib>
using namespace metal;
struct Row { ushort a,b; uint word; };
inline void cmp(thread uint& a,thread uint& b) { uint lo=min(a,b); b=max(a,b); a=lo; }
inline uint bitmap(uint4 q,device const uint* first,device const Row* rows,thread uint& mask){
    uint a=q.x,b=q.y,c=q.z,d=q.w;
    cmp(a,b);cmp(c,d);cmp(a,c);cmp(b,d);cmp(b,c);
    uint offset=c-b;
    mask=1u<<(offset&31);
    return rows[first[a]+b-a].word + (offset>>5);
}
kernel void iterate(device const Row* rows [[buffer(0)]],device const uint* first [[buffer(1)]],
  device const uint* src [[buffer(2)]],device atomic_uint* dst [[buffer(3)]],
  constant uint4& params [[buffer(4)]], uint row [[threadgroup_position_in_grid]],
  uint lane [[thread_index_in_threadgroup]], uint unit [[thread_index_in_simdgroup]],
  uint lanes [[threads_per_threadgroup]]){
  Row r=rows[row+params.z];
  uint a=r.a,b=r.b,maxc=(params.x-a-b)>>1;
  uint len=maxc-b+1, mode=params.y;
  for(uint h=lane; h<((len+lanes-1)/lanes)*lanes;h+=lanes){
    uint c=b+h;
    uint4 q=uint4(a,b,c,params.x-a-b-c);
    bool valid=(h<len);
    if(mode==0 || mode==2){
      bool good=valid && (mode==0 ? a==0 : ((src[r.word+(h>>5)]>>(h&31))&1u));
      if(mode==2 && valid && !good){
        for(uint i=0;i<4 && !good;i++) for(uint j=i+1;j<4 && !good;j++){
          uint4 z=q; z[j]-=z[i]; z[i]*=2;
          uint mask;uint w=bitmap(z,first,rows,mask);
          good=(src[w]&mask)!=0;
        }
      }
      uint packed=simd_sum(good?(1u<<unit):0u);
      if(unit==0 && valid) atomic_store_explicit(dst+r.word+(h>>5),packed,memory_order_relaxed);
    }else if(valid && ((src[r.word+(h>>5)]>>(h&31))&1u)){
      for(uint i=0;i<4;i++){
        if((q[i]&1) || q[i]==0) continue;
        for(uint j=0;j<4;j++) if(i!=j){
          uint4 z=q; z[i]>>=1; z[j]+=z[i];
          uint mask;uint w=bitmap(z,first,rows,mask);
          atomic_fetch_or_explicit(dst+w,mask,memory_order_relaxed);
        }
      }
    }
  }
}
