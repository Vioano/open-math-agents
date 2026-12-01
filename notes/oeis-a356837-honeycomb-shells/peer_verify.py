#!/usr/bin/env python3
"""Independent finite exact check of the published {3,5,3} GRTS child automaton.

Read the Figshare v1 ZIP's dumps/353h.txt, not the producer's parsed logs or
fitted recurrence. u[n][s] counts depth-n root descendants having state s.
The check proves the recurrence for this published rooted automaton. The
geometric identification with the honeycomb is the cited 2022 GRTS result.
"""
import argparse, hashlib, json, re, zipfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('zip',nargs='?',default='/tmp/openmath-num7/honey.zip');p.add_argument('--json');a=p.parse_args()
blob=Path(a.zip).read_bytes();z=zipfile.ZipFile(a.zip)
name='honeycombs/dumps/353h.txt';raw=z.read(name);lines=raw.decode('utf-8').splitlines()
heads=[i for i,l in enumerate(lines) if l.startswith('states ')];assert len(heads)==1
h=heads[0];N=int(lines[h].split()[1]);root=int(lines[h+1]);assert N==569 and root==568
children={};port_counts={};parents={}
for line in lines[h+2:]:
 if not line.strip():continue
 m=re.fullmatch(r'state (\d+) (\d+) (.*)',line);assert m,line
 i,n=int(m[1]),int(m[2]);body=m[3];tokens=re.findall(r'\(\s*(?:\d+\s*)+\)|P|\d+',body)
 assert not re.sub(r'\(\s*(?:\d+\s*)+\)|P|\d+','',body).strip()
 assert i not in children and n==20 and len(tokens)==n
 kids=[]
 for t in tokens:
  if t.isdecimal():kids.append(int(t))
  elif t=='P':pass
  else:assert t.startswith('(') and all(0<=int(x)<20 for x in re.findall(r'\d+',t))
 children[i]=kids;port_counts[i]=n;parents[i]=tokens.count('P')
assert set(children)==set(range(N))
assert all(0<=j<N for row in children.values() for j in row)
assert all(parents[i]==(0 if i==root else 1) for i in range(N))
# Preserve repeated child ports: transitions are a multiset, not a set.
def step(v):
 w=[0]*N
 for i,ni in enumerate(v):
  for j in children[i]:w[j]+=ni
 return w
u=[[int(i==root) for i in range(N)]]
for n in range(1,10):u.append(step(u[-1]))
Q=[1,-13,11,-29,29,-11,13,-1]
def residual(n):return [sum(Q[k]*u[n-k][i] for k in range(8)) for i in range(N)]
r8=residual(8);r9=residual(9)
assert sum(r8)==0
assert all(x==0 for x in r9)
seq=[sum(v) for v in u]
expected=[1,20,260,3212,39470,484760,5953532,73117640,897985850,11028509072]
assert seq==expected
P=[sum(Q[k]*seq[n-k] for k in range(min(n,7)+1)) for n in range(8)]
assert P==[1,7,11,23,23,11,7,1]
# Mechanical expansion of the two displayed, factored OEIS polynomials.
def mul(a,b):
 r=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]+=x*y
 return r
assert mul([-1,1],[-1,12,1,30,1,12,-1])==Q
assert mul([1,1],[1,6,5,18,5,6,1])==P
result={
 'zip_sha256':hashlib.sha256(blob).hexdigest(),
 'dump_entry':name,'dump_sha256':hashlib.sha256(raw).hexdigest(),
 'states':N,'root':root,'child_port_count':sum(map(len,children.values())),
 'each_state_port_count':20,'parent_port_counts_checked':True,
 'first_10_shell_sizes':seq,'denominator_coefficients':Q,'numerator_coefficients':P,
 'depth_8_scalar_residual':sum(r8),'depth_8_nonzero_state_residuals':sum(x!=0 for x in r8),
 'depth_9_nonzero_state_residuals':sum(x!=0 for x in r9),
 'depth_9_all_569_state_residuals_zero':True,
 'induction':'For n>=9, R[n+1]=R[n]*M; R[9]=0 implies all later R[n]=0. The separate scalar check at n=8 closes the first recurrence index.',
 'scope':'Exact all-depth recurrence and rational generating function for the published child automaton. Honeycomb correspondence uses Celinska-Kopczynska--Kopczynski (2022), sections 2 and 4 and Appendix B Table 2; not independently re-proved by this arithmetic script.'}
if a.json:Path(a.json).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
