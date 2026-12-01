import random,subprocess,json,pathlib,math,sys
N=716;bad={16,352,715};accepted=[]
for x in range(2,N+1):
 if x in bad: continue
 prod=x
 for y in accepted[::-1]:
  prod*=y
  if prod>N: break
  bad.add(prod)
 accepted.append(x)
primes=[x for x in range(2,N+1) if all(x%d for d in range(2,math.isqrt(x)+1))]
G=max([primes[i+1]-primes[i]-1 for i in range(len(primes)-1)]+[N-primes[-1]])
P=N**G; fac=1;L=0
while fac*(L+2)<=P: L+=1;fac*=L+1
assert G==17 and L==39
composites=[x for x in range(4,N) if x not in primes]
r=random.Random(392241)
mutations=[[],[16],[352],[715]]+[r.sample(composites,r.choice([1,2,3,5,8])) for _ in range(20)]
def witness(seq):
 seen={}
 for i,x in enumerate(seq):
  p=x
  for j in range(i+1,min(i+L,len(seq))):
   p*=seq[j]
   if p>P: break
   for a,b in seen.get(p,[]):
    if b<i or j<a: return {'starts':[seq[a],seq[i]],'lengths':[b-a+1,j-i+1]}
   seen.setdefault(p,[]).append((i,j))
 return None
all=[]
for changes in mutations:
 newbad=bad.symmetric_difference(changes);seq=[x for x in range(2,N+1) if x not in newbad]
 brute=witness(seq)
 p=subprocess.run([sys.argv[1],*map(str,changes)],capture_output=True,text=True,timeout=10)
 miss=bool(brute) and p.returncode==0
 all.append({'toggles':changes,'brute_disjoint_witness':brute,'checker_returncode':p.returncode,'false_negative':miss,'output':p.stdout})
print(json.dumps({'cases':len(all),'nontrivial_exact_collisions':sum(x['brute_disjoint_witness'] is not None for x in all),'false_negatives':sum(x['false_negative'] for x in all),'unexpected_exit_codes':[x for x in all if x['checker_returncode'] not in [0,2]]},indent=2))
pathlib.Path(sys.argv[2]).write_text(json.dumps(all,indent=2))
