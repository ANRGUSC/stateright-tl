from pathlib import Path
import hashlib,json,os,random,subprocess,sys
d=Path(sys.argv[1])
rng=random.Random(250)
models=[] if sys.argv[1]=="--native" else json.load(open("research/models.json"))
models += [dict(key="native"+str(i),n=i*2**i,m=i*2**i*(i+2)//2) for i in [13,15]]
models += [dict(key="chain",n=12001,m=24000)]
for threads in [1,4]:
 for x in models:
  k=x['key']; n=x['n']
  if threads==4 and k not in ['native13','ring13','1','2','vote10']:continue
  payload=b''
  if 'sha' in x:
   payload=(d/k).read_bytes()
   assert hashlib.sha256(payload).hexdigest()==x['sha']
  order=['base','defer','small','reserve','parent']
  rng.shuffle(order);ref=None
  for b in range(5):
   for v in order[b:]+order[:b]:
    r=subprocess.run(['target/rss','target/ablation/'+v,k,str(n),str(threads)],env=dict(os.environ,SR_HINT=str(n)),input=payload,stderr=subprocess.PIPE,stdout=subprocess.PIPE,check=True)
    elapsed,*stats=map(int,r.stdout.split())
    assert stats[:2]==[n,x['m']+1],(k,v,stats)
    if ref is None:ref=stats
    if threads==1:assert stats==ref,(k,v,stats,ref)
    print(json.dumps([k,threads,b,v,elapsed,int(r.stderr),*stats]),flush=True)
  print(k,threads,file=sys.stderr,flush=True)
