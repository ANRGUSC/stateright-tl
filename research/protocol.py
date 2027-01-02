import subprocess,os,random,json
rng=random.Random(13)
for count in (5,6):
 n=sum(i**count for i in (2,4,6))
 order=['base','defer','small','reserve','parent']
 rng.shuffle(order)
 ref=None
 for b in range(5):
  for v in order[b:]+order[:b]:
   r=subprocess.run(['target/rss','target/ablation/pc-'+v,str(count)],capture_output=True,check=True,env=dict(os.environ,SR_HINT=str(n)))
   elapsed,*stats=map(int,r.stdout.split())
   if ref is None:ref=stats
   assert ref==stats and stats[0]==n,(count,stats,ref)
   print(json.dumps(['2pc'+str(count),1,b,v,elapsed,int(r.stderr),*stats]),flush=True)
