import csv,json,statistics as st
from pathlib import Path
from collections import defaultdict
data=defaultdict(list)
for f in ['raw','protocol']:
 path=Path('research/'+f+'.jsonl')
 if not path.exists():continue
 for line in path.read_text().splitlines():
  k,t,b,v,ns,rss,n,g,depth,a,z=json.loads(line)
  data[k,t,v].append((ns/1e6,rss/1024,n,g,depth,a,z))
means={}
variants=['base','defer','small','reserve','parent']
with open('research/results.csv','w') as out:
 w=csv.writer(out);w.writerow('model threads variant ms peak_MiB speedup memory_saved_pct unique generated depth trace1 trace2 min_ms max_ms'.split())
 for k,t,v in data:
  rows=data[k,t,v]
  if len(rows)!=5:continue
  stats=list(map(st.median,zip(*rows)))
  means[k,t,v]=stats[:2]
 for (k,t,v),(ms,mem) in means.items():
  if (k,t,'base') not in means:continue
  rows=data[k,t,v];base,rss=means[k,t,'base']
  vals=list(zip(*rows))
  w.writerow([k,t,v,round(ms,4),round(mem,3),round(base/ms,3),round(100-100*mem/rss,2),*[st.median(x) for x in vals[2:]],round(min(vals[0]),4),round(max(vals[0]),4)])
for k,t,v in means:
 if v=='base' and all((k,t,a) in means for a in variants):
  print(k,t,*['%.2f/%.1f'%tuple(means[k,t,a]) for a in variants])
for group,keys in [('table',[(x['key'],1) for x in json.load(open('research/models.json'))]),('parallel',[(k,4) for k in ('native13','ring13','1','2','vote10')])]:
 for v in variants[1:]:
  if not all((k,t,u) in means for k,t in keys for u in ('base',v)): continue
  ratios=[(means[k,t,'base'][0]/means[k,t,v][0],means[k,t,v][1]/means[k,t,'base'][1]) for k,t in keys]
  a,b=zip(*ratios)
  print(group,v,round(st.geometric_mean(a),3),sum(x>1 for x in a),round(100*(1-st.geometric_mean(b)),1))
