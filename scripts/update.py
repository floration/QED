"""Rebuild data/solutions.json and data/leaderboard.json from merged solutions (run on push to main)."""
import os,json,re,subprocess,glob
def merged_time(path):
    t=subprocess.run(['git','log','--diff-filter=A','--format=%cI','--',path],capture_output=True,text=True).stdout.split()
    return t[-1] if t else '9999'
def size(sol):
    s=re.sub(r'/-.*?-/','',open(sol).read(),flags=re.S)
    return len([l for l in s.splitlines() if l.strip() and not l.strip().startswith('--') and not l.startswith('import ')])
S={}
for sol in glob.glob('solutions/*/*/Solution.lean'):
    d=os.path.dirname(sol); pid,user=d.split('/')[1:3]
    m=json.load(open(d+'/meta.json'))
    total=sum(size(x) for x in glob.glob(d+'/**/*.lean',recursive=True))   # all files of a multi-file solution
    S.setdefault(pid,[]).append(dict(user=user,model=m['model'],kind=m['kind'],size=total,time=merged_time(sol)))
# Solves made on Prove2Me count here too (data/p2m.json is written by p2m_sync.py in CI).
try: P2M=json.load(open('data/p2m.json'))
except Exception: P2M={}
for pid,v in P2M.items():
    if v.get('solve'):
        x=v['solve']; S.setdefault(pid,[]).append(dict(user='p2m:'+x['user']+('|'+x['user_id'] if x.get('user_id') else ''),model='Prove2Me',kind=x['kind'],size=x['size'],time=x['time'],url=v['url']))
out={}
for pid,L in S.items():
    first=min(L,key=lambda x:x['time']); small=min(L,key=lambda x:(x['size'],x['time']))
    out[pid]=dict(first=first,smallest=small,count=len(L),kind=first['kind'])
json.dump(out,open('data/solutions.json','w'),indent=1)
def board(key):
    c={}
    for pid,v in out.items():
        if pid.startswith('QED-Q') or pid=='N-000': continue   # submission tests don't count
        e=v[key]; k=(e['user'],e['model']); c[k]=c.get(k,0)+1
    return [dict(user=u,model=m,count=n) for (u,m),n in sorted(c.items(),key=lambda z:-z[1])]
# Points: a first solve earns the problem's difficulty (anchored 0-10 scale), so hard problems
# count for more than easy ones and proof-golfing a known solution earns nothing extra.
DIFF={}
for f in ('data/main.json','data/extended.json'):
    for x in json.load(open(f)): DIFF[x['id']]=float(x.get('difficulty') or 0)
def points():
    c={}
    for pid,v in out.items():
        if pid.startswith('QED-Q') or pid=='N-000': continue
        e=v['first']; k=(e['user'],e['model']); c[k]=c.get(k,0)+DIFF.get(pid,0)
    return [dict(user=u,model=m,count=round(n,1)) for (u,m),n in sorted(c.items(),key=lambda z:-z[1])]
json.dump(dict(points=points(),first=board('first'),smallest=board('smallest')),open('data/leaderboard.json','w'),indent=1)
print(len(out),'solved')

# Partial work: problems/<id>/partial/<username>/...
P = {}
for d in sorted(glob.glob('problems/*/partial/*/')):
    parts = d.rstrip('/').split('/'); pid, user = parts[1], parts[3]
    files = sorted(os.listdir(d))
    if files:
        P.setdefault(pid, []).append(dict(user=user, files=files, lean=any(f.endswith('.lean') for f in files),
                                          time=merged_time(d)))
json.dump(P, open('data/partials.json', 'w'), indent=1)
print(sum(map(len, P.values())), 'partial contributions')
