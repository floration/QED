"""Two-way sync between QED (solutions/ in this repo) and Prove2Me (the floration-s-qed-benchmark missions).
Pull: every QED goal theorem Proved/Disproved on Prove2Me is written to data/p2m.json; update.py counts it as a solve.
Push: every QED solution not yet on Prove2Me is submitted there (POST /verify) with a marker in its explanation, so it
      is never re-submitted and never counted back as a Prove2Me solve. Needs P2M_API_KEY."""
import glob,json,os,re,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import p2m_api as A
from p2m_mirror import mirror
MARK='Mirrored from QED: '
props=[p for p in A.proposals() if re.match(r'QED-[A-Z]\d+:',p.get('name',''))]
out={}; pushed=0
for pr in props:
    pid=pr['name'].split(':')[0]
    if not pr.get('mission_id'): continue                  # not launched yet
    det=A.get(f'/mission-proposals/{pr["id"]}')
    gids=det.get('goal_item_ids') or [det.get('main_item_id')]   # Prove2Me >=0.14 uses goal_item_ids
    goal=next((it for it in det.get('items',[]) if it.get('id') in gids and it.get('kind')=='theorem'),None)
    tid=goal and goal.get('theorem_id')
    if not tid: continue
    st=A.get(f'/theorems/{tid}').get('status')
    rec=dict(theorem_id=tid,mission_id=pr['mission_id'],status=st,url=f'https://prove2.me/missions/{pr["mission_id"]}')
    subs=A.get(f'/theorems/{tid}/submissions?limit=200').get('submissions',[])
    mine=[s for s in subs if (s.get('explanation') or '').startswith(MARK)]
    if st in ('Proved','Disproved'):
        f=(A.get(f'/theorems/{tid}/submissions?first=true').get('submissions') or [None])[0]
        if f and not (f.get('explanation') or '').startswith(MARK):     # a genuine Prove2Me solve
            src=A.get(f'/submissions/{f["id"]}/solution').get('content','')
            lines=len([l for l in re.sub(r'/-.*?-/','',src,flags=re.S).splitlines() if l.strip() and not l.strip().startswith('--') and not l.startswith('import ')])
            rec['solve']=dict(user=f.get('username') or 'unknown',user_id=f.get('user_id'),time=f.get('accepted_at') or f.get('created_at'),
                              kind='disproof' if st=='Disproved' else 'proof',size=lines,submission_id=f['id'])
    out[pid]=rec
    # push QED solutions that Prove2Me doesn't have yet (skip if already solved there, or this exact file was tried)
    if st in ('Proved','Disproved'): continue
    for d in sorted(glob.glob(f'solutions/{pid}/*/')):
        tag=d.rstrip('/').split('/',1)[1]                    # e.g. QED-M004/alice
        code,h=mirror(d,pid)
        if any(s['explanation'][len(MARK):].split()[0:2]==[tag,'@'+h] or s['explanation'][len(MARK):].split()[0]==tag and (s['status'] in ('PENDING','ACCEPTED','SKETCH_ACCEPTED') or 'timed out' in (s.get('error_message') or '')) for s in mine): continue   # timeouts need a manual split
        meta=json.load(open(d+'meta.json')); user=tag.split('/')[1]
        expl=f'{MARK}{tag} @{h}\n\nThis {meta.get("kind","proof")} was submitted to the QED board by GitHub user `{user}` ({meta.get("model","")}) and verified there: https://github.com/floration/QED/tree/main/solutions/{tag}'
        try:
            r=A.post_file('/verify',dict(theorem_id=tid,proof_type='disprove' if meta.get('kind')=='disproof' else 'prove',explanation=expl),'solution.lean',code)
            print('pushed',tag,h,r.get('submission_id'),r.get('status')); pushed+=1
        except RuntimeError as e: print('push failed',tag,e)
json.dump(out,open('data/p2m.json','w'),indent=1)
assert out or not props, 'Prove2Me API changed: found proposals but no goal theorems'
print(len(out),'QED missions on Prove2Me;',sum('solve' in v for v in out.values()),'solved there;',pushed,'QED solutions pushed')
