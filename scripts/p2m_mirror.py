"""Build the Prove2Me version of a QED solution folder: one file importing the problem's Prove2Me definition,
with the compatibility shims and every .lean file of the solution (lemmas first, Solution.lean last)."""
import glob,hashlib,os,re
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
def mirror(d,pid):
    files=sorted(glob.glob(os.path.join(d,'**/*.lean'),recursive=True),key=lambda p:(p.endswith('/Solution.lean'),p))
    body='\n\n'.join(re.sub(r'^import .*$','',open(p).read(),flags=re.M) for p in files)
    import json
    for a,b in json.load(open(os.path.join(R,'scripts/p2m_patches.json'))).get(os.path.relpath(d.rstrip('/'),os.path.join(R,'solutions')),[]):
        assert a in body, 'stale p2m patch for '+d; body=body.replace(a,b)   # per-solution fixes for Prove2Me's older Mathlib
    compat=open(os.path.join(R,'scripts/p2m_compat.lean')).read()
    needed='\n'.join(l for l in compat.splitlines() if l.startswith('theorem ') and re.search(r'\b'+l.split()[1]+r'\b',body))
    code=f'import Mathlib\nimport Definitions.Def_QED_{pid.split("-")[1]}\n\n'+(needed+'\n\n' if needed else '')+body
    return code,hashlib.sha1(code.encode()).hexdigest()[:12]
if __name__=='__main__':                                  # write mirrors for the CI compile check
    import sys; out=sys.argv[1]; os.makedirs(out,exist_ok=True)
    for d in sorted(glob.glob(os.path.join(R,'solutions/QED-[ME]*/*/'))):
        pid,user=d.rstrip('/').split('/')[-2:]
        code,h=mirror(d,pid); open(f'{out}/Mirror_{pid.replace("-","")}_{re.sub(r"[^A-Za-z0-9]","_",user)}.lean','w').write(code); print(pid,user,h)
