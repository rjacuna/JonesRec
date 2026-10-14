"""Serial conditional minimality continuation; no time/degree guards."""
import argparse,hashlib,json,sqlite3,subprocess,sys,time
from pathlib import Path
root=Path(__file__).resolve().parents[1]
out=root/'out/minimality';events=out/'serial_assumed_progress.jsonl'
def emit(d):
 print(json.dumps(d,sort_keys=True),flush=True)
 with events.open('a') as f:f.write(json.dumps(d,sort_keys=True)+'\n')
def invoke(args):
 p=subprocess.Popen([sys.executable,'-u','-m','minimality',*args],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 saved=None
 for line in p.stdout:
  print(line,end='',flush=True)
  if line.startswith('SAVED '):saved=Path(line.split()[1])
 rc=p.wait()
 if rc:raise RuntimeError('command failed: '+str(args)+' exit '+str(rc))
 return saved

def finish_search(cert, replay_discovery=False, runner=invoke):
    """Discovery already checks exact identities; full rediscovery is opt-in."""
    if replay_discovery:
        runner(['verify',str(cert),'--db',str(out/'serial_assumed_replay.sqlite')])
    return 'passed' if replay_discovery else 'not-requested'


def check_modular(path):
    """Separate witness checking is mandatory, regardless of replay policy."""
    subprocess.run(['sage','-python','aj/mincert_check.py',str(path)],cwd=root,check=True)


def completed_knots():
    completed=set()
    if events.exists():
        for line in events.read_text().splitlines():
            d=json.loads(line)
            if d.get('status') in ('minimal','conditional-minimal') and d.get('certificate') and Path(d['certificate']).exists():
                completed.add(d['knot'])
    # Successful pinned discovery packets retain their original proof sources.
    for path in out.glob('*.json'):
        d=json.loads(path.read_text())
        if d.get('schema') in ('minimality-numeric-v1','minimality-v1') and d.get('status') in ('minimal','conditional-minimal'):
            completed.add(d['binding']['knot'])
    return completed


def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('knots',nargs='*',help='default: stored A operators from 6_2 onward')
    ap.add_argument('--replay-discovery',action='store_true',help='repeat full factor discovery after each successful search (optional reproducibility check)')
    args=ap.parse_args(argv)
    done=completed_knots()
    con=sqlite3.connect((root/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro',uri=True);con.row_factory=sqlite3.Row
    knots=[r[0] for r in con.execute("SELECT DISTINCT knot FROM ops WHERE kind='A'")]
    key=lambda n:tuple(map(int,n.split('_')))
    for knot in sorted([n for n in knots if key(n)>=key('6_2') and n not in done and (not args.knots or n in args.knots)],key=key):
     start=time.monotonic();path=root/'out/qholo'/(knot+'_ahat.json')
     if not path.exists():
      r=con.execute("SELECT * FROM ops WHERE knot=? AND kind='A' ORDER BY valid DESC,ord ASC,terms ASC,id DESC LIMIT 1",(knot,)).fetchone()
      record={'knot':knot,'kind':'A','order':r['ord'],'coefficients':json.loads(r['coeffs']),'provenance':{'store':'out/jonesrec_ops.sqlite','revision':r['id'],'source':r['source'],'created':r['created'],'finite_window_valid':r['valid']}}
      raw=(json.dumps(record,sort_keys=True,separators=(',',':'))+'\n').encode();sha=hashlib.sha256(raw).hexdigest()
      path=out/'inputs'/(knot+'_store_'+sha[:16]+'.json');path.parent.mkdir(exist_ok=True)
      if path.exists():assert path.read_bytes()==raw
      else:
       with path.open('xb') as f:f.write(raw)
     emit({'knot':knot,'stage':'start','input':str(path)})
     cert=None
     for g in (2,3,5):
      cert=invoke(['certify',str(path),'--assume-annihilation','--backend','ore-specialized','--q',str(g),'--db',str(out/'serial_assumed.sqlite')])
      result=json.loads(cert.read_text())
      if result['status']=='conditional-minimal':break
     if result['status']!='conditional-minimal':
      tag='_serial_assumed_20261014'
      legacy=root/'out/mincert'/(knot+'_g2'+tag+'.json')
      if not legacy.exists():subprocess.run(['sage','-python','aj/mincert.py',knot,'--q','2','--routes','dcurv,squeeze,system','--tag',tag],cwd=root,check=True)
      if legacy.exists():
       doc=json.loads(legacy.read_text())
       if doc.get('order_exclusions_complete'):
        pinned=json.loads(path.read_text())
        revision=doc['common']['Ahat_store']['id']
        row=con.execute('SELECT coeffs FROM ops WHERE id=?',(revision,)).fetchone()
        if row is None or sorted(json.loads(row[0]))!=sorted(pinned['coefficients']):raise ValueError('modular proof targets a different operator')
        check_modular(legacy)
        raw=legacy.read_bytes();sha=hashlib.sha256(raw).hexdigest();immutable=out/(knot+'_modular_'+sha[:16]+'.json')
        if immutable.exists():assert immutable.read_bytes()==raw
        else:
         with immutable.open('xb') as f:f.write(raw)
        emit({'knot':knot,'status':'conditional-minimal','E_order':doc['order'],'certificate':str(immutable),'certificate_sha256':sha,'replay':'passed','route':'independent modular curvature and degree-bound checker','same_operator_revision':revision,'wall_seconds':time.monotonic()-start})
        continue
      cert=invoke(['certify',str(path),'--assume-annihilation','--backend','qhyper','--db',str(out/'serial_assumed.sqlite')]);result=json.loads(cert.read_text())
     replay=finish_search(cert,args.replay_discovery)
     emit({'knot':knot,'status':result['status'],'certificate':str(cert),'discovery_replay':replay,'exact_checks':'passed','wall_seconds':time.monotonic()-start})
    emit({'stage':'complete'})


if __name__=='__main__':main()
