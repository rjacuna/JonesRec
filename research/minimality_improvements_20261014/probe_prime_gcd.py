"""Run with sage -python: reproduce actual interpolation prime limit."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from sage.all import next_prime
from minimality.casoratian import interpolate

for p in [536870909, int(next_prime(536870909))]:
    samples=[]
    for g in [17,54,91,128,165]:
        for z in [29,100,171,242,313]:
            a=(g*z+2)*pow(g+z,-1,p)%p
            samples.append({'p':p,'g':g,'z':z,'order':1,'relation':[a,1]})
    try:
        image=interpolate(samples,1,1)
        print(p,'interpolate succeeds',image['denominator_pivot'])
    except Exception as error:
        print(p,type(error).__name__,str(error))
