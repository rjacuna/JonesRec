#!/usr/bin/env sage-python
"""Export exact scalar certificates from the live affine producer.

Run with sage -python. Reports are QQ(A,u,v) fractions. Lean independently
reconstructs the Counter/Racah formula from metadata and checks every local
arithmetic identity, with kernel `decide`, not numeric specialization.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "twobridge"))
from symbolic_fusion_runtime import generic as g


def fraction(value):
    value = g.F(value)
    def terms(poly):
        return [[list(map(int, key)), [int(c.numerator()), int(c.denominator())]]
                for key, c in sorted(poly.dict().items())]
    return {"numerator": terms(value.numerator()), "denominator": terms(value.denominator())}


def node(op, *children, atom=None):
    if op == "constant": value = g.F(atom)
    elif op == "monomial": value = g.A**atom[0]*g.u**atom[1]*g.v**atom[2]
    elif op == "add": value = children[0][1]+children[1][1]
    elif op == "mul": value = children[0][1]*children[1][1]
    elif op == "inv":
        if not children[0][1]: raise ValueError("identically zero divisor")
        value = 1/children[0][1]
    else: raise ValueError(op)
    result = {"op": op, "reported": fraction(value)}
    if atom is not None: result["atom"] = atom
    if children: result["children"] = [c[0] for c in children]
    return result, value


def constant(q): return node("constant", atom=q)
def monomial(label): return node("monomial", atom=[label[2], label[0], label[1]])
def mul(x,y): return node("mul", x,y)
def add(x,y): return node("add", x,y)
def inv(x): return node("inv",x)
def neg(x): return mul(constant(-1),x)
def power(x,n):
    out=constant(1)
    for _ in range(abs(n)): out=mul(x,out)
    return out if n >= 0 else inv(out)
def product(xs):
    out=constant(1)
    for x in reversed(xs): out=mul(x,out)
    return out

def quantum(l):
    z=monomial(l+l)
    return mul(add(z,neg(inv(z))),inv(add(monomial(g.L(0,0,2)),neg(monomial(g.L(0,0,-2))))))

def counter(r):
    groups={}
    for l,e in r.facts.items():
        if e: groups.setdefault(tuple(l[:2]),[]).append((l,int(e)))
    xs=[]
    for k,rows in sorted(groups.items()):
        lo=min(l[2] for l,e in rows)
        group=[]
        for l,e in sorted(rows):
            start=0 if k==(0,0) else lo
            group.append(power(product([quantum(g.L(*k,c)) for c in range(start+1,l[2]+1)]),e))
        xs.append(product(group))
    result,value=mul(power(constant(-1),r.parity[2]),product(xs))
    # Report the value actually returned by production, independently of the
    # certificate arithmetic. Any discrepancy is rejected by Lean.
    result["reported"]=fraction(r.value())
    return result,value


def export_counter(r):
    if any(r.parity[i] % 2 for i in (0,1)): raise ValueError("uncancelled parity")
    cert,_=counter(r)
    return {"version":1,"kind":"counter", "parity":list(r.parity),
            "facts":[[list(l),int(e)] for l,e in sorted(r.facts.items()) if e],
            "certificate":cert}


def export_recouple(labels):
    labels=tuple(g.L(*l) for l in labels)
    if not all(g.admissible(*tri) for tri in ((labels[0],labels[1],labels[2]),
        (labels[3],labels[4],labels[2]),(labels[0],labels[4],labels[5]),
        (labels[1],labels[3],labels[5]))):
        raise ValueError("inadmissible input; no admitted Racah certificate")
    programs=g.recouple_programs(*labels)
    cert=constant(0)
    for r in reversed(programs): cert=add(counter(r),cert)
    cert[0]["reported"]=fraction(g.recouple(*labels))
    a,b,i,c,d,j=labels
    low=[(a+b+i)//2,(d+c+i)//2,(a+d+j)//2,(c+b+j)//2]
    high=[(d+b+i+j)//2,(a+c+i+j)//2,(a+d+c+b)//2]
    return {"version":1,"kind":"racah","input":[list(l) for l in labels],
            "lo":list(max(low)),"hi":list(min(high)),"count":len(programs)-1,
            "programs":[{"parity":list(r.parity),"candidates":[list(l) for l in sorted(r.facts)],"facts":[[list(l),int(e)] for l,e in sorted(r.facts.items()) if e]} for r in programs],
            "certificate":cert[0]}


def integer(n):
    if type(n) is not int: raise ValueError("expected integer")
    return str(n) if n>=0 else f"({n})"
def label(l):
    if len(l)!=3: raise ValueError("expected triple")
    return "⟨"+",".join(map(integer,l))+"⟩"
def rat(q):
    if len(q)!=2 or type(q[1]) is not int or q[1]<=0: raise ValueError("invalid rational denominator")
    return integer(q[0]) if q[1]==1 else f"({integer(q[0])}/{q[1]} : ℚ)"
def frac(p):
    def poly(rows): return "["+",".join(f"({label(k)},{rat(q)})" for k,q in rows)+"]"
    return "⟨"+poly(p["numerator"])+","+poly(p["denominator"])+"⟩"
def cert(c):
    arity={"constant":0,"monomial":0,"add":2,"mul":2,"inv":1}
    if c["op"] not in arity or len(c.get("children",[]))!=arity[c["op"]]:
        raise ValueError("unknown operation or wrong arity")
    args=[cert(x) for x in c.get("children",[])]
    if c["op"]=="constant": args.insert(0,integer(c["atom"]))
    if c["op"]=="monomial": args.insert(0,label(c["atom"]))
    return "(."+c["op"]+" "+" ".join(args+[frac(c["reported"])])+")"


def certificate_declarations(c, name):
    # Validate the packet before emitting any source.
    cert(c)
    declarations=[]
    known={}
    def emit(row):
        key=json.dumps(row,sort_keys=True,separators=(",",":"))
        if key in known: return known[key]
        children=[emit(child) for child in row.get("children",[])]
        node_name=f"{name}Node{len(known)}"
        known[key]=node_name
        args=children[:]
        if row['op']=='constant': args.insert(0,integer(row['atom']))
        elif row['op']=='monomial': args.insert(0,label(row['atom']))
        args.append(frac(row['reported']))
        declarations.append(f"def {node_name} : Certificate := .{row['op']} "+" ".join(args)+"\n")
        proof=f"theorem {node_name}Checked : {node_name}.check=true := by\n  apply Certificate.check_{row['op']} "+" ".join(args)+"\n"
        for child in children: proof+=f"  · exact {child}Checked\n"
        proof+="  · decide +kernel\n" if children else "  decide +kernel\n"
        declarations.append(proof)
        return node_name
    root=emit(c)
    declarations.append(f"abbrev {name} : Certificate := {root}\n")
    declarations.append(f"theorem {name}ArithmeticChecked : {name}.check=true := {root}Checked\n")
    return "".join(declarations)


def program_literal(parity, facts):
    if any(e == 0 for _,e in facts) or len({tuple(l) for l,_ in facts}) != len(facts):
        raise ValueError("Counter rows must be unique and nonzero")
    support="{"+",".join(label(l) for l,e in facts)+"}" if facts else "∅"
    fun="0"
    for l,e in reversed(facts): fun=f"if x={label(l)} then {integer(e)} else {fun}"
    proof="by intro x; split_ifs <;> simp_all" if facts else "by simp"
    return f"⟨⟨{support},fun x => {fun},{proof}⟩,{label(parity)}⟩"


def lean_source(data, name="exported"):
    if not name.isidentifier() or not name.isascii(): raise ValueError("invalid declaration name")
    if data["version"]!=1: raise ValueError("unsupported schema version")
    head="import JonesRec.SkeinUV.AffineExport\nopen JonesRec.SkeinUV\nopen RationalReplay RationalReplay.Wire\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n"
    head+=certificate_declarations(data['certificate'],name)
    if data["kind"]=="counter":
        head+=f"def {name}Program : AffineNorm.Program := {program_literal(data['parity'],data['facts'])}\n"
        expected=f"AffineExpression.counter {name}Program"
    elif data["kind"]=="racah":
        head+=f"def {name}Input : AffineRacah.Input := ⟨"+",".join(label(l) for l in data["input"])+"⟩\n"
        head+=f"def {name}Bounds : AffineRacah.Bounds {name}Input := {{ lo := {label(data['lo'])}, hi := {label(data['hi'])}, count := {integer(data['count'])}, lo_mem := by decide, hi_mem := by decide, lower := by norm_num [{name}Input, AffineRacah.Input.low, AffineRacah.sub, Label.LexNonnegative, Label.add, Label.neg, Label.half], upper := by norm_num [{name}Input, AffineRacah.Input.high, AffineRacah.sub, Label.LexNonnegative, Label.add, Label.neg, Label.half], span := by decide }}\n"
        for i,p in enumerate(data["programs"]):
            head+=f"def {name}P{i} : AffineNorm.Program := {program_literal(p['parity'],p['facts'])}\n"
        plist="["+",".join(f"{name}P{i}" for i in range(len(data["programs"])))+"]"
        defs=[f"{name}Input"]+[f"{name}P{i}" for i in range(len(data["programs"]))]
        defs+=['AffineRacah.summand','AffineRacah.product',
          'AffineRacah.Input.high','AffineRacah.Input.low','AffineRacah.Input.colors','AffineRacah.sub',
          'AffineNorm.Program.mul','AffineNorm.Program.inv','AffineNorm.Program.one',
          'AffineNorm.Program.fact','AffineNorm.Program.sign','AffineNorm.Program.theta',
          'AffineNorm.Program.thetaArms','AffineNorm.Program.delta',
          'Label.add','Label.neg','Label.half','Label.constant']
        ds=",".join(defs)
        equations="List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.zero_apply,Finsupp.single_apply"
        calls=[]
        for i,p in enumerate(data["programs"]):
            k=[data['lo'][0],data['lo'][1],data['lo'][2]+i]
            call=f"AffineRacah.summand {name}Input {label(k)}"
            calls.append(call)
            head+=f"theorem {name}Program{i} : {call} = {name}P{i} := by\n  apply AffineNorm.Program.ext\n  · ext x\n"
            for j,l in enumerate(p['candidates']):
                head+=f"    rcases eq_or_ne x {label(l)} with rfl | h{j}\n    · norm_num [{ds},{equations}]\n"
            hs=",".join('h'+str(j) for j in range(len(p['candidates'])))
            head+=f"    norm_num [{ds},{equations},eq_comm{','+hs if hs else ''}]\n"
            head+=f"  · norm_num [{ds},{equations}]\n"
        head+=f"theorem {name}Programs : AffineRacah.programs {name}Input {name}Bounds = {plist} := by\n"
        head+="  change ["+",".join(calls)+f"] = {plist}\n"
        head+="  rw ["+",".join(f"{name}Program{i}" for i in range(len(data['programs'])))+"]\n"
        expected=f"AffineExpression.racah {name}Input {name}Bounds"
    else: raise ValueError("unsupported kind")
    if data["kind"]=="racah":
        head+=f"theorem {name}Checked : {name}.checkAgainst ({expected})=true := by\n  unfold AffineExpression.racah\n  rw [{name}Programs]\n  apply Bool.and_eq_true_iff.mpr\n  exact ⟨{name}ArithmeticChecked, by decide +kernel⟩\n"
    else:
        head+=f"theorem {name}Checked : {name}.checkAgainst ({expected})=true := by\n  apply Bool.and_eq_true_iff.mpr\n  exact ⟨{name}ArithmeticChecked, by decide +kernel⟩\n"
    head+=f"theorem {name}Value : {name}.report.decode.eval formalMap = ({expected}).eval formalMap := {name}.checked_rational_function ({expected}) {name}Checked\n"
    head+=f"#print axioms {name}Checked\n#print axioms {name}Value\n"
    return head


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path,help="JSON metadata request, or a previously exported certificate")
    parser.add_argument("output",type=Path)
    parser.add_argument("--lean",action="store_true",help="emit a Lean certificate from exported JSON")
    args=parser.parse_args(); data=json.loads(args.input.read_text())
    if args.lean: args.output.write_text(lean_source(data));return
    if data["kind"]=="racah": out=export_recouple(data["input"])
    elif data["kind"]=="counter":
        r=g.Rat();r.parity=g.L(*data["parity"])
        for l,e in data["facts"]:r.fact(g.L(*l),e)
        out=export_counter(r)
    else: raise ValueError("unsupported kind")
    args.output.write_text(json.dumps(out,sort_keys=True,separators=(",",":"))+"\n")
if __name__=="__main__": main()
