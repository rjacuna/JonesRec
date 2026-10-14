(* Persistent trusted-package worker. Input expressions are constructed from integer wires. *)
package = Environment["MINCERT_QHYPER_PACKAGE"];
rpc = Environment["MINCERT_RPC_DIR"];
writeRecord[path_,value_] := (Export[path<>".tmp",value,"RawJSON","Compact"->True];RenameFile[path<>".tmp",path]);
source = Import[package, "Text"];
needle = "sol = (sol /. x -> q*x)/sol;";
If[!StringContainsQ[source, needle], Print["MINCERT:", ExportString[<|"status"->"unsupported_package", "reason"->"qHyper class hook not found"|>,"RawJSON","Compact"->True]]; Exit[2]];
(* Preserve the vendor bytes; bind this explicit source adaptation separately. *)
patched = StringReplace[source, needle -> "MinimalityCapture[Z*A/B, sol]; sol = (sol /. x -> q*x)/sol;"];
Global`MinimalityCapture[base_, basis_] := AppendTo[Global`captured, {base,basis}];
(* Unqualified call inside qHyper's private context resolves this public hook. *)
qHyper`Private`MinimalityCapture[base_, basis_] := Global`MinimalityCapture[base,basis];
patched = StringReplace[patched,"Z = Zlist[[ii]];" -> "Z = Zlist[[ii]]; If[!MinimalityAllowed[Z*A/B], Continue[]];"];
Global`MinimalityAllowed[a_] := Module[{value,checks},
 If[allowed===Null,Return[True]];
 value=Quiet[Check[Limit[Cancel[Together[a]],qHyper`q->1],$Failed]];
 If[value===$Failed || !FreeQ[value,Limit|Indeterminate|DirectedInfinity],Return[True]];
 checks=(Quiet[FullSimplify[value != #]]& /@ allowed);
 !And@@(TrueQ /@ checks)
];
qHyper`Private`MinimalityAllowed[a_] := Global`MinimalityAllowed[a];
(* A scalar Z(q) cannot alter the normalized Q-shape at q=1.
   Reject incompatible A/B pairs BEFORE constructing the polynomial system.
   Unknown normalization or algebraic coefficient tests conservatively survive. *)
patched = StringReplace[patched,"ac = Apply[Times, airr^(expa - at[[aa]])];" ->
 "ac = Apply[Times, airr^(expa - at[[aa]])]; If[!MinimalityABAllowed[A/B], Continue[]];"];
Global`MinimalityNonzeroRational[x_] := Module[{n,c},
 n=Numerator[Cancel[Together[x]]];
 If[!PolynomialQ[n,coordinate],Return[False]];
 c=CoefficientList[n,coordinate];
 And@@(IntegerQ[#] || Head[#]===Rational& /@ c) && AnyTrue[c,#!=0&]
];
Global`MinimalityABAllowed[a_] := Module[{v,n,d,shape,reject},
 pairs++;
 If[allowed===Null,Return[True]];
 v=Cancel[Together[a]];n=Numerator[v];d=Denominator[v];
 If[n===0 || !PolynomialQ[n,{qq,coordinate}] || !PolynomialQ[d,{qq,coordinate}],Return[True]];
 While[Expand[n /. qq->1]===0,n=Cancel[n/(qq-1)]];
 While[Expand[d /. qq->1]===0,d=Cancel[d/(qq-1)]];
 shape=Cancel[(n /. qq->1)/(d /. qq->1)];
 reject=And@@(Global`MinimalityNonzeroRational[D[Cancel[#/shape],coordinate]]& /@ allowed);
 If[TrueQ[reject],pruned++;False,True]
];
qHyper`Private`MinimalityABAllowed[a_] := Global`MinimalityABAllowed[a];
GetResult = Check[ToExpression[patched], $Failed];
If[GetResult === $Failed, Print["MINCERT:",ExportString[<|"status"->"package_load_failed"|>,"RawJSON","Compact"->True]]; Exit[2]];
qq = qHyper`q; coordinate = Global`Q;
readPoly[rows_] := Total[(#[[3]]/#[[4]]) qq^#[[1]] coordinate^#[[2]] & /@ rows];
readRat[a_] := readPoly[a["num"]]/readPoly[a["den"]];
writePoly[p_] := Map[Function[t, Join[First[t], {Numerator[Last[t]], Denominator[Last[t]]}]], CoefficientRules[Expand[p],{qq,coordinate}]];
writeRat[a_] := Module[{v=Cancel[Together[a]],n,d}, n=Numerator[v];d=Denominator[v];
 If[!PolynomialQ[n,{qq,coordinate}] || !PolynomialQ[d,{qq,coordinate}] ||
   !And@@(RationalQ[#] || IntegerQ[#]& /@ Join[Values[Association[CoefficientRules[n,{qq,coordinate}]]],Values[Association[CoefficientRules[d,{qq,coordinate}]]]]),Throw["nonrational_output"]];
 <|"num"->writePoly[n],"den"->writePoly[d]|>];
(* RationalQ is not a built-in predicate; make the allowed coefficient test explicit. *)
RationalQ[a_] := Head[a]===Rational;
writeRecord[FileNameJoin[{rpc,"ready.json"}],<|"status"->"ready","version"->$Version|>];
While[True,
 If[FileExistsQ[FileNameJoin[{rpc,"stop"}]],Break[]];
 requests=Sort[FileNames["request-*.json",rpc]];
 If[requests==={},Pause[0.05];Continue[]];
 requestPath=First[requests]; request=Import[requestPath,"RawJSON"];
 DeleteFile[requestPath];
 responsePath=FileNameJoin[{rpc,request["response"]}];
 captured={};printed={}; messages={};pairs=0;pruned=0;
 allowed=If[KeyExistsQ[request,"allowed"],readRat /@ request["allowed"],Null];
 response=Catch[Block[{$IterationLimit=Infinity,$RecursionLimit=4096},
   coeff=readRat /@ request["operator"];
   equation=Total[MapIndexed[#1 Global`yy[qq^(First[#2]-1)coordinate]&,coeff]]==0;
   result=Block[{Print=Function[Null,AppendTo[printed,ToString[HoldForm[##],InputForm]],HoldAll]},
     Check[qHyper`qHyper[equation,Global`yy[coordinate],qHyper`Solutions->If[Lookup[request,"mode","all"]==="one",1,All],qHyper`Quadratics->If[Lookup[request,"mode","all"]==="one",False,True],qHyper`Verbose->False],$Failed]];
   If[result===$Failed || !ListQ[result],Throw["qHyper_failed_or_unevaluated"]];
   classes=Map[Function[c,<|"base_ratio"->writeRat[c[[1]]],"basis"->(writeRat /@ c[[2]])|>],captured];
   ratios=writeRat /@ result;
   <|"status"->If[Lookup[request,"mode","all"]==="one","partial","complete"],"classes"->classes,"ratios"->ratios,"prints"->printed,"version"->$Version,"candidate_pairs"->pairs,"pruned_pairs"->pruned|>
 ]];
 If[!AssociationQ[response],response=<|"status"->"open","reason"->ToString[response],"prints"->printed|>];
 If[AnyTrue[printed,StringContainsQ[ToLowerCase[#],"warning"]&],response["status"]="open";response["reason"]="qHyper warned that solutions may be missing"];
 writeRecord[responsePath,response];
];
