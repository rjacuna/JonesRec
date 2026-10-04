(* User requested unbounded wall time. Memory safety remains enforced by aj/memory_guard.py. *)
Get["/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_direct_symbolic.wl"];
Get["/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_direct_shift_normalization.wl"];
Get["/Users/drakezhard/Projects/JonesRec/out/qholo/811_direct_symbolic/factored_coefficients.wl"];
$HistoryLength=0;
(* Equivalent factorial product with base v^-2 in (0,1) on v>1. *)
qFactorial[v_,t_] := v^(t(t-1)/2) QPochhammer[v^(-2),v^(-2),t]/(1-v^(-2))^t;
Print[ExportString[<|"phase"->"normalized_unbounded_input_loaded"|>,"RawJSON"]];
target = Module[{j1,j2,j3,j4,k1,k2,k3,interior,boundary},
  interior=Inactive[Sum][sourceTerm[v,s,{k1,k2,k3},{j1,j2,j3,j4}] *
    Total[Table[factoredCoefficient[r,qq,xx] colorRatio[v,s,{k1,k2,k3},r],{r,0,13}]],
    {j1,0,s},{j2,0,s},{j3,0,s},{j4,0,s},
    {k1,0,Min[j1,j2]},{k2,0,Min[j2,j3]},{k3,0,Min[j3,j4]}];
  boundary=Total[Table[factoredCoefficient[r,qq,xx] *
    Total[Table[colorShell[v,s,r,f],{f,1,4}]],{r,1,13}]];
  interior+boundary];
Print[ExportString[<|"phase"->"normalized_unbounded_target_assembled","leaves"->LeafCount[target]|>,"RawJSON"]];
answer=FullSimplify[
  Activate[target/.{qq->v^(-2),xx->v^(-2s)},Sum],
  Assumptions->Element[s,Integers] && s>=0 && v>1,
  TimeConstraint->Infinity];
Print[ExportString[<|"phase"->"normalized_unbounded_reduction_finished",
  "zero"->SameQ[answer,0],"timed_out"->SameQ[answer,$Aborted],
  "leaves"->LeafCount[answer]|>,"RawJSON"]];
If[SameQ[answer,0],Put[answer,"/Users/drakezhard/Projects/JonesRec/out/qholo/811_direct_symbolic/normalized_unbounded_zero.wl"]];
Put[answer,"/Users/drakezhard/Projects/JonesRec/out/qholo/811_direct_symbolic/normalized_unbounded_result.wl"];
Exit[If[SameQ[answer,0],0,3]];
