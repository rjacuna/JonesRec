Get["/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_direct_symbolic.wl"];
$HistoryLength=0;
report[x_] := (Print[ExportString[x,"RawJSON"]]; Flush[ $Output ];);
report[<|"phase"->"operator_and_source_loaded","seconds"->AbsoluteTime[]|>];
(* Keep the source sums inactive while the exact Laurent coefficients are
   assembled; q and Q are independent here. No root-of-unity specialization. *)
target = TimeConstrained[
  Total[Table[aCoefficient[r,qq,xx] sourceExpression[v,s+r],{r,0,13}]],
  90, $Aborted];
If[target===$Aborted,report[<|"phase"->"target_assembly_timeout"|>];Exit[2]];
report[<|"phase"->"exact_target_assembled","leaves"->LeafCount[target]|>];
(* q=v^-2, Q=q^s; s is a natural number. v>1 avoids branch ambiguities.
   A derivation valid on this open real domain suffices for rational functions
   at every fixed natural s, but that derivation must actually be obtained. *)
answer = TimeConstrained[
  FullSimplify[Activate[target /. {qq->v^(-2),xx->v^(-2s)},Sum],
    Assumptions -> Element[s,Integers] && s>=0 && v>1,
    TimeConstraint->{1,45}], 180, $Aborted];
report[<|"phase"->"symbolic_sum_reduction_finished","zero"->SameQ[answer,0],
  "timed_out"->SameQ[answer,$Aborted],"leaves"->LeafCount[answer]|>];
If[SameQ[answer,0],Put[answer,"/Users/drakezhard/Projects/JonesRec/out/qholo/811_direct_symbolic/direct_zero.wl"],
  If[answer=!=$Aborted,Put[answer,"/Users/drakezhard/Projects/JonesRec/out/qholo/811_direct_symbolic/direct_unreduced.wl"]]];
Exit[If[SameQ[answer,0],0,3]];
