Get["/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_direct_symbolic.wl"];
Get["/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_direct_shift_normalization.wl"];
$HistoryLength=0;
checks=Table[
  Cancel[colorRatioFormal[v,nn,{k1,k2,k3},r]/
    (colorRatioFormal[v,nn,{k1,k2,k3},r-1] *
     colorRatioFormal[v,v^(r-1) nn,{k1,k2,k3},1])-1]===0,
  {r,1,13}];
Print[ExportString[<|"zeroShift"->SameQ[colorRatioFormal[v,nn,{k1,k2,k3},0],1],
  "allThirteenCompositionIdentities"->And@@checks,
  "reorderedSourceLeaves"->LeafCount[sourceReordered[v,s]],
  "shellLeaves"->LeafCount[colorShell[v,s,13,2]],"annihilationProved"->False|>,"RawJSON"]];
If[!(And@@checks),Exit[3]];
