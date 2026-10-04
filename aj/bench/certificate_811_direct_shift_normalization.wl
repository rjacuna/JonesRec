(* Exact color-shift normalization, derived from quantum factorial products.
   These definitions do not assert that the final residual is zero. *)
ClearAll[colorRatioFormal, colorRatio, vertexTerm, sourceTerm, sourceReordered,
  commonInterior, colorShell];

(* N=v^s, Ks={v^k1,v^k2,v^k3}; r is a nonnegative integer. *)
colorRatioFormal[v_, nPower_, kPowers_List, r_Integer] /; r>=0 :=
  v^(-2r(r+2)) nPower^(-4r) *
    (v nPower-1/(v nPower))/(v^(r+1) nPower-1/(v^(r+1) nPower)) *
    Times@@Flatten[Table[
      (v^t nPower/kPowers[[a]]-kPowers[[a]]/(v^t nPower))/
      (v^(t+1) nPower kPowers[[a]]-1/(v^(t+1) nPower kPowers[[a]])),
      {a,1,3},{t,1,r}]];
colorRatio[v_, s_, ks_List, r_Integer] :=
  colorRatioFormal[v,v^s,v^ks,r];

vertexTerm[v_, j_, adjacent_List, alpha_] :=
  (-1)^(alpha j) v^(alpha j(j+1)) qInteger[v,2j+1] *
    Times@@(qFactorial[v,j+#]/qFactorial[v,j-#]& /@ adjacent);
sourceTerm[v_, s_, ks_List, js_List] :=
  v^(-2s(s+2))/qInteger[v,s+1] * Times@@(edgeWeight[v,s,#]& /@ ks) *
    vertexTerm[v,js[[1]],{ks[[1]]},2] *
    vertexTerm[v,js[[2]],{ks[[1]],ks[[2]]},-1] *
    vertexTerm[v,js[[3]],{ks[[2]],ks[[3]]},2] *
    vertexTerm[v,js[[4]],{ks[[3]]},-3];

sourceReordered[v_, s_] := Module[{j1,j2,j3,j4,k1,k2,k3},
  Inactive[Sum][sourceTerm[v,s,{k1,k2,k3},{j1,j2,j3,j4}],
    {j1,0,s},{j2,0,s},{j3,0,s},{j4,0,s},
    {k1,0,Min[j1,j2]},{k2,0,Min[j2,j3]},{k3,0,Min[j3,j4]}]];
commonInterior[v_, s_, r_Integer] := Module[{j1,j2,j3,j4,k1,k2,k3},
  Inactive[Sum][sourceTerm[v,s,{k1,k2,k3},{j1,j2,j3,j4}] *
    colorRatio[v,s,{k1,k2,k3},r],
    {j1,0,s},{j2,0,s},{j3,0,s},{j4,0,s},
    {k1,0,Min[j1,j2]},{k2,0,Min[j2,j3]},{k3,0,Min[j3,j4]}]];

(* Partition the extra domain by its first vertex label exceeding s.
   Previous labels <=s; later labels <=s+r. These four shells are disjoint. *)
colorShell[v_, s_, r_Integer, face_Integer] /; 1<=face<=4 :=
  Module[{js=Array[Unique["j"]&,4], k1,k2,k3, iters},
    iters=Table[{js[[i]],If[i==face,s+1,0],If[i<face,s,s+r]}, {i,1,4}];
    With[{body=sourceTerm[v,s+r,{k1,k2,k3},js], ranges=iters},
      Apply[Inactive[Sum],Join[{body},ranges,
        {{k1,0,Min[js[[1]],js[[2]]]},{k2,0,Min[js[[2]],js[[3]]]},
         {k3,0,Min[js[[3]],js[[4]]]}}]]]];

(* Proven by product cancellation and a disjoint finite-domain partition:
   sourceExpression[v,s+r] = commonInterior[v,s,r] +
                              Total[Table[colorShell[v,s,r,f],{f,1,4}]].
   This is a decomposition of the desired residual, not an Ann certificate. *)
