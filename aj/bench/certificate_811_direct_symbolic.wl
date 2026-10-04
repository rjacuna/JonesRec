(* Exact characteristic-zero input for the direct forward-identity proof.
   No annihilation is assumed. Loading this file defines held finite sums;
   it does not launch FullSimplify or generate a Lean proof. Run any active
   CAS computation through aj/memory_guard.py, one process at a time. *)
ClearAll[qInteger, qFactorial, edgeWeight, oneChannel, twoChannel,
  sourceExpression, aCoefficient, forwardRhs, forwardEquation, residual];

qInteger[v_, t_] := (v^t - v^(-t))/(v - v^(-1));
(* Product of qInteger[v,j], j=1..t, for nonnegative integer t. *)
qFactorial[v_, t_] :=
  v^(-t (t-1)/2) QPochhammer[v^2, v^2, t]/(1-v^2)^t;
edgeWeight[v_, s_, k_] :=
  (-1)^k qFactorial[v,s-k]/(qFactorial[v,k]^2 qFactorial[v,s+k+1]);

oneChannel[v_, s_, k_, alpha_] := Module[{j},
  Inactive[Sum][(-1)^(alpha j) v^(alpha j (j+1))
    qFactorial[v,j+k]/qFactorial[v,j-k] qInteger[v,2j+1], {j,k,s}]];
twoChannel[v_, s_, k_, l_, alpha_] := Module[{j},
  Inactive[Sum][(-1)^(alpha j) v^(alpha j (j+1))
    qFactorial[v,j+k] qFactorial[v,j+l]/
      (qFactorial[v,j-k] qFactorial[v,j-l]) qInteger[v,2j+1],
    {j,Max[k,l],s}]];

(* This is ChannelNetwork811.channelSource, with F(s)=J(s+1), v=A^2.
   Lower channel bounds implement the proved reciprocal-factorial support. *)
sourceExpression[v_, s_] := Module[{k1,k2,k3},
  v^(-2s(s+2))/qInteger[v,s+1] * Inactive[Sum][
    edgeWeight[v,s,k1] edgeWeight[v,s,k2] edgeWeight[v,s,k3]
      oneChannel[v,s,k1,2] twoChannel[v,s,k1,k2,-1]
      twoChannel[v,s,k2,k3,2] oneChannel[v,s,k3,-3],
    {k1,0,s},{k2,0,s},{k3,0,s}]];

jonesRecRoot = DirectoryName[DirectoryName[DirectoryName[$InputFileName]]];
rawOperatorPath = FileNameJoin[{jonesRecRoot,"out","qholo","8_11_ahat.json"}];
rawOperatorData = Import[rawOperatorPath,"RawJSON"];
operatorRows = GroupBy[rawOperatorData["coefficients"], First];
If[Sort[Keys[operatorRows]] =!= Range[0,13], Abort[]];
(* Rows are [E exponent, stored Q exponent, q exponent, integer coefficient].
   The stored coordinate already acts on F(s); no J-index shift is applied. *)
aCoefficient[r_Integer, base_, shift_] := Total[Map[
  Function[row,row[[4]] base^row[[3]] shift^row[[2]]], operatorRows[r]]];

forwardRhs[v_, nn_] := -Total[Table[
  aCoefficient[r,v^(-2),v^(-2(nn-13))] sourceExpression[v,nn-13+r],
  {r,0,12}]]/aCoefficient[13,v^(-2),v^(-2(nn-13))];
forwardEquation[v_, nn_] := sourceExpression[v,nn] == forwardRhs[v,nn];
residual[v_, s_] := Total[Table[
  aCoefficient[r,v^(-2),v^(-2s)] sourceExpression[v,s+r], {r,0,13}]];

(* Desired theorem: forwardEquation[v,nn] for every integer nn>=13.
   The leading coefficient is nonzero by the exact envelope proof in
   certificate_811_forward_identity.py. That proof does not prove this equation.
   A successful CAS reduction still needs an inspectable sum-identity derivation.
   Keep this expression held until a particular mathematical reduction is chosen. *)
