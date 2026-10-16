(* Native FiniteFlow evaluated linear solver; no symbolic linear solve. *)
args = Rest[$ScriptCommandLine];
If[Length[args] != 5, Print["usage: input.wl result.txt deps install journal-directory"]; Exit[2]];
{inputfile, outputfile, deps, install, journal} = args;
AppendTo[$Path, FileNameJoin[{deps,"finiteflow","mathlink"}]];
AppendTo[$LibraryPath, FileNameJoin[{install,"mathlink"}]];
Needs["FiniteFlow`"];
If[!TrueQ[NameQ["FiniteFlow`FFNewGraph"]], Print["FiniteFlow unavailable"]; Exit[3]];
data = Get[inputfile];
{vars, mat} = data;
order = Length[First[mat]]-1;
unknowns = Array[coefficient,order];
start = AbsoluteTime[];
FFNewGraph[orbitgraph,input,vars];
created = FFAlgDenseSolver[orbitgraph,solver,{input},vars,
  (#.Append[unknowns,-1]==0)&/@mat,unknowns];
If[created===$Failed, Print["solver registration failed"]; Exit[4]];
FFGraphOutput[orbitgraph,solver];
learned = FFDenseSolverLearn[orbitgraph,unknowns];
Print["NATIVE_LEARNED ",InputForm[learned]];
If[!ListQ[learned] || ("IndepVars"/.learned)!={}, Print["nonunique or failed normalized solve"]; Exit[5]];
FFAlgEvalCount[orbitgraph,counter,{solver}];
FFGraphOutput[orbitgraph,counter];
degreeResult = FFAllDegrees[orbitgraph,1];
If[degreeResult===$Failed, Print["degree discovery failed"]; Exit[6]];
FFDumpDegrees[orbitgraph,FileNameJoin[{journal,"degrees.json"}]];
Print["NATIVE_DEGREES_COMPLETED probes=",FFEvalCountGet[orbitgraph,counter]];
(* Same staged reconstruction as upstream FFReconstructFunction, preserving
   an immutable cache snapshot for every completed prime cohort. *)
np = 1;
While[True,
  FFSample[orbitgraph,1,"MaxPrimes"->np];
  FFDumpEvaluations[orbitgraph,FileNameJoin[{journal,"evaluations-"<>ToString[np]<>".json"}]];
  Print["NATIVE_SAMPLES_COMPLETED primes=",np," probes=",FFEvalCountGet[orbitgraph,counter]];
  result = FFReconstructFromCurrentEvaluations[orbitgraph,vars,1,"MaxPrimes"->np];
  If[ListQ[result],Break[]];
  If[result=!=FFMissingPrimes, Print["reconstruction failed: ",InputForm[result]]; Exit[6]];
  np++;
];
If[!ListQ[result], Print["reconstruction failed: ",InputForm[result]]; Exit[6]];
(* The native solver omits learned zero variables from its output vector. *)
result = unknowns /. FFDenseSolverSol[result,learned];
If[Length[result]!=order || !FreeQ[result,coefficient], Print["solution mapping failed"]; Exit[7]];
stream = OpenAppend[outputfile];
Scan[(WriteString[stream,ToString[#,InputForm,PageWidth->Infinity],"\n"])&,Append[result,1]];
Close[stream];
Print["NATIVE_COMPLETED probes=",FFEvalCountGet[orbitgraph,counter]," wall=",AbsoluteTime[]-start];
Exit[0];
