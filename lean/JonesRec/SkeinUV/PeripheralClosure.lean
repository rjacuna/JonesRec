import JonesRec.SkeinUV.PeripheralPolygonBinding
import JonesRec.SkeinUV.PeripheralTopology
import Mathlib.Topology.Order.DenselyOrdered

/-! The two joins and implicit closing edge of the production peripheral
polygon. The entire replacement path, not only its interior vertices, is
identified with the marked meridional patch. -/
namespace JonesRec.SkeinUV.SharedGeometry
open SlideClosure
noncomputable section

private theorem walk_range (v : ℕ → Point) (s n : ℕ) :
    walk (v s) ((List.range' (s+1) n).map v)=
      (List.range' s n).map (fun j => (v j,v (j+1))) := by
  induction n generalizing s with
  | zero => simp [walk]
  | succ n ih =>
    simp only [List.range'_succ,List.map_cons,walk]
    rw [show s+1+1=(s+1)+1 by omega,ih]

@[simp] theorem Peripheral.vertex_zero (p : Peripheral) (slope : ℤ) :
    p.vertex slope 0=(1+p.radius,1,p.bottom) := by
  simp [Peripheral.vertex,axis]

theorem Peripheral.vertex_end (p : Peripheral) (slope : ℤ)
    (hn : p.turns slope≠0) :
    p.vertex slope (4*(p.turns slope).natAbs)=(1+p.radius,1,p.top) := by
  have ha : (0:ℚ)<4*(p.turns slope).natAbs := by
    exact_mod_cast (show 0<4*(p.turns slope).natAbs by omega)
  unfold Peripheral.vertex
  have hm : (if 0≤p.turns slope then ((4*(p.turns slope).natAbs:ℕ):ℤ)
    else -((4*(p.turns slope).natAbs:ℕ):ℤ))%4=0 := by split_ifs <;> omega
  simp only [axis,hm,ite_true]
  push_cast
  rw [div_self (ne_of_gt ha)]
  simp

private theorem interior_endpoint (p : Peripheral) (slope : ℤ)
    (hn : p.turns slope≠0) :
    p.helix slope++[p.vertex slope (4*(p.turns slope).natAbs)]=
      (List.range' 1 (4*(p.turns slope).natAbs)).map (p.vertex slope) := by
  have hp : 0<4*(p.turns slope).natAbs := by omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  unfold Peripheral.helix
  rw [hm,List.range_succ_eq_map]
  simp only [List.drop_succ_cons,List.drop_zero]
  rw [List.range'_1_concat,List.map_append]
  simp [List.range'_eq_map_range,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_comm]

/-- Every actual edge: unchanged boundary edges followed by all helix
quarters, including bottom-to-first and last-to-top. -/
theorem Peripheral.closed_edges (p : Peripheral) (slope : ℤ)
    (hn : p.turns slope≠0) (middle : List Point)
    (hb : p.boundary=(1+p.radius,1,p.top)::middle++[(1+p.radius,1,p.bottom)]) :
    cycle (p.polygon slope)=
      walk (1+p.radius,1,p.top) (middle++[(1+p.radius,1,p.bottom)])++
      (List.range (4*(p.turns slope).natAbs)).map
        (fun j => (p.vertex slope j,p.vertex slope (j+1))) := by
  unfold Peripheral.polygon
  rw [hb]
  simp only [List.cons_append,List.append_assoc,cycle]
  rw [walk_split]
  rw [←p.vertex_end slope hn,interior_endpoint p slope hn,
    ←p.vertex_zero slope,List.nil_append]
  rw [walk_range]
  simp [List.range'_eq_map_range]

/-- Extend the existing half-open segment theorem to both endpoints. This
includes the final closed-curve seam even when the patch ends at theta=1. -/
theorem source_on_closed_helix (p : Peripheral) (d : PeripheralIdentification.Data)
    (chart : d.Chart) (initial : d.initialLinking=p.initialLinking)
    (radius : d.radius=(p.radius:ℝ)) (bottom : d.bottom=(p.bottom:ℝ))
    (top : d.top=(p.top:ℝ)) (slope : ℤ) (hne : p.turns slope≠0)
    (j : ℕ) (hj : j<PeripheralHelix.edges (p.turns slope))
    (u : ℝ) (hu : 0≤u ∧ u≤1) :
    d.source slope
      ((d.patch.lo+(((j:ℝ)+u)/(PeripheralHelix.edges (p.turns slope):ℝ))*
        (d.patch.hi-d.patch.lo):ℝ):PeripheralTorus.Circle)=
      interpolate (p.vertex slope j) (p.vertex slope (j+1)) u := by
  let f : ℝ → PeripheralIdentification.Space := fun u => d.source slope
    ((d.patch.lo+(((j:ℝ)+u)/(PeripheralHelix.edges (p.turns slope):ℝ))*
      (d.patch.hi-d.patch.lo):ℝ):PeripheralTorus.Circle)
  let g : ℝ → PeripheralIdentification.Space :=
    interpolate (p.vertex slope j) (p.vertex slope (j+1))
  have hd : Continuous (d.source slope) := by
    have he : d.source slope=fun θ => chart.map
        (PeripheralHelix.curve d.patch d.initialLinking slope θ) :=
      funext (d.source_eq_chart chart slope)
    rw [he]
    fun_prop
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp only [g]; unfold interpolate; fun_prop
  have hc : IsClosed {u | f u=g u} := isClosed_eq hf hg
  have hs : Set.Ico (0:ℝ) 1 ⊆ {u | f u=g u} := by
    intro t ht
    exact source_on_helix p d chart initial radius bottom top slope hne j hj t ht
  have h := hc.closure_subset_iff.mpr hs
  exact h (by rw [closure_Ico (by norm_num : (0:ℝ)≠1)]; exact hu)

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.Peripheral.closed_edges
#print axioms JonesRec.SkeinUV.SharedGeometry.source_on_closed_helix
