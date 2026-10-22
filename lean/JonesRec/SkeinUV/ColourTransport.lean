import JonesRec.SkeinUV.ProducerFusion

namespace JonesRec.SkeinUV.Producer
open FuseLocal
noncomputable section
variable {C D K : Type*} [DecidableEq C] [DecidableEq D] [Field K]

def liftScalars (f : C → D) (s : Scalars D K) : Scalars C K where
  recouple a b i c d j := s.recouple (f a) (f b) (f i) (f c) (f d) (f j)
  twist a b c sign := s.twist (f a) (f b) (f c) sign
  delta a := s.delta (f a)
  norm colors state p n := s.norm (colors.map f) (state.map f) p n
  eigen a := s.eigen (f a)
  frame n := s.frame n

def colourPaths (f : C → D) (paths : Paths C K) : Paths D K :=
  paths.map fun row => (row.1.map f,row.2)

theorem rows_cup_deeper (g : Geometry C) (s : Scalars C K)
    (a c i : C) (cs ns : List C) (p : ℕ) :
    serialRows g s (a::c::cs) (i::ns) (.cup (p+2))=
      (serialRows g s (i::cs) ns (.cup (p+1))).map (fun row => (i::row.1,row.2)) := by
  cases p <;> simp [serialRows,List.map_map,Function.comp_def,Nat.add_assoc]

theorem rows_cap_deeper (g : Geometry C) (s : Scalars C K)
    (a c i : C) (cs ns : List C) (p : ℕ) :
    serialRows g s (a::c::cs) (i::ns) (.cap (p+2))=
      (serialRows g s (i::cs) ns (.cap (p+1))).map (fun row => (i::row.1,row.2)) := by
  cases p <;> simp [serialRows,Nat.add_assoc]
  all_goals split_ifs <;> simp

theorem rows_crossing_deeper (g : Geometry C) (s : Scalars C K)
    (a c i : C) (cs ns : List C) (k : ℕ) (sign : Bool) :
    serialRows g s (a::c::cs) (i::ns) (.crossing (k+3) sign)=
      (serialRows g s (i::cs) ns (.crossing (k+2) sign)).map (fun row => (i::row.1,row.2)) := by
  cases k <;> simp [serialRows,replace,List.map_map,Function.comp_def,Nat.add_assoc]

/-- Only the two candidate calls actually reached by this crossing need to
be matched. There is no global injectivity or infinite scalar-table premise. -/
theorem crossing_two_transport (g : Geometry C) (h : Geometry D) (f : C → D)
    (t : Scalars D K) (a b c i j : C) (cs ns : List C) (sign : Bool)
    (hin : ((g.candidates b c a j).map f).Perm (h.candidates (f b) (f c) (f a) (f j)))
    (hout : ((g.candidates a c b j).map f).Perm (h.candidates (f a) (f c) (f b) (f j))) :
    (colourPaths f (serialRows g (liftScalars f t) (a::b::c::cs) (i::j::ns) (.crossing 2 sign))).Perm
      (serialRows h t ((a::b::c::cs).map f) ((i::j::ns).map f) (.crossing 2 sign)) := by
  simp only [serialRows,show (2:ℕ)≠1 by decide,if_false,show ¬(3:ℕ)≤2 by decide,
    List.headD_cons,show (2:ℕ)-1=1 by rfl,show (2:ℕ)-2=0 by rfl,
    List.getD_cons_zero,List.getD_cons_succ,colourPaths,List.map_map,Function.comp_def,
    liftScalars,replace,List.take_zero,List.drop_succ_cons,List.drop_zero,List.nil_append,
    List.map_cons]
  have hs (e : D) :
      ((g.candidates b c a j).map (fun k =>
        t.recouple (f a) (f b) (f i) (f c) (f j) (f k) * t.twist (f b) (f c) (f k) sign *
          t.recouple (f c) (f b) (f k) (f j) (f a) e)).sum =
      ((h.candidates (f b) (f c) (f a) (f j)).map (fun k =>
        t.recouple (f a) (f b) (f i) (f c) (f j) k * t.twist (f b) (f c) k sign *
          t.recouple (f c) (f b) k (f j) (f a) e)).sum := by
    simpa only [List.map_map,Function.comp_def] using
      (hin.map (fun k => t.recouple (f a) (f b) (f i) (f c) (f j) k *
        t.twist (f b) (f c) k sign * t.recouple (f c) (f b) k (f j) (f a) e)).sum_eq
  simp_rw [hs]
  simpa only [List.map_map,Function.comp_def] using
    hout.map (fun e => (e::f j::ns.map f,
      ((h.candidates (f b) (f c) (f a) (f j)).map (fun k =>
        t.recouple (f a) (f b) (f i) (f c) (f j) k * t.twist (f b) (f c) k sign *
          t.recouple (f c) (f b) k (f j) (f a) e)).sum))


theorem nextColors_colour (g : Geometry C) (h : Geometry D) (f : C → D)
    (hz : f g.zero=h.zero) (ho : f g.one=h.one) (colors : List C) (e : Morse.Event) :
    (nextColors g colors e).map f=nextColors h (colors.map f) e := by
  cases e <;> simp [nextColors,← hz,← ho]

theorem expand_permutation (kernel : List C → Paths C K) {xs ys : Paths C K}
    (hp : xs.Perm ys) : (expand kernel xs).Perm (expand kernel ys) :=
  hp.flatMap_right _

theorem serial_permutation (g : Geometry C) (s : Scalars C K) (colors : List C)
    (events : List Morse.Event) {xs ys : Paths C K} (hp : xs.Perm ys) :
    (serial g s colors events xs).1=(serial g s colors events ys).1 ∧
      (serial g s colors events xs).2.Perm (serial g s colors events ys).2 := by
  induction events generalizing colors xs ys with
  | nil => exact ⟨rfl,hp⟩
  | cons e es ih =>
    exact ih _ (expand_permutation _ hp)

theorem expand_colour (f : C → D) (source : List C → Paths C K)
    (target : List D → Paths D K) (paths : Paths C K)
    (h : ∀ row∈paths, (colourPaths f (source row.1)).Perm (target (row.1.map f))) :
    (colourPaths f (expand source paths)).Perm (expand target (colourPaths f paths)) := by
  simp only [colourPaths,expand,List.map_flatMap,List.flatMap_map,Function.comp_def]
  apply List.Perm.flatMap_left paths
  intro row hr
  have hh := (h row hr).map (fun dest => (dest.1,row.2*dest.2))
  simpa [colourPaths,List.map_map,Function.comp_def] using hh

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.crossing_two_transport
