import JonesRec.SkeinUV.ProducerFusion

namespace JonesRec.SkeinUV.Producer
noncomputable section
set_option maxHeartbeats 800000
variable {C K : Type*} [DecidableEq C] [Field K]

/-- The sparse intersection sum, bilinear in the two dictionaries. -/
def diagonal (w : List C → K) : (List C →₀ K) →ₗ[K] (List C →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun a => Finsupp.linearCombination K
    (fun b => if a=b then w a else 0))

@[simp] theorem diagonal_single (w : List C → K) (a b : List C) (x y : K) :
    diagonal w (Finsupp.single a x) (Finsupp.single b y)=
      if a=b then x*y*w a else 0 := by
  simp [diagonal,Finsupp.linearCombination_single]
  split <;> simp_all [mul_assoc,mul_comm,mul_left_comm]

theorem moment_dictionary (g : Geometry C) (s : Scalars C K) (colors : List C)
    (p n : ℕ) (left right : Paths C K) (framing : ℤ) (power : ℕ) :
    moment g s colors p n left right framing power=
      diagonal (fun state => s.norm colors state p n *
        s.eigen (blockChannel g colors state p n)^power * s.frame framing)
        (Frontier.collect left) (Frontier.collect right) := by
  induction left with
  | nil => simp [moment]
  | cons l ls il =>
    simp only [moment,List.flatMap_cons,List.sum_append,Frontier.collect_cons,map_add,
      LinearMap.add_apply] at *
    rw [il]
    congr 1
    clear il
    induction right with
    | nil => simp
    | cons r rs ir =>
      simp only [List.map_cons,List.sum_cons,Frontier.collect_cons,map_add,diagonal_single]
      rw [ir]
      congr 1
      split <;> simp_all [mul_assoc]

/-- Native sparse reference: accepted serial programs, complete grouped block
fusion, then the diagonal norm/encircling pairing. -/
def nativeColumns (A : K) (a root : ℕ) {initial colors : List ℕ}
    {left right : List Morse.Event}
    (lp : Morse.Program initial left colors) (rp : Morse.Program initial right colors)
    (p n : ℕ) (framing : ℤ) (count : ℕ) : List K :=
  let s := nativeScalars A a root
  let lf := FuseLocal.fuseLocal 0 colors p n nativeGeometry.candidates s.recouple
    (Serial.run A lp (Finsupp.single [root] 1))
  let rf := FuseLocal.fuseLocal 0 colors p n nativeGeometry.candidates s.recouple
    (Serial.run A rp (Finsupp.single [root] 1))
  (List.range count).map fun power =>
    diagonal (fun state => s.norm colors state p n *
      s.eigen (blockChannel nativeGeometry colors state p n)^power * s.frame framing) lf rf

/-- Uniform in the accepted diagram and the number of moments. The theorem
accounts for zero removal and repeated destination keys through `collect`. -/
theorem columns_native (A : K) (a root : ℕ) {initial colors : List ℕ}
    {left right : List Morse.Event}
    (lp : Morse.Program initial left colors) (rp : Morse.Program initial right colors)
    (p n : ℕ) (framing : ℤ) (count : ℕ)
    (hb : ((colors.drop p).take n).length=n) :
    columns nativeGeometry (nativeScalars A a root) initial left right root p n framing count=
      nativeColumns A a root lp rp p n framing count := by
  have hl := serial_native A a root lp [([root],1)]
  have hr := serial_native A a root rp [([root],1)]
  unfold columns nativeColumns
  simp only [hl.1,hr.1]
  apply List.map_congr_left
  intro power hp
  rw [moment_dictionary,fuse_collect _ _ _ _ _ _ hb,fuse_collect _ _ _ _ _ _ hb]
  simp only [hl.2,hr.2,Frontier.collect_cons,Frontier.collect_nil,add_zero]
  rfl

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.moment_dictionary
