import JonesRec.SkeinUV.ProductionTreeDecode
import JonesRec.SkeinUV.AffineSerialTransport

namespace JonesRec.SkeinUV

/-- The actual four slices read by the production fused norm. -/
structure FusionLayout (C : Type*) where
  first : C
  pre : List (C × C)
  blockFirst : C
  block : List (C × C)
  terminal : C
  suffix : List (C × C)

namespace FusionLayout
variable {C D : Type*}

def colors (s : FusionLayout C) : List C :=
  s.first::(s.pre.map Prod.fst ++ s.blockFirst::(s.block.map Prod.fst ++ s.suffix.map Prod.fst))
def state (s : FusionLayout C) : List C :=
  s.pre.map Prod.snd ++ s.block.map Prod.snd ++ s.terminal::s.suffix.map Prod.snd
def position (s : FusionLayout C) := s.pre.length+1
def size (s : FusionLayout C) := s.block.length+1

def map (f : C → D) (s : FusionLayout C) : FusionLayout D :=
  ⟨f s.first,s.pre.map (fun e => (f e.1,f e.2)),f s.blockFirst,
    s.block.map (fun e => (f e.1,f e.2)),f s.terminal,s.suffix.map (fun e => (f e.1,f e.2))⟩

@[simp] theorem map_colors (f : C → D) (s : FusionLayout C) : (s.map f).colors=s.colors.map f := by
  simp [map,colors,List.map_map,Function.comp_def]
@[simp] theorem map_state (f : C → D) (s : FusionLayout C) : (s.map f).state=s.state.map f := by
  simp [map,state,List.map_map,Function.comp_def]
@[simp] theorem map_position (f : C → D) (s : FusionLayout C) : (s.map f).position=s.position := by simp [map,position]
@[simp] theorem map_size (f : C → D) (s : FusionLayout C) : (s.map f).size=s.size := by simp [map,size]

private theorem zip_recover (xs ys : List C) (h : xs.length=ys.length) :
    (xs.zip ys).map Prod.fst=xs ∧ (xs.zip ys).map Prod.snd=ys := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys=[] := by simpa using h.symm
    subst ys
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨h1,h2⟩ := ih ys (by simpa using h)
      exact ⟨by simpa using congrArg (List.cons x) h1,by simpa using congrArg (List.cons y) h2⟩

private theorem split_exact (xs : List C) (n : ℕ) (h : n≤xs.length) :
    ∃ before after, xs=before++after ∧ before.length=n :=
  ⟨xs.take n,xs.drop n,(List.take_append_drop n xs).symm,by simp [Nat.min_eq_left h]⟩

/-- Every structurally accepted pair of tuples determines its full layout.
There is no supplied tree, partition certificate, or truncated zip. -/
theorem exists_of_lengths (colors state : List C) (p n : ℕ)
    (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length)
    (hl : state.length+1=colors.length) :
    ∃ s : FusionLayout C, s.colors=colors ∧ s.state=state ∧ s.position=p ∧ s.size=n := by
  cases colors with
  | nil => simp at hb; omega
  | cons first cs =>
    obtain ⟨pc,rest,hcs,hpc⟩ := split_exact cs (p-1) (by simp only [List.length_cons] at hb; omega)
    cases rest with
    | nil => simp [hcs,hpc] at hb; omega
    | cons b rest =>
      obtain ⟨bc,sc,hrest,hbc⟩ := split_exact rest (n-1) (by
        simp only [hcs,List.length_cons,List.length_append,hpc] at hb; omega)
      obtain ⟨ps,restS,hstate,hps⟩ := split_exact state (p-1) (by
        simp only [List.length_cons] at hl hb; omega)
      obtain ⟨bs,last,hrestS,hbs⟩ := split_exact restS (n-1) (by
        simp only [hstate,List.length_append,hps,List.length_cons] at hl hb; omega)
      cases last with
      | nil =>
        simp only [hstate,hrestS,List.length_append,hps,hbs,List.length_nil,List.length_cons] at hl hb
        omega
      | cons terminal ss =>
        have hslen : sc.length=ss.length := by
          simp only [hcs,hrest,hstate,hrestS,List.length_append,List.length_cons,hpc,hbc,hps,hbs] at hl
          omega
        obtain ⟨hpc',hps'⟩ := zip_recover pc ps (by omega)
        obtain ⟨hbc',hbs'⟩ := zip_recover bc bs (by omega)
        obtain ⟨hsc',hss'⟩ := zip_recover sc ss hslen
        let s : FusionLayout C := ⟨first,pc.zip ps,b,bc.zip bs,terminal,sc.zip ss⟩
        refine ⟨s,?_,?_,?_,?_⟩
        · simp only [s,FusionLayout.colors,hpc',hbc',hsc',hcs,hrest,List.append_assoc]
        · simp only [s,FusionLayout.state,hps',hbs',hss',hstate,hrestS,List.append_assoc]
        · simp only [s,position,List.length_zip,hpc,hps,Nat.min_self]
          omega
        · simp only [s,size,List.length_zip,hbc,hbs,Nat.min_self]
          omega

@[simp] theorem head_color (s : FusionLayout C) (z : C) : s.colors.headD z=s.first := rfl

@[simp] theorem prefix_colors (s : FusionLayout C) :
    (s.colors.drop 1).take (s.position-1)=s.pre.map Prod.fst := by
  simp [colors,position]
@[simp] theorem prefix_state (s : FusionLayout C) :
    s.state.take (s.position-1)=s.pre.map Prod.snd := by
  simp [state,position]
@[simp] theorem block_first (s : FusionLayout C) (z : C) :
    s.colors.getD s.position z=s.blockFirst := by
  simp [colors,position]
@[simp] theorem block_colors (s : FusionLayout C) :
    (s.colors.drop (s.position+1)).take (s.size-1)=s.block.map Prod.fst := by
  have hd : (s.pre.map Prod.fst).drop (s.pre.length+1)=[] :=
    List.drop_eq_nil_of_le (by simp)
  simp only [colors,position,size,Nat.add_sub_cancel,List.drop_succ_cons]
  rw [List.drop_append]
  simp [hd]
@[simp] theorem block_state (s : FusionLayout C) :
    (s.state.drop (s.position-1)).take (s.size-1)=s.block.map Prod.snd := by
  simp [state,position,size]
@[simp] theorem terminal_state (s : FusionLayout C) (z : C) :
    s.state.getD (s.position+s.size-2) z=s.terminal := by
  have he : s.position+s.size-2=s.pre.length+s.block.length := by simp only [position,size]; omega
  rw [he]
  simp [state]
@[simp] theorem suffix_colors (s : FusionLayout C) :
    s.colors.drop (s.position+s.size)=s.suffix.map Prod.fst := by
  have hi : s.position+s.size=s.pre.length+s.block.length+2 := by simp only [position,size]; omega
  rw [hi]
  have hd : (s.pre.map Prod.fst).drop (s.pre.length+s.block.length+1)=[] :=
    List.drop_eq_nil_of_le (by simp only [List.length_map]; omega)
  simp only [colors,List.drop_succ_cons]
  rw [List.drop_append]
  simp [hd,show s.pre.length+s.block.length+1-s.pre.length=s.block.length+1 by omega]
@[simp] theorem suffix_state (s : FusionLayout C) :
    s.state.drop (s.position+s.size-1)=s.suffix.map Prod.snd := by
  have hi : s.position+s.size-1=s.pre.length+s.block.length+1 := by simp only [position,size]; omega
  rw [hi]
  have hd : (s.pre.map Prod.snd).drop (s.pre.length+s.block.length+1)=[] :=
    List.drop_eq_nil_of_le (by simp only [List.length_map]; omega)
  have hb : (s.block.map Prod.snd).drop (s.block.length+1)=[] :=
    List.drop_eq_nil_of_le (by simp)
  simp only [state,List.drop_append,List.length_map]
  simp [hd,hb,show s.pre.length+s.block.length+1-s.pre.length=s.block.length+1 by omega]

theorem shape (s : FusionLayout C) :
    1 ≤ s.position ∧ 1 ≤ s.size ∧ s.position+s.size ≤ s.colors.length ∧ s.state.length+1=s.colors.length := by
  simp only [position,size,colors,state,List.length_cons,List.length_append,List.length_map]
  omega

def native (s : FusionLayout ℕ) : ProductionTree.FusedState :=
  ⟨s.first,s.pre,s.blockFirst,s.block,s.terminal,s.suffix⟩

@[simp] theorem native_colors (s : FusionLayout ℕ) : s.native.colors=s.colors := by simp [native,ProductionTree.FusedState.colors,colors,List.append_assoc]
@[simp] theorem native_state (s : FusionLayout ℕ) : s.native.channels=s.state := by simp [native,ProductionTree.FusedState.channels,state,List.append_assoc]
@[simp] theorem native_position (s : FusionLayout ℕ) : s.native.position=s.position := rfl
@[simp] theorem native_size (s : FusionLayout ℕ) : s.native.blockSize=s.size := rfl

theorem native_decode (s : FusionLayout ℕ) :
    ProductionTree.decode s.colors s.state s.position s.size=some s.native :=
  by simpa using s.native.decode_self

end FusionLayout
end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.FusionLayout.exists_of_lengths
