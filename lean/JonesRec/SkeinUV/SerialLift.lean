import JonesRec.SkeinUV.SerialTuple
import JonesRec.TL.KLPlat

/-! Native maps pass through every untouched serial suffix vertex. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

namespace Spine

def liftMap {N M : ℕ} (f : T.Hom N M) : (edges : List (ℕ × ℕ)) →
    T.Hom (FusionSequence.Spine.widthAfter N (edges.map Prod.fst))
      (FusionSequence.Spine.widthAfter M (edges.map Prod.fst))
  | [] => f
  | (c,_)::rest => liftMap (T.wrn c f) rest

theorem context_naturality {N M y : ℕ} (f : T.Hom N M) (v : T.Hom y N)
    (edges : List (ℕ × ℕ)) :
    T.comp (liftMap T f edges) ((ofEdges y N edges).context T v) =
      (ofEdges y M edges).context T (T.comp f v) := by
  induction edges generalizing N M y with
  | nil => rfl
  | cons edge rest ih =>
    change T.comp (liftMap T (T.wrn edge.1 f) rest)
      ((ofEdges edge.2 (N+edge.1) rest).context T
        (T.comp (T.wrn edge.1 v) (T.Vg y edge.1 edge.2))) = _
    rw [ih,← T.comp_assoc,← T.wrn_comp]
    rfl

theorem lift_crossing {N : ℕ} (B : K) (p a b : ℕ) (h : p+a+b ≤ N)
    (edges : List (ℕ × ℕ)) :
    liftMap T (T.Xab B N p a b) edges =
      T.Xab B (FusionSequence.Spine.widthAfter N (edges.map Prod.fst)) p a b := by
  induction edges generalizing N with
  | nil => rfl
  | cons edge rest ih =>
    change liftMap T (T.wrn edge.1 (T.Xab B N p a b)) rest = _
    rw [T.wrn_Xab _ _ _ _ _ h,ih (by omega)]
    rfl

end Spine
end
end JonesRec.SkeinUV.Serial

namespace JonesRec.SkeinUV.Serial.Spine
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem context_cast {N M y : ℕ} (h : N=M) (v : T.Hom y N) (edges : List (ℕ × ℕ)) :
    (ofEdges y M edges).context T (T.comp (T.eqH h) v) =
      T.comp (T.eqH (congrArg (fun n => FusionSequence.Spine.widthAfter n (edges.map Prod.fst)) h))
        ((ofEdges y N edges).context T v) := by
  subst M
  simp only [T.eqH_self,T.id_comp]

theorem postcast_heq {N M y : ℕ} (h : N=M) (v : T.Hom y N) : HEq (T.comp (T.eqH h) v) v := by
  subst M
  simp only [T.eqH_self,T.id_comp]
  rfl

end
end JonesRec.SkeinUV.Serial.Spine

namespace JonesRec.SkeinUV.Serial.Spine
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem widthAfter_add (N k : ℕ) (es : List (ℕ × ℕ)) :
    FusionSequence.Spine.widthAfter (N+k) (es.map Prod.fst) =
      FusionSequence.Spine.widthAfter N (es.map Prod.fst)+k := by
  induction es generalizing N with
  | nil => rfl
  | cons e es ih =>
    change FusionSequence.Spine.widthAfter (N+k+e.1) (es.map Prod.fst) =
      FusionSequence.Spine.widthAfter (N+e.1) (es.map Prod.fst)+k
    rw [show N+k+e.1=N+e.1+k by omega,ih]

theorem lift_comp {N M L : ℕ} (f : T.Hom M L) (g : T.Hom N M) (es : List (ℕ × ℕ)) :
    liftMap T (T.comp f g) es = T.comp (liftMap T f es) (liftMap T g es) := by
  induction es generalizing N M L with
  | nil => rfl
  | cons e es ih =>
    change liftMap T (T.wrn e.1 (T.comp f g)) es = _
    rw [T.wrn_comp,ih]
    rfl

theorem lift_eqH {N M : ℕ} (h : N=M) (es : List (ℕ × ℕ)) :
    liftMap T (T.eqH h) es =
      T.eqH (congrArg (fun n => FusionSequence.Spine.widthAfter n (es.map Prod.fst)) h) := by
  subst M
  induction es generalizing N with
  | nil => rfl
  | cons e es ih =>
    change liftMap T (T.wrn e.1 (T.eqH rfl)) es = _
    rw [T.eqH_self,T.wrn_id,← T.eqH_self rfl,ih]
    rfl

theorem lift_cup (N p : ℕ) (hp : p ≤ N) (es : List (ℕ × ℕ)) :
    liftMap T (T.cup N p) es = T.comp (T.eqH (widthAfter_add N 2 es).symm)
      (T.cup (FusionSequence.Spine.widthAfter N (es.map Prod.fst)) p) := by
  induction es generalizing N with
  | nil => exact (T.id_comp _).symm
  | cons e es ih =>
    change liftMap T (T.wrn e.1 (T.cup N p)) es = _
    rw [T.wrn_cup' N p e.1 hp,lift_comp,lift_eqH,ih (N+e.1) (by omega),← T.comp_assoc,T.eqH_comp_eqH]
    rfl

theorem lift_cap (N p : ℕ) (hp : p ≤ N) (es : List (ℕ × ℕ)) :
    liftMap T (T.cap N p) es = T.comp
      (T.cap (FusionSequence.Spine.widthAfter N (es.map Prod.fst)) p)
      (T.eqH (widthAfter_add N 2 es)) := by
  induction es generalizing N with
  | nil => exact (T.comp_id _).symm
  | cons e es ih =>
    change liftMap T (T.wrn e.1 (T.cap N p)) es = _
    rw [T.wrn_cap' N p e.1 hp,lift_comp,lift_eqH,ih (N+e.1) (by omega),T.comp_assoc,T.eqH_comp_eqH]
    rfl

end
end JonesRec.SkeinUV.Serial.Spine
