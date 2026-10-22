import JonesRec.SkeinUV.IntegerRecoupling
import JonesRec.TL.Fusion
import JonesRec.TL.EngineFacts
import JonesRec.TL.Kappa

namespace JonesRec.SkeinUV.Encircling
variable {K : Type*} [Field K] [DecidableEq K]

theorem unit_channel (n c : ℕ) : TLC.TLCat.Adm n 1 c ↔ c=n+1 ∨ (0<n ∧ c+1=n) := by
  dsimp [TLC.TLCat.Adm]
  omega

theorem twist_top (A : K) (n : ℕ) : Engine.twist A n 1 (n+1) true=A^(n:ℤ) := by
  have he : (((n+1)*(n+1+2):ℕ):ℤ)-(n*(n+2):ℕ)-((1*(1+2):ℕ):ℤ)=2*(n:ℤ) := by push_cast; ring
  simp only [Engine.twist,if_true]
  rw [he]
  simp

theorem twist_bottom (A : K) (m : ℕ) : Engine.twist A (m+1) 1 m true= -A^(-(m:ℤ)-3) := by
  have he : ((m*(m+2):ℕ):ℤ)-(((m+1)*(m+1+2):ℕ):ℤ)-((1*(1+2):ℕ):ℤ)=2*(-(m:ℤ)-3) := by push_cast; ring
  have hn : (m+1+1-m)/2=1 := by omega
  simp only [Engine.twist,if_true]
  rw [he,hn]
  simp

theorem twist_swap (A : K) (a b c : ℕ) : Engine.twist A b a c true=Engine.twist A a b c true := by
  simp only [Engine.twist,Nat.add_comm b a]
  congr 2
  ring

theorem powers_identity (A : K) (hA : A≠0) (e : ℤ) :
    (A^(e+4)-A^(-(e+4)))*A^e + (A^e-A^(-e))*A^(-(e+4)) =
      (A^(e+2)+A^(-(e+2)))*(A^(e+2)-A^(-(e+2))) := by
  simp only [zpow_add₀ hA,zpow_neg]
  norm_num
  field_simp
  ring

theorem trace_scalar_succ (A : K) (hA : A≠0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (m : ℕ) :
    Engine.loop A (m+2)*A^(2*((m+1):ℤ)) + Engine.loop A m*A^(-2*((m+1):ℤ)-4) =
      (-Engine.casimir A (m+1))*Engine.loop A (m+1) := by
  have hi := powers_identity A hA (2*((m:ℤ)+1))
  have he1 : ((2*(m+2+1):ℕ):ℤ)=2*((m:ℤ)+1)+4 := by push_cast; ring
  have he2 : ((2*(m+1):ℕ):ℤ)=2*((m:ℤ)+1) := by push_cast; ring
  have he3 : ((2*(m+1+1):ℕ):ℤ)=2*((m:ℤ)+1)+2 := by push_cast; ring
  have he4 : ((2*(m+1)+2:ℕ):ℤ)=2*((m:ℤ)+1)+2 := by push_cast; ring
  simp only [Engine.loop,Engine.qint,Engine.casimir,he1,he2,he3,he4,
    pow_add,pow_one,pow_two,Int.natCast_add,Int.natCast_one]
  have hm : -2*((m:ℤ)+1)-4=-(2*((m:ℤ)+1)+4) := by ring
  rw [hm]
  linear_combination ((-1:K)^m / (A^(2:ℤ)-A^(-2:ℤ))) * hi

end JonesRec.SkeinUV.Encircling
#print axioms JonesRec.SkeinUV.Encircling.trace_scalar_succ
