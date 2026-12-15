import NativeHopfCycle
namespace NativeGateEquality
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame NativeHopfTime
open NativeHopfHex NativeHopfCycle
local notation "Q" => Quaternion ℝ
noncomputable section

set_option maxHeartbeats 3000000 in
theorem axes (g : Fin 64) (z : Q) :
    (dot z (H (right g) first)^2 - dot z (H (right g) (H (right g) first))^2)^2 =
      (z.imJ^2-z.imK^2)^2 := by
  unfold right
  generalize g.val % 8 = i
  unfold spin sgn
  split_ifs <;> norm_num [dot,H,first,axis] <;> ring

def change (g : Fin 64) (p q : Q) :=
  loss (step g p) (step g q) first -
    loss (step g (step g p)) (step g (step g q)) first

theorem exactGap (g : Fin 64) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1) :
    change g p q ^ 2 = 16*((star p*q).imJ^2-(star p*q).imK^2)^2 := by
  have hr : normSq (right g) = 1 := by rw [right,normSq_star,unit]
  have a : dot first first = 1 := by norm_num [first,axis,dot]
  have b := direction hr (v := first) rfl a
  have e : (H (right g) first).re = 0 := by simp [H,first,axis]; ring
  have c := direction hr e b
  unfold change step
  rw [transport (unit _),transport (unit _),transport (unit _),
    loss_eq hp hq b,loss_eq hp hq c,← axes g (star p*q)]
  ring

theorem criterion (g : Fin 64) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1) :
    change g p q = 0 ↔ |(star p*q).imJ| = |(star p*q).imK| := by
  rw [← sq_eq_zero_iff,exactGap g p q hp hq,mul_eq_zero]
  simp only [show (16:ℝ) ≠ 0 by norm_num,false_or,sq_eq_zero_iff,sub_eq_zero]
  rw [← sq_eq_sq₀ (abs_nonneg (star p*q).imJ) (abs_nonneg (star p*q).imK),sq_abs,sq_abs]

#print axioms criterion
#print axioms exactGap
end
end NativeGateEquality
