import NativeHopfQuadrature
namespace NativeHopfArcMetric
open NativeWords NativeHopfQuadrature NativeHopfNormal Real
local notation "Q" => Quaternion ℝ
noncomputable section

def arc (u v : ℝ × ℝ) := 256*arcsin (√(distSq u v)/2)/π

theorem inverse (x : ℝ) :
    256*arcsin |sin (π*x/256)|/π = circular x := by
  let m := -⌊x/256+1/2⌋
  let y := x+256*(m:ℝ)
  have h : |y| ≤ 128 := by
    unfold y m
    rw [abs_le,Int.cast_neg]
    constructor <;> linarith [Int.floor_le (x/256+1/2), Int.lt_floor_add_one (x/256+1/2)]
  have e : |sin (π*y/256)| = |sin (π*x/256)| := by
    rw [show π*y/256 = π*x/256 + (m:ℝ)*π by unfold y; ring, sin_add_int_mul_pi,
      abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  rw [← e,← circular_shift x m,circular_small _ h]
  change _ = |y|
  have a := mul_le_mul_of_nonneg_left (abs_le.mp h).1 pi_pos.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp h).2 pi_pos.le
  have t : arcsin |sin (π*y/256)| = |π*y/256| := by
    have r := arcsin_sin (show -(π/2) ≤ π*y/256 by linarith)
      (show π*y/256 ≤ π/2 by linarith)
    rcases le_total 0 (π*y/256) with u|u
    · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi u (by linarith [pi_pos])),r,
        abs_of_nonneg u]
    · have v := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr u)
        (show -(π*y/256) ≤ π by linarith [pi_pos])
      rw [Real.sin_neg] at v
      rw [abs_of_nonpos (neg_nonneg.mp v),arcsin_neg,r,abs_of_nonpos u]
  rw [t,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<256)]
  field_simp

theorem shortest (g h : Fin 64) (p q : Q) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) (x y : ℝ) :
    arc (sample g p x) (sample h q y) = circular (x-y) := by
  rw [arc,chord g h p q hp hq,Real.sqrt_mul (by norm_num),Real.sqrt_sq_eq_abs]
  norm_num
  exact inverse _

theorem fibers (g h : Fin 64) (p q : Q) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) (x y : ℝ) :
    sample g p x = sample h q y ↔ ∃ k : ℤ, x = y + 256*k := by
  constructor
  · intro e
    have t := shortest g h p q hp hq x y
    rw [e,nearest] at t
    have z : |reduceArc (x-y)| = 0 := by
      rw [← t]
      simp [arc,distSq]
    have u := abs_eq_zero.mp z
    unfold reduceArc at u
    exact ⟨branch (x-y),by linarith⟩
  · rintro ⟨k,rfl⟩
    rw [coordinates _ _ hp,coordinates _ _ hq,
      show π*(y+256*k)/128 = π*y/128 + k*(2*π) by ring,
      cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

#print axioms fibers
#print axioms shortest
end
end NativeHopfArcMetric
