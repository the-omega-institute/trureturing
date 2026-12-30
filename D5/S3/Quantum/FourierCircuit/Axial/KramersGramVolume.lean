/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersGramVolume
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Strict signed volume non-affinity for an interior-whitened mixed-spectrum pencil. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersGramVolume

private theorem pair_amgm (x y u : ℝ) (hx : 0 ≤ 1 + u * x)
    (hy : 0 ≤ 1 + u * y) :
    Real.sqrt ((1 + u * x) * (1 + u * y)) ≤ 1 + u * ((x + y) / 2) := by
  apply (Real.sqrt_le_iff).2
  constructor
  · linarith
  · nlinarith [sq_nonneg (u * (x - y))]

private theorem triple_amgm (x y z u : ℝ) (hx : 0 ≤ 1 + u * x)
    (hy : 0 ≤ 1 + u * y) :
    Real.sqrt ((1 + u * x) * (1 + u * y) * (1 + u * z)) ≤
      (1 + u * ((x + y) / 2)) * Real.sqrt (1 + u * z) := by
  rw [Real.sqrt_mul (mul_nonneg hx hy)]
  exact mul_le_mul_of_nonneg_right (pair_amgm x y u hx hy) (Real.sqrt_nonneg _)

private theorem weighted_root_strict (P Q C D : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hS : P + Q = 1) (hW : P * C + Q * D < 1) :
    P * Real.sqrt C + Q * Real.sqrt D < 1 := by
  have hn := mul_nonneg (mul_nonneg hP hQ) (sq_nonneg (Real.sqrt C - Real.sqrt D))
  have hc := Real.sq_sqrt hC
  have hd := Real.sq_sqrt hD
  have hid : (P + Q) * (P * C + Q * D) -
      (P * Real.sqrt C + Q * Real.sqrt D) ^ 2 =
      P * Q * (Real.sqrt C - Real.sqrt D) ^ 2 := by
    calc
      _ = (P + Q) * (P * Real.sqrt C ^ 2 + Q * Real.sqrt D ^ 2) -
          (P * Real.sqrt C + Q * Real.sqrt D) ^ 2 := by rw [hc, hd]
      _ = _ := by ring
  rw [hS] at hid
  have hsq : (P * Real.sqrt C + Q * Real.sqrt D) ^ 2 < 1 := by
    nlinarith
  nlinarith [mul_nonneg hP (Real.sqrt_nonneg C), mul_nonneg hQ (Real.sqrt_nonneg D)]

/-- Exact strict determinant-volume midpoint bound on the whitened
three-dimensional mixed-spectrum chart; singular endpoints allowed. -/
theorem spectral_volume_strict (t x y z : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hxy : ((x + y) / 2) * z < 0)
    (hx0 : 0 ≤ 1 - t * x) (hy0 : 0 ≤ 1 - t * y) (hz0 : 0 ≤ 1 - t * z)
    (hx2 : 0 ≤ 1 + (1 - t) * x) (hy2 : 0 ≤ 1 + (1 - t) * y)
    (hz2 : 0 ≤ 1 + (1 - t) * z) :
    (1 - t) * Real.sqrt ((1 - t * x) * (1 - t * y) * (1 - t * z)) +
        t * Real.sqrt ((1 + (1 - t) * x) * (1 + (1 - t) * y) *
          (1 + (1 - t) * z)) < 1 := by
  let a := (x + y) / 2
  let P := (1 - t) * (1 - t * a)
  let Q := t * (1 + (1 - t) * a)
  have hP : 0 ≤ P := by
    dsimp [P, a]
    apply mul_nonneg (by linarith)
    linarith
  have hQ : 0 ≤ Q := by
    dsimp [Q, a]
    apply mul_nonneg (le_of_lt ht)
    linarith
  have hS : P + Q = 1 := by
    dsimp [P, Q]
    ring
  have hW : P * (1 - t * z) + Q * (1 + (1 - t) * z) < 1 := by
    have hid : P * (1 - t * z) + Q * (1 + (1 - t) * z) =
        1 + t * (1 - t) * (a * z) := by
      dsimp [P, Q]
      ring
    rw [hid]
    have hp : 0 < t * (1 - t) := mul_pos ht (by linarith)
    have hn : t * (1 - t) * (a * z) < 0 := mul_neg_of_pos_of_neg hp hxy
    linarith
  have h0 := triple_amgm x y z (-t) (by linarith) (by linarith)
  have h2 := triple_amgm x y z (1 - t) hx2 hy2
  simp only [neg_mul, ← sub_eq_add_neg] at h0
  have h0' := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - t)
  have h2' := mul_le_mul_of_nonneg_left h2 (le_of_lt ht)
  have hw := weighted_root_strict P Q (1 - t * z) (1 + (1 - t) * z)
    hP hQ hz0 hz2 hS hW
  dsimp only [P, Q, a] at hw
  rw [← mul_assoc] at h0' h2'
  linarith

/-- The signed volume profile cannot be affine at the whitened middle row. -/
theorem signed_volume_not_affine (t x y z w0 w1 w2 : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hxy : ((x + y) / 2) * z < 0)
    (hx0 : 0 ≤ 1 - t * x) (hy0 : 0 ≤ 1 - t * y) (hz0 : 0 ≤ 1 - t * z)
    (hx2 : 0 ≤ 1 + (1 - t) * x) (hy2 : 0 ≤ 1 + (1 - t) * y)
    (hz2 : 0 ≤ 1 + (1 - t) * z)
    (hw0 : w0 ^ 2 = (1 - t * x) * (1 - t * y) * (1 - t * z))
    (hw1 : w1 ^ 2 = 1)
    (hw2 : w2 ^ 2 = (1 + (1 - t) * x) * (1 + (1 - t) * y) * (1 + (1 - t) * z)) :
    w1 ≠ (1 - t) * w0 + t * w2 := by
  intro heq
  have h := spectral_volume_strict t x y z ht ht' hxy hx0 hy0 hz0 hx2 hy2 hz2
  rw [← hw0, ← hw2, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h
  have hm : |w1| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hw1, Real.sqrt_one]
  have hle : |w1| ≤ (1 - t) * |w0| + t * |w2| := by
    rw [heq]
    calc
      |(1 - t) * w0 + t * w2| ≤ |(1 - t) * w0| + |t * w2| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t),
        abs_of_nonneg (le_of_lt ht)]
  linarith


private theorem choose_mixed_pair (x y z : ℝ)
    (hp : 0 < x ∨ 0 < y ∨ 0 < z) (hn : x < 0 ∨ y < 0 ∨ z < 0) :
    ((x + y) / 2) * z < 0 ∨ ((x + z) / 2) * y < 0 ∨
      ((y + z) / 2) * x < 0 := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  · rcases hn with h | h | h <;> linarith
  · left
    apply mul_neg_of_pos_of_neg
    · rcases hp with h | h | h <;> linarith
    · linarith
  · right
    left
    apply mul_neg_of_pos_of_neg
    · rcases hp with h | h | h <;> linarith
    · linarith
  · right
    right
    apply mul_neg_of_neg_of_pos
    · linarith
    · rcases hp with h | h | h <;> linarith
  · right
    right
    apply mul_neg_of_pos_of_neg
    · rcases hp with h | h | h <;> linarith
    · linarith
  · right
    left
    apply mul_neg_of_neg_of_pos
    · linarith
    · rcases hp with h | h | h <;> linarith
  · left
    apply mul_neg_of_neg_of_pos
    · linarith
    · rcases hp with h | h | h <;> linarith
  · rcases hp with h | h | h <;> linarith

/-- Permutation-free mixed-spectrum criterion for the actual signed volumes
of an interior-whitened real correlation pencil. -/
theorem mixed_spectrum_signed_volume_not_affine (t x y z w0 w1 w2 : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hp : 0 < x ∨ 0 < y ∨ 0 < z) (hn : x < 0 ∨ y < 0 ∨ z < 0)
    (hx0 : 0 ≤ 1 - t * x) (hy0 : 0 ≤ 1 - t * y) (hz0 : 0 ≤ 1 - t * z)
    (hx2 : 0 ≤ 1 + (1 - t) * x) (hy2 : 0 ≤ 1 + (1 - t) * y)
    (hz2 : 0 ≤ 1 + (1 - t) * z)
    (hw0 : w0 ^ 2 = (1 - t * x) * (1 - t * y) * (1 - t * z))
    (hw1 : w1 ^ 2 = 1)
    (hw2 : w2 ^ 2 = (1 + (1 - t) * x) * (1 + (1 - t) * y) *
      (1 + (1 - t) * z)) :
    w1 ≠ (1 - t) * w0 + t * w2 := by
  rcases choose_mixed_pair x y z hp hn with h | h | h
  · exact signed_volume_not_affine t x y z w0 w1 w2 ht ht' h
      hx0 hy0 hz0 hx2 hy2 hz2 hw0 hw1 hw2
  · apply signed_volume_not_affine t x z y w0 w1 w2 ht ht' h
      hx0 hz0 hy0 hx2 hz2 hy2 _ hw1 _
    · rw [hw0]
      ring
    · rw [hw2]
      ring
  · apply signed_volume_not_affine t y z x w0 w1 w2 ht ht' h
      hy0 hz0 hx0 hy2 hz2 hx2 _ hw1 _
    · rw [hw0]
      ring
    · rw [hw2]
      ring

#print axioms mixed_spectrum_signed_volume_not_affine

#print axioms spectral_volume_strict
#print axioms signed_volume_not_affine

end D5.S3.Quantum.FourierCircuit.Axial.KramersGramVolume
