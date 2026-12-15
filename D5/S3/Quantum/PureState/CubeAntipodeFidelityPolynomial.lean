/- GID: D5/S3/Quantum/PureState/CubeAntipodeFidelityPolynomial
   generality: I
   mirror-B: D5/B/S3/Quantum/PureState/CubeAntipodeFidelityPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The five-copy antipode loss is the symmetric polynomial in the face-normal coordinates. -/

import D5.S3.Quantum.PureState.CubeAntipodeInstruments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Complex.Basic

open scoped ComplexConjugate

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.CubeAntipodeFidelity

/-- Infidelity in the squares of the three face-normal coordinates. -/
noncomputable def infidelity (x y z : ℝ) : ℝ := (3 - 7 * (x*y + y*z + z*x) - 18 * (x*y*z)) / 8

private theorem symmetric_pair_bound {x y z : ℝ} (hs : x+y+z = 1) :
    x*y + y*z + z*x ≤ 1/3 := by
  nlinarith only [congrArg (fun w : ℝ => w ^ 2) hs,
    sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

private theorem symmetric_product_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z = 1) :
    x*y*z ≤ 1/27 := by
  have h₁ : 4 * (x*y) ≤ (1-z)^2 := by
    rw [show 1-z = x+y by linarith only [hs]]
    nlinarith only [sq_nonneg (x-y)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hz
  have h₃ := mul_nonneg (show 0 ≤ 4 / 3 - z by linarith only [hx, hy, hs]) (sq_nonneg (z-1/3))
  nlinarith only [h₂, h₃]

/-- The polynomial loss takes values between zero and three eighths throughout the sphere. -/
theorem infidelity_mem_Icc {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) :
    0 ≤ infidelity x y z ∧ infidelity x y z ≤ 3/8 := by
  have hpair := symmetric_pair_bound hs
  have hprod := symmetric_product_bound hx hy hz hs
  constructor
  · unfold infidelity
    linarith only [hpair, hprod]
  · unfold infidelity
    have hterms := add_nonneg (add_nonneg (mul_nonneg hx hy) (mul_nonneg hy hz))
      (mul_nonneg hz hx)
    have hproduct := mul_nonneg (mul_nonneg hx hy) hz
    linarith only [hterms, hproduct]

/-- The centered polynomial gives the exact quadratic and cubic contributions in
the squared coordinates. -/
theorem infidelity_centered {x y z : ℝ} (hs : x+y+z = 0) :
    infidelity (1/3+x) (1/3+y) (1/3+z) =
      (13/16 : ℝ) * (x^2+y^2+z^2) - (9/4 : ℝ) * x*y*z := by
  have hz : z = -(x+y) := by linarith only [hs]
  rw [hz]
  unfold infidelity
  ring

/-- The numerator of the failure probability from the seven Kraus rows
equals the symmetric Bloch polynomial numerator in the face-normal frame. -/
theorem spinor_fidelity_numerator (z : ℂ) :
    let a := 1 + z^4 - 4 * conj z * z
    let b := -4*z^3 + conj z*(1+z^4)
    let scale := 1 + Complex.normSq z
    let x := 2 * (z.re + z.im)^2
    let y := 2 * (z.re - z.im)^2
    let w := (1-Complex.normSq z)^2
    5 * Complex.normSq (a + z*b) +
      Complex.normSq (a - z*b) + 10 * Complex.normSq b + 10 * Complex.normSq (z*a) =
      2 * (3*scale^6 - 7*(x*y+y*w+w*x)*scale^2 - 18*x*y*w) := by
  dsimp only
  simp [pow_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring


open D5.S3.Quantum.PureState.CubeAntipodeInstruments.Five

/-- With the promised input spinor held fixed, the seven Kraus overlaps before
normalization are the displayed four polynomials and their pairwise combinations. -/
private theorem seven_overlap (z : ℂ) :
    let a := 1 + z^4 - 4 * conj z * z
    let b := -4*z^3 + conj z*(1+z^4)
    (fun r : Fin 7 => ((kraus r).mulVec (dicke z)) 0 +
      conj z * ((kraus r).mulVec (dicke z)) 1) =
      ![(a+z*b)/2,(a+z*b)/4,(a-z*b)/4,3*b/4,b/4,3*z*a/4,z*a/4] := by
  have term (r : Fin 7) (x : Fin 2) (i : Fin 6) :
      kraus r x i * dicke z i = (rows r x i : ℂ) * z ^ i.val / 4 := by
    simp [kraus, dicke, div_eq_mul_inv, wne, mul_comm, mul_left_comm]
  funext r
  simp only [Matrix.mulVec, dotProduct, term]
  fin_cases r <;>
    norm_num [Fin.sum_univ_succ, rows, a, b, za, zb, Matrix.of_apply] <;> ring

/-- The exact sum of squared overlaps measured along the actual pure spinor. -/
theorem fiveKraus_loss_numerator (z : ℂ) :
    let scale := 1 + Complex.normSq z
    let x := 2 * (z.re + z.im)^2
    let y := 2 * (z.re - z.im)^2
    let w := (1-Complex.normSq z)^2
    8 * (∑ r : Fin 7, Complex.normSq (((kraus r).mulVec (dicke z)) 0 +
      conj z * ((kraus r).mulVec (dicke z)) 1)) =
      3*scale^6 - 7*(x*y+y*w+w*x)*scale^2 - 18*x*y*w := by
  have h := spinor_fidelity_numerator z
  dsimp only at h ⊢
  have hs := congrArg (fun F : Fin 7 → ℂ => ∑ r, Complex.normSq (F r)) (seven_overlap z)
  rw [hs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Complex.normSq_div, Complex.normSq_mul]
  norm_num
  simp only [Complex.normSq_mul, neg_mul] at h
  linear_combination h / 2

/-- The loss vanishes exactly at the directions with three equal squared coordinates. -/
theorem infidelity_eq_zero_iff {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=1) :
    infidelity x y z = 0 ↔ x = 1/3 ∧ y = 1/3 ∧ z = 1/3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hpair := symmetric_pair_bound hs
    have hprod : x*y*z ≤ 1/27 := by
      by_cases hx : 0 ≤ x
      · exact symmetric_product_bound hx hy hz hs
      · have hneg := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hy) hz
        exact hneg.trans (by norm_num)
    unfold infidelity at h
    have he : x*y+y*z+z*x = 1/3 := by linarith only [hpair,hprod,h]
    have hd : (x-y)^2 + (y-z)^2 + (z-x)^2 = 0 := by
      linear_combination 2 * (congrArg (fun t : ℝ => t^2) hs) - 6 * he
    have xy : x = y := by nlinarith only [hd, sq_nonneg (y-z),sq_nonneg (z-x)]
    have yz : y = z := by nlinarith only [hd, sq_nonneg (x-y),sq_nonneg (z-x)]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [h.1,h.2.1,h.2.2]
    norm_num [infidelity]

/-- The maximal loss is attained exactly at the six face normals. -/
theorem infidelity_eq_three_eighths_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=1) :
    infidelity x y z = 3/8 ↔ (x=1 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=0) ∨ (x=0 ∧ y=0 ∧ z=1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold infidelity at h
    have hxy : x*y = 0 := by
      linarith only [h,mul_nonneg hx hy,mul_nonneg hy hz,mul_nonneg hz hx,
        mul_nonneg (mul_nonneg hx hy) hz]
    have hyz : y*z = 0 := by
      linarith only [h,mul_nonneg hx hy,mul_nonneg hy hz,mul_nonneg hz hx,
        mul_nonneg (mul_nonneg hx hy) hz]
    have hzx : z*x = 0 := by
      linarith only [h,mul_nonneg hx hy,mul_nonneg hy hz,mul_nonneg hz hx,
        mul_nonneg (mul_nonneg hx hy) hz]
    rcases mul_eq_zero.mp hxy with h₀ | h₁
    · rcases mul_eq_zero.mp hyz with h₁ | h₂
      · exact Or.inr (Or.inr ⟨h₀,h₁,by linarith⟩)
      · exact Or.inr (Or.inl ⟨h₀,by linarith,h₂⟩)
    · rcases mul_eq_zero.mp hzx with h₂ | h₀
      · exact Or.inl ⟨by linarith,h₁,h₂⟩
      · exact Or.inr (Or.inr ⟨h₀,h₁,by linarith⟩)
  · rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [infidelity]

end D5.S3.Quantum.PureState.CubeAntipodeFidelity
