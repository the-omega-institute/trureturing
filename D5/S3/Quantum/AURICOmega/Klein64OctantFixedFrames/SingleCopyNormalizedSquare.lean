/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/SingleCopyNormalizedSquare
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/SingleCopyNormalizedSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A calibrated single-copy map cannot reproduce the half-strength square. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Mathlib.Analysis.Complex.Basic

/-!
# Single-copy obstruction to the half-strength normalized square

A fixed positive success map calibrated on two basis projectors and a balanced
input preserves the first population. The retained square changes it for the
normalized (2,1) seed at dephasing strength one half.
-/

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric table supported on the indicated two basis labels. -/
def twoSlot {R : Type*} [Semiring R] (x y : ι) (p q z : R) : Matrix ι ι R :=
  single x x p + single y y q + (single x y z + single y x z)

/-- The population of a label after normalization by the success trace. -/
def population (A : Matrix ι ι ℂ) (i : ι) : ℝ := (A i i).re / A.trace.re

private abbrev basis (i : ι) : Matrix ι ι ℂ := single i i 1
private abbrev cross (x y : ι) : Matrix ι ι ℂ := single x y 1 + single y x 1

omit [Fintype ι] in
private theorem twoSlot_eq (x y : ι) (p q z : ℝ) :
    twoSlot x y (p : ℂ) (q : ℂ) (z : ℂ) =
    p • basis x + q • basis y + z • cross x y := by
  ext i j
  by_cases hix : x = i <;> by_cases hiy : y = i <;>
    by_cases hjx : x = j <;> by_cases hjy : y = j <;>
    simp [twoSlot, Matrix.single, hix, hiy, hjx, hjy, Complex.real_smul]

private theorem rank_one_probe (x y : ι) (hxy : x ≠ y) (t u : ℝ) :
    ((t * t) • basis x + (u * u) • basis y + (t * u) • cross x y).PosSemidef := by
  let v : ι → ℂ := fun k => (if x = k then (t : ℂ) else 0) + (if y = k then (u : ℂ) else 0)
  convert Matrix.posSemidef_vecMulVec_self_star v using 1
  ext i j
  by_cases hix : x = i <;> by_cases hiy : y = i <;>
    by_cases hjx : x = j <;> by_cases hjy : y = j <;>
    simp_all [v, Matrix.single, Matrix.vecMulVec, Complex.real_smul, mul_comm]

private theorem cross_vanishes (f : Matrix ι ι ℂ →ₗ[ℝ] ℝ)
    (hpos : ∀ ⦃A⦄, A.PosSemidef → 0 ≤ f A)
    (x y : ι) (hxy : x ≠ y) (hy : f (basis y) = 0) :
    f (cross x y) = 0 := by
  let a := f (basis x)
  let b := f (cross x y)
  have hb := hpos (rank_one_probe x y hxy (-b) (a + 1))
  rw [map_add, map_add, map_smul, map_smul, map_smul, hy] at hb
  simp only [smul_eq_mul, mul_zero, add_zero] at hb
  change 0 ≤ (-b * -b) * a + (-b * (a + 1)) * b at hb
  have hsq : (-b * -b) * a + (-b * (a + 1)) * b = -(b ^ 2) := by ring
  rw [hsq] at hb
  by_contra h
  exact (not_le_of_gt (sq_pos_of_ne_zero h)) (by linarith)

private theorem success_diagonal (Φ : MatrixMap ι ι ℂ) (hpos : Φ.IsPositive)
    (x y : ι) (hxy : x ≠ y) (s₀ s₁ p q z : ℝ)
    (hx : Φ (basis x) = s₀ • basis x) (hy : Φ (basis y) = s₁ • basis y) :
    (fun i => (Φ (twoSlot x y (p : ℂ) (q : ℂ) (z : ℂ)) i i).re) =
      fun i => (if x = i then p * s₀ else 0) + (if y = i then q * s₁ else 0) := by
  funext i
  let f : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp ((Matrix.entryLinearMap ℝ ℂ i i).comp (Φ.restrictScalars ℝ))
  have hf (A) : f A = (Φ A i i).re := rfl
  have hfpos ⦃A⦄ (hA : A.PosSemidef) : 0 ≤ f A :=
    (Complex.nonneg_iff.mp (hpos hA).diag_nonneg).1
  have hx' : f (basis x) = if x = i then s₀ else 0 := by
    rw [hf, hx]
    by_cases hi : x = i <;> simp [Matrix.single, Complex.real_smul, hi]
  have hy' : f (basis y) = if y = i then s₁ else 0 := by
    rw [hf, hy]
    by_cases hi : y = i <;> simp [Matrix.single, Complex.real_smul, hi]
  have hcross : f (cross x y) = 0 := by
    by_cases hi : x = i
    · apply cross_vanishes f hfpos x y hxy
      simp [hy', show y ≠ i from fun h => hxy (hi.trans h.symm)]
    · have h := cross_vanishes f hfpos y x hxy.symm (by simp [hx', hi])
      simpa only [cross, add_comm] using h
  rw [twoSlot_eq, ← hf, map_add, map_add, map_smul, map_smul, map_smul, hx', hy', hcross]
  by_cases hix : x = i <;> by_cases hiy : y = i <;> simp [hix, hiy]

private theorem success_population (Φ : MatrixMap ι ι ℂ) (hpos : Φ.IsPositive)
    (x y : ι) (hxy : x ≠ y) (s₀ s₁ p q z : ℝ)
    (hx : Φ (basis x) = s₀ • basis x) (hy : Φ (basis y) = s₁ • basis y) :
    population (Φ (twoSlot x y (p : ℂ) (q : ℂ) (z : ℂ))) x =
      p * s₀ / (p * s₀ + q * s₁) := by
  have hd := success_diagonal Φ hpos x y hxy s₀ s₁ p q z hx hy
  have hentry : (Φ (twoSlot x y (p : ℂ) (q : ℂ) (z : ℂ)) x x).re = p * s₀ := by
    simpa [hxy.symm] using congrFun hd x
  have htrace : (Φ (twoSlot x y (p : ℂ) (q : ℂ) (z : ℂ))).trace.re = p * s₀ + q * s₁ := by
    rw [Matrix.trace, Complex.re_sum]
    change (∑ i, (fun i => (Φ (twoSlot x y (p : ℂ) (q : ℂ) (z : ℂ)) i i).re) i) = _
    rw [hd]
    simp [Finset.sum_add_distrib]
  rw [population, hentry, htrace]

/-- Preserving the balanced normalized population forces all two-slot populations to agree
with their input populations when the two basis outcomes have positive success weights. -/
theorem population_of_balanced_success (Φ : MatrixMap ι ι ℂ) (hpos : Φ.IsPositive)
    (x y : ι) (hxy : x ≠ y) (s₀ s₁ b p z : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hx : Φ (single x x 1) = s₀ • single x x 1)
    (hy : Φ (single y y 1) = s₁ • single y y 1)
    (hbalanced : population (Φ (twoSlot x y (1 / 2) (1 / 2) (b : ℂ))) x = 1 / 2) :
    population (Φ (twoSlot x y (p : ℂ) ((1 - p : ℝ) : ℂ) (z : ℂ))) x = p := by
  have hb := success_population Φ hpos x y hxy s₀ s₁ (1 / 2) (1 / 2) b hx hy
  norm_num at hb
  have hden : 0 < 1 / 2 * s₀ + 1 / 2 * s₁ := by positivity
  have he : s₀ = s₁ := by
    rw [hbalanced] at hb
    have he' := (eq_div_iff hden.ne').mp hb
    linarith
  rw [success_population Φ hpos x y hxy s₀ s₁ p (1 - p) z hx hy, ← he]
  rw [show p * s₀ + (1 - p) * s₀ = s₀ by ring]
  exact mul_div_cancel_right₀ p hs₀.ne'

/-- The first population of the retained square of the normalized (2,1) seed at η = 1 / 2. -/
theorem half_square_population (x y : ι) (hxy : x ≠ y) :
    Invariant.nextMatrix (1 / 2) (twoSlot x y (4 / 5) (1 / 5) (2 / 5)) x x = 17 / 19 := by
  let S : Matrix ι ι ℝ := twoSlot x y (4 / 5) (1 / 5) (1 / 5)
  have hS : Invariant.retainMatrix (1 / 2) (twoSlot x y (4 / 5) (1 / 5) (2 / 5)) = S := by
    ext i j
    rw [Invariant.retainMatrix_apply]
    by_cases hix : x = i <;> by_cases hiy : y = i <;>
      by_cases hjx : x = j <;> by_cases hjy : y = j <;>
      simp_all [twoSlot, S, Matrix.single] <;> try norm_num
  have hentry : (S * S) x x = 17 / 25 := by
    have hyx := hxy.symm
    simp (disch := assumption) only [S, twoSlot, Matrix.add_mul, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
      add_zero, zero_add]
    norm_num [Matrix.single, hxy.symm, hxy]
  have htrace : (S * S).trace = 19 / 25 := by
    norm_num [S, twoSlot, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, Matrix.trace_single_eq_same, Matrix.trace_single_eq_of_ne,
      hxy, hxy.symm]
  unfold Invariant.nextMatrix
  rw [hS]
  change ((S * S).trace⁻¹ • (S * S)) x x = _
  rw [Matrix.smul_apply, hentry, htrace]
  norm_num

/-- A fixed positive success branch calibrated on the two basis states and the balanced
population cannot give the first population of the normalized square for the (2,1) seed.
The calibration and witness coherences may be taken before or after the fixed dephasing. -/
theorem normalized_square_half_impossible (Φ : MatrixMap ι ι ℂ) (hpos : Φ.IsPositive)
    (x y : ι) (hxy : x ≠ y) (s₀ s₁ b z : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hx : Φ (single x x 1) = s₀ • single x x 1)
    (hy : Φ (single y y 1) = s₁ • single y y 1)
    (hbalanced : population (Φ (twoSlot x y (1 / 2) (1 / 2) (b : ℂ))) x = 1 / 2) :
    population (Φ (twoSlot x y (4 / 5) (1 / 5) (z : ℂ))) x ≠
      Invariant.nextMatrix (1 / 2) (twoSlot x y (4 / 5) (1 / 5) (2 / 5)) x x := by
  have h := population_of_balanced_success Φ hpos x y hxy s₀ s₁ b (4 / 5) z hs₀ hs₁ hx hy hbalanced
  rw [show (1 - 4 / 5 : ℝ) = 1 / 5 by norm_num] at h
  push_cast at h
  norm_num [h, half_square_population x y hxy]

/-- The obstruction applies in particular to a fixed completely positive success branch. -/
theorem normalized_square_half_impossible_of_cp
    (Φ : MatrixMap ι ι ℂ) (hCP : Φ.IsCompletelyPositive)
    (x y : ι) (hxy : x ≠ y) (s₀ s₁ b z : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hx : Φ (single x x 1) = s₀ • single x x 1)
    (hy : Φ (single y y 1) = s₁ • single y y 1)
    (hbalanced : population (Φ (twoSlot x y (1 / 2) (1 / 2) (b : ℂ))) x = 1 / 2) :
    population (Φ (twoSlot x y (4 / 5) (1 / 5) (z : ℂ))) x ≠
      Invariant.nextMatrix (1 / 2) (twoSlot x y (4 / 5) (1 / 5) (2 / 5)) x x := by
  apply normalized_square_half_impossible Φ _ x y hxy s₀ s₁ b z hs₀ hs₁ hx hy hbalanced
  obtain ⟨K, rfl⟩ := hCP.exists_kraus
  intro A hA
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply]
  exact Matrix.posSemidef_sum _ fun k _ => hA.mul_mul_conjTranspose_same (K k)

#print axioms normalized_square_half_impossible
#print axioms normalized_square_half_impossible_of_cp

end

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
