/- GID: D5/S3/Quantum/Measurement/Dephasing/SharedPhasePPT
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/SharedPhasePPT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp coherence score on the compressed partial transpose of a binary effect. -/

module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-dimensional bound on the same-coordinate compression of an effect. -/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT

/-- The unnormalized score obtained by testing the off-diagonal part of the
all-ones matrix. In the shared-phase discrimination problem, the physical
click gap is this score divided by the square of the local dimension. -/
def coherenceScore {I : Type*} [Fintype I] (A : Matrix I I ℂ) : ℝ :=
  (∑ i, ∑ j, A i j).re - A.trace.re

private theorem sum_re_le_card_mul_trace{ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (hB : B.PosSemidef) :
    (∑ i, ∑ j, B i j).re ≤ (Fintype.card ι : ℝ) * B.trace.re := by
  classical
  have hpair (i j : ι) : 0 ≤ (B i i).re + (B j j).re - 2 * (B i j).re := by
    have h := hB.re_dotProduct_nonneg (Pi.single i (1 : ℂ) - Pi.single j 1)
    change 0 ≤ Complex.re _ at h
    simp only [star_sub, Pi.star_single, star_one, mulVec_sub, mulVec_single_one, sub_dotProduct,
      dotProduct_sub, single_dotProduct, one_mul, col_apply, Complex.sub_re] at h
    have hs : (B j i).re = (B i j).re := by
      simpa [Complex.star_def] using congrArg Complex.re (hB.isHermitian.apply i j)
    linarith only [h, hs]
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, ((B i i).re + (B j j).re - 2 * (B i j).re) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hpair i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  linarith only [hsum]

private theorem sum_re_le_card {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : ((1 : Matrix I I ℂ) - A).PosSemidef) :
    (∑ i, ∑ j, A i j).re ≤ (Fintype.card I : ℝ) := by
  have h := hA.re_dotProduct_nonneg (fun _ => (1 : ℂ))
  change 0 ≤ Complex.re _ at h
  have hstar : (star (fun _ : I => (1 : ℂ))) = fun _ => 1 := by
    funext i
    simp [Pi.star_apply]
  have hrow (i : I) : (∑ j, (((1 : Matrix I I ℂ) - A) i j)) = 1 - ∑ j, A i j := by
    simp [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply]
  simp only [hstar, dotProduct, Matrix.mulVec, mul_one, one_mul, hrow,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Complex.sub_re, mul_one, Complex.natCast_re] at h
  linarith

/-- For a positive contraction, the sharp upper bound for the coherence score
is the local dimension minus one. The witness is the rank-one projection
onto the normalized constant vector. -/
theorem feasible_score_iff {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (threshold : ℝ) :
    (∃ A : Matrix I I ℂ, A.PosSemidef ∧ ((1 : Matrix I I ℂ) - A).PosSemidef ∧
      threshold ≤ coherenceScore A) ↔ threshold ≤ (Fintype.card I : ℝ) - 1 := by
  let d : ℝ := Fintype.card I
  have hcard : 0 < Fintype.card I := Fintype.card_pos
  have hcard₁ : 1 ≤ Fintype.card I := hcard
  have hd : 0 < d := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast hcard
  have hd₁ : 1 ≤ d := by
    change 1 ≤ (Fintype.card I : ℝ)
    exact_mod_cast hcard₁
  constructor
  · rintro ⟨A, hA, hcomplement, hthreshold⟩
    let total : ℝ := (∑ i, ∑ j, A i j).re
    have hsum : total ≤ d := sum_re_le_card A hcomplement
    have htrace : total / d ≤ A.trace.re := (div_le_iff₀ hd).mpr (by
      simpa [total, d, mul_comm] using sum_re_le_card_mul_trace A hA)
    have hweight : 0 ≤ 1 - 1 / d := by
      have := (div_le_iff₀ hd).mpr (show 1 ≤ 1 * d by simpa using hd₁)
      linarith
    refine hthreshold.trans ?_
    change total - A.trace.re ≤ d - 1
    calc
      total - A.trace.re ≤ total - total / d := sub_le_sub_left htrace _
      _ = (1 - 1 / d) * total := by ring
      _ ≤ (1 - 1 / d) * d := mul_le_mul_of_nonneg_left hsum hweight
      _ = d - 1 := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  · intro hthreshold
    let projection : Matrix I I ℂ := Matrix.of fun _ _ => ((d⁻¹ : ℝ) : ℂ)
    have hselfadjoint : projectionᴴ = projection := by
      ext i j
      simp [projection, Matrix.conjTranspose_apply]
    have hprojection : projection * projection = projection := by
      have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      ext i j
      simp only [Matrix.mul_apply, projection, Matrix.of_apply, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Complex.ofReal_inv]
      rw [← Complex.ofReal_natCast]
      change (d : ℂ) * ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) = (d : ℂ)⁻¹
      rw [← mul_assoc, mul_inv_cancel₀ hdC, one_mul]
    have hp : projection.PosSemidef := by
      simpa only [hselfadjoint, hprojection] using
        Matrix.posSemidef_conjTranspose_mul_self projection
    have hc : ((1 : Matrix I I ℂ) - projection).PosSemidef := by
      have hcomplementSquare : ((1 : Matrix I I ℂ) - projection) *
          (1 - projection) = 1 - projection := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hprojection,
          sub_self, sub_zero]
      simpa only [conjTranspose_sub, conjTranspose_one, hselfadjoint,
        hcomplementSquare] using Matrix.posSemidef_conjTranspose_mul_self
          ((1 : Matrix I I ℂ) - projection)
    refine ⟨projection, hp, hc, hthreshold.trans_eq ?_⟩
    symm
    unfold coherenceScore
    simp only [projection, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    change d * (d * d⁻¹) - d * d⁻¹ = d - 1
    rw [mul_inv_cancel₀ hd.ne', mul_one]

end D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT
