/- GID: D5/S3/Quantum/Measurement/Dephasing/WalshSideClockEffect
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/WalshSideClockEffect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single side measurement exactly balances an involutive pair at a sharp positive-definiteness threshold. -/

import D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.HermitianMat.Order
import D5.S3.Weil.ZetaLinear.RankTrace

open Matrix
open scoped ComplexOrder MatrixOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect

private abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private lemma pair_re_pos {d : ℕ} {C F : Op d} (hC : C.PosDef) (hF : F.PosSemidef)
    (hne : F ≠ 0) : 0 < (trace (C * F)).re := by
  have hn := RHLinalg.trace_mul_nonneg_of_posSemidef hC.posSemidef hF
  refine lt_of_le_of_ne hn ?_
  intro hz
  have hreality : star (trace (C * F)) = trace (C * F) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      hC.isHermitian.eq, hF.isHermitian.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hreality
  simp at him
  have hzero : trace (C * F) = 0 := Complex.ext hz.symm (by simp; linarith)
  have hp := D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity.zero_trace_mul_eq_zero
    C F hC.posSemidef hF hzero
  exact hne (hC.isUnit.mul_left_cancel (hp.trans (mul_zero C).symm))

private lemma raw_witness {d : ℕ} {C : Op d} (hC : C.IsHermitian)
    (hT : 0 ≤ C.trace.re) (hFailure : ¬ C.PosDef) :
    ∃ F : Op d, F.PosSemidef ∧ F ≠ 0 ∧ (trace (C * F)).re = 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hFailure
  push Not at hFailure
  obtain ⟨v, hv, hnonpos⟩ := hFailure hC
  have himag := congrArg Complex.im (hC.star_dotProduct_mulVec_comm v v)
  simp at himag
  let Q : Op d := vecMulVec v (star v)
  let q : ℝ := (trace (C * Q)).re
  have hq : q ≤ 0 := by
    have hr : trace (C * Q) = star v ⬝ᵥ (C *ᵥ v) := by
      rw [show Q = vecMulVec v (star v) from rfl, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    have hq_compat : ¬ 0 < (trace (C * Q)).re := by
      intro h
      apply hnonpos
      apply Complex.pos_iff.mpr
      rw [← hr] at himag ⊢
      exact ⟨h, by linarith⟩
    exact le_of_not_gt hq_compat
  have hQ : Q.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hnQ : Q ≠ 0 := by
    intro h
    have hs : v ⬝ᵥ star v = 0 := by
      simpa only [Q, Matrix.trace_zero, trace_vecMulVec] using congrArg trace h
    exact hv (dotProduct_self_star_eq_zero.mp hs)
  rcases hT.eq_or_lt with hzTrace | hT
  · refine ⟨1, Matrix.PosSemidef.one, ?_, ?_⟩
    · intro hzero
      have hqzero : (1 : Op d) * Q = 0 := by rw [hzero, zero_mul]
      exact hnQ (by simpa only [one_mul] using hqzero)
    · simpa only [mul_one] using hzTrace.symm
  let F : Op d := C.trace.re • Q + (-q) • 1
  have hF : F.PosSemidef := (hQ.smul hT.le).add (Matrix.PosSemidef.one.smul (neg_nonneg.mpr hq))
  have hnF : F ≠ 0 := by
    intro h
    have hp := pair_re_pos (Matrix.PosDef.one (n := Fin d) (R := ℂ)) hQ hnQ
    have ht := congrArg (fun X : Op d => X.trace.re) h
    simp only [one_mul] at hp
    have hi := (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).trace_nonneg.1
    simp only [F, trace_add, trace_smul, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, trace_zero, Complex.zero_re] at ht
    nlinarith [mul_pos hT hp, mul_nonneg (neg_nonneg.mpr hq) hi]
  refine ⟨F, hF, hnF, ?_⟩
  simp only [F, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, q]
  ring

private lemma balanced_half_effect {d : ℕ} {C : Op d} (hC : C.IsHermitian)
    (hT : 0 ≤ C.trace.re) (hFailure : ¬ C.PosDef) :
    ∃ F : Op d, F.PosSemidef ∧ F ≠ 0 ∧ F ≤ (1 / 2 : ℝ) • (1 : Op d) ∧
      (trace (C * F)).re = 0 := by
  obtain ⟨G, hG, hne, hz⟩ := raw_witness hC hT hFailure
  have ht := pair_re_pos (Matrix.PosDef.one (n := Fin d) (R := ℂ)) hG hne
  rw [one_mul] at ht
  let r : ℝ := (2 * G.trace.re)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  let H : HermitianMat (Fin d) ℂ := ⟨G, hG.isHermitian⟩
  have hh := HermitianMat.le_trace_smul_one (HermitianMat.zero_le_iff.mpr hG : 0 ≤ H)
  change G ≤ G.trace.re • (1 : Op d) at hh
  have hscale : r * G.trace.re = 1 / 2 := by
    dsimp [r]
    field_simp
  refine ⟨r • G, hG.smul hr.le, smul_ne_zero hr.ne' hne, ?_, ?_⟩
  · calc
      r • G ≤ r • (G.trace.re • (1 : Op d)) := smul_le_smul_of_nonneg_left hh hr.le
      _ = _ := by rw [smul_smul, hscale]
  · simp [trace_smul, Complex.real_smul, Complex.mul_re, hz]

private lemma trace_conj_flip {d : ℕ} {U X Y : Op d} :
    trace (X * (U * Y * U)) = trace ((U * X * U) * Y) := by
  calc
    trace (X * (U * Y * U)) = trace ((X * U * Y) * U) := by simp [mul_assoc]
    _ = trace (U * (X * U * Y)) := trace_mul_comm _ _
    _ = _ := by simp [mul_assoc]

/-- Two balanced accepting effects with a positive semidefinite residual POVM outcome. -/
def BalancedAcceptance {d : ℕ} (A B : Op d) (L : ℝ) : Prop :=
  ∃ E₀ E₁ : Op d,
    E₀.PosSemidef ∧ E₁.PosSemidef ∧ (1 - (E₀ + E₁)).PosSemidef ∧
    0 < (trace (A * E₀)).re ∧ 0 < (trace (B * E₁)).re ∧
    (trace (A * E₁)).re = L * (trace (A * E₀)).re ∧
    (trace (B * E₀)).re = L * (trace (B * E₁)).re

/-- An involutive pair admits a single balanced acceptance measurement exactly when
its scaled difference fails to be positive definite. -/
theorem accepting_effects_iff {d : ℕ} (U : Op d) (L : ℝ) (A : Op d)
    (hA : A.PosSemidef) (hcover : (A + U * A * U).PosDef) (hL : 1 ≤ L)
    (hU : Uᴴ = U) (hUU : U * U = 1) :
    BalancedAcceptance A (U * A * U) L ↔ ¬ (L • A - U * A * U).PosDef := by
  let B := U * A * U
  let C := L • A - B
  change BalancedAcceptance A B L ↔ ¬ C.PosDef
  have hconj : ∀ X : Op d, U * (U * X * U) * U = X := by
    intro X
    calc
      U * (U * X * U) * U = (U * U) * X * (U * U) := by simp [mul_assoc]
      _ = X := by rw [hUU, one_mul, mul_one]
  have hB : B.PosSemidef := by
    simpa only [hU, B] using hA.mul_mul_conjTranspose_same U
  have htraceB : B.trace = A.trace := by
    rw [show B = _ from rfl, trace_mul_comm (U * A) U, ← mul_assoc, hUU, one_mul]
  have hC : C.IsHermitian := by
    apply IsHermitian.sub _ hB.isHermitian
    exact hA.isHermitian.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint L)
  have htraceC : 0 ≤ C.trace.re := by
    have ht := hA.trace_nonneg.1
    have h := mul_nonneg (sub_nonneg.mpr hL) ht
    simp [C, trace_sub, trace_smul, Complex.real_smul, Complex.mul_re, htraceB]
    linarith
  have hp (E : Op d) : (trace (C * E)).re =
      L * (trace (A * E)).re - (trace (B * E)).re := by
    simp [C, sub_mul, trace_sub, trace_smul, Complex.real_smul,
      Complex.mul_re]
  have hs (X : Op d) (hX : X.PosSemidef) : (U * X * U).PosSemidef := by
    simpa only [hU] using hX.mul_mul_conjTranspose_same U
  have hAflip (E : Op d) : trace (A * (U * E * U)) = trace (B * E) :=
    trace_conj_flip
  have hBflip (E : Op d) : trace (B * (U * E * U)) = trace (A * E) := by
    rw [trace_conj_flip, show U * B * U = A from hconj A]
  constructor
  · rintro ⟨E₀, E₁, h₀, h₁, _, hA₀, hB₁, hA₁, hB₀⟩ hCD
    have hn₀ : E₀ ≠ 0 := by
      intro hzero
      simp [hzero] at hA₀
    have hn₁ : U * E₁ * U ≠ 0 := by
      intro hzero
      have hh := hconj E₁
      rw [hzero, mul_zero, zero_mul] at hh
      simp [← hh] at hB₁
    have hfirst := pair_re_pos hCD h₀ hn₀
    have hsecond := pair_re_pos hCD (hs E₁ h₁) hn₁
    rw [hp, hB₀] at hfirst
    rw [hp, hAflip, hBflip, hA₁] at hsecond
    linarith
  · intro hFailure
    obtain ⟨F, hF, hn, hhalf, hz⟩ := balanced_half_effect hC htraceC hFailure
    let F' := U * F * U
    have hF' : F'.PosSemidef := hs F hF
    have hhalf' : F' ≤ (1 / 2 : ℝ) • (1 : Op d) := by
      have hh := hs _ (Matrix.le_iff.mp hhalf)
      have hh0 : U * ((1 / 2 : ℝ) • (1 : Op d) - F) * U =
          (1 / 2 : ℝ) • (1 : Op d) - F' := by
        simp [F', mul_sub, sub_mul, hUU]
      rw [hh0] at hh
      exact Matrix.le_iff.mpr hh
    have htot : F + F' ≤ 1 := by
      have ht := add_le_add hhalf hhalf'
      rw [← add_smul] at ht
      norm_num at ht
      exact ht
    have hpair := pair_re_pos hcover hF hn
    change 0 < (trace ((A + B) * F)).re at hpair
    rw [add_mul, trace_add, Complex.add_re] at hpair
    rw [hp] at hz
    have hA₀ : 0 < (trace (A * F)).re := by
      have hsum : 0 < (1 + L) * (trace (A * F)).re := by
        linarith only [hpair, hz]
      exact pos_of_mul_pos_right hsum (by linarith)
    have hB₁ : 0 < (trace (B * F')).re := by
      change 0 < (trace (B * (U * F * U))).re
      rw [hBflip]
      exact hA₀
    refine ⟨F, F', hF, hF', Matrix.le_iff.mp htot, hA₀, hB₁, ?_, ?_⟩
    · change (trace (A * (U * F * U))).re = _
      rw [hAflip]
      linarith
    · change _ = L * (trace (B * (U * F * U))).re
      rw [hBflip]
      linarith

end D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
