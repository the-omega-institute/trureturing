/- GID: D5/S3/Quantum/Matrix/Schur/TwoClockRankNoise
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Schur/TwoClockRankNoise
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Operator.Basic]
   utility: none
   digest: Two noisy affine operator readings separate residue ranks below a spectral floor times the gain spread divided by four. -/

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import OmegaBuild.Commands

compile_only_with_mathlib

/-!
# Rank separation from two noisy affine operator readings

At a fixed real pole, a Schur response has the form `A + s • P` with gain
`s = (x - p)⁻¹`. Differencing two readings removes the unknown visible operator.
A lower bound on the action of each residue on its range then separates ranks.
-/

namespace D5.S3.Quantum.Matrix.Schur.TwoClockRankNoise

private theorem two_clock_perturbation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B P Q Y Z : V) (s t ε : ℝ)
    (hAY : ‖A + s • P - Y‖ ≤ ε) (hBY : ‖B + s • Q - Y‖ ≤ ε)
    (hAZ : ‖A + t • P - Z‖ ≤ ε) (hBZ : ‖B + t • Q - Z‖ ≤ ε) :
    |s - t| * ‖P - Q‖ ≤ 4 * ε := by
  rw [← Real.norm_eq_abs, ← norm_smul]
  calc
    ‖(s - t) • (P - Q)‖ =
        ‖(A + s • P - Y - (B + s • Q - Y)) -
          (A + t • P - Z - (B + t • Q - Z))‖ := by
      congr 1
      rw [sub_smul, smul_sub, smul_sub]
      abel
    _ ≤ ‖A + s • P - Y - (B + s • Q - Y)‖ +
          ‖A + t • P - Z - (B + t • Q - Z)‖ := norm_sub_le _ _
    _ ≤ 4 * ε := by
      have hY := norm_sub_le (A + s • P - Y) (B + s • Q - Y)
      have hZ := norm_sub_le (A + t • P - Z) (B + t • Q - Z)
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem floor_le_norm_sub_of_finrank_lt (P Q : E →L[ℝ] E) (γ : ℝ)
    (hRank : Module.finrank ℝ P.toLinearMap.range < Module.finrank ℝ Q.toLinearMap.range)
    (hFloor : ∀ v ∈ Q.toLinearMap.range, γ * ‖v‖ ≤ ‖Q v‖) :
    γ ≤ ‖P - Q‖ := by
  let f : Q.toLinearMap.range →ₗ[ℝ] P.toLinearMap.range :=
    P.toLinearMap.rangeRestrict.comp Q.toLinearMap.range.subtype
  by_contra! hDistance
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hp : P (v : E) = 0 := congrArg Subtype.val hv
    have h := (P - Q).le_opNorm (v : E)
    have hbound : ‖Q (v : E)‖ ≤ ‖P - Q‖ * ‖(v : E)‖ := by
      simpa only [ContinuousLinearMap.sub_apply, hp, zero_sub, norm_neg] using h
    have hmul := (hFloor (v : E) v.property).trans hbound
    have hvzero : (v : E) = 0 := by
      by_contra hne
      have hvpos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hne
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hDistance hvpos)) hmul
    exact Subtype.ext hvzero
  exact (not_le_of_gt hRank) (LinearMap.finrank_le_finrank_of_injective hinj)

/-- If two affine operator responses with different ranks fit the same two readings,
then the sum of the four error allowances must cover the gain spread times the
residue floor. A positive semidefinite residue with least nonzero eigenvalue
at least `γ` satisfies the corresponding range hypothesis. -/
theorem rank_separation (A B P Q Y Z : E →L[ℝ] E) (s t γ ε : ℝ)
    (hRank : Module.finrank ℝ P.toLinearMap.range ≠ Module.finrank ℝ Q.toLinearMap.range)
    (hP : ∀ v ∈ P.toLinearMap.range, γ * ‖v‖ ≤ ‖P v‖)
    (hQ : ∀ v ∈ Q.toLinearMap.range, γ * ‖v‖ ≤ ‖Q v‖)
    (hAY : ‖A + s • P - Y‖ ≤ ε) (hBY : ‖B + s • Q - Y‖ ≤ ε)
    (hAZ : ‖A + t • P - Z‖ ≤ ε) (hBZ : ‖B + t • Q - Z‖ ≤ ε) :
    |s - t| * γ ≤ 4 * ε := by
  have hDistance : γ ≤ ‖P - Q‖ := by
    rcases lt_or_gt_of_ne hRank with h | h
    · exact floor_le_norm_sub_of_finrank_lt P Q γ h hQ
    · rw [norm_sub_rev]
      exact floor_le_norm_sub_of_finrank_lt Q P γ h hP
  exact (mul_le_mul_of_nonneg_left hDistance (abs_nonneg _)).trans
    (two_clock_perturbation A B P Q Y Z s t ε hAY hBY hAZ hBZ)

end D5.S3.Quantum.Matrix.Schur.TwoClockRankNoise
