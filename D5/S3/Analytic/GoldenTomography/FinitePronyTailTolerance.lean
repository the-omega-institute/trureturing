/- GID: D5/S3/Analytic/GoldenTomography/FinitePronyTailTolerance
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/FinitePronyTailTolerance
   mirror-E: none(waiver:uniform-error-bound-over-all-orders)
   anchors: []
   utility: none
   digest: The sharp componentwise shared error for positive-order Prony moments after adding an atom. -/
import D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Sharp tolerance for an added atom in positive-order moments -/

set_option autoImplicit false

namespace D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance

open FinitePronyHankelReconstruction

/-- A common sequence fits both positive-order moment streams within absolute error ε exactly
when ε is at least half the first-order gap. Moment zero is omitted. -/
theorem prony_tail_shared_error_iff {m : ℕ} (nodes weights : Fin m → ℝ) {w q ε : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hw : 0 ≤ w) :
    (∃ y : ℕ → ℝ, ∀ k : ℕ,
      |y k - pronyMoment nodes weights (k + 1)| ≤ ε ∧
      |y k - pronyMoment (Fin.cons q nodes) (Fin.cons w weights) (k + 1)| ≤ ε) ↔
    w * q ≤ 2 * ε := by
  have hmoment (k : ℕ) :
      pronyMoment (Fin.cons q nodes) (Fin.cons w weights) (k + 1) =
        pronyMoment nodes weights (k + 1) + w * q ^ (k + 1) := by
    simp [pronyMoment, Fin.sum_univ_succ, add_comm]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hbase, hadd⟩ := hy 0
    have hupper := (abs_le.mp hbase).2
    have hlower := (abs_le.mp hadd).1
    rw [hmoment] at hlower
    simp only [Nat.zero_add, pow_one] at hupper hlower
    linarith
  · intro ht
    refine ⟨fun k => pronyMoment nodes weights (k + 1) + w * q ^ (k + 1) / 2, fun k => ?_⟩
    have hpow : q ^ (k + 1) ≤ q := by
      calc
        q ^ (k + 1) = q ^ k * q := pow_succ q k
        _ ≤ 1 * q := mul_le_mul_of_nonneg_right (pow_le_one₀ hq₀ hq₁) hq₀
        _ = q := one_mul q
    have hnonneg : 0 ≤ w * q ^ (k + 1) := mul_nonneg hw (pow_nonneg hq₀ _)
    have hbound := (mul_le_mul_of_nonneg_left hpow hw).trans ht
    rw [hmoment]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance
