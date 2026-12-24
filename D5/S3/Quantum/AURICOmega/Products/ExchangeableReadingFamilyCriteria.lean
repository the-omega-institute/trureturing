/- GID: D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Criteria for positive moment weights and for consistent families of marginal readings. -/

import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers

/-! Criteria for consistent families of marginal readings and for their weights.

Let `μ` be a finite measure carried by `[-1, 1]`. If `μ` gives positive mass to `(-1, 1)`, every
weight `momentWeight` of its moments is positive. Conversely, for `0 < s < N` the weight of a set of
`s` among `N` cells is positive only in this case. For `N ≥ 2` the equivalence at `s = 1` shows that
positivity of all weights forces positive mass on `(-1, 1)`. For `N = 1` this fails: the measure
with mass one half at `-1` and at `1` has the two weights one half.

A family is consistent exactly when its members are marginal readings that do not depend on the
order of the cells, and holding the last cell equal turns the reading of `N + 1` cells into the
reading of the first `N` cells. -/

open scoped Quaternion
open MeasureTheory

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers (integral_weight_pos)
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open D5.S3.Analysis.HausdorffMomentInterval (momentWeight_eq_integral)

variable {N : ℕ} {μ : Measure ℝ}
  {f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}

/-- For a finite measure carried by `[-1, 1]` that gives positive mass to `(-1, 1)`, all weights of
the sequence of moments are positive. -/
theorem momentWeight_pos [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1)
    (h0 : 0 < μ (Set.Ioo (-1) 1)) (N s : ℕ) : 0 < momentWeight (fun k => ∫ q, q ^ k ∂μ) N s := by
  have h := integral_weight_pos hμ h0 (N - s) s
  have he : ∀ q : ℝ, ((1 + q) / 2) ^ (N - s) * ((1 - q) / 2) ^ s =
      (1 / 2) ^ (N - s + s) * ((1 + q) ^ (N - s) * (1 - q) ^ s) := fun q => by
    rw [div_pow, div_pow, pow_add, one_div_pow, one_div_pow]
    ring
  simp only [he] at h
  rw [integral_const_mul, mul_pos_iff_of_pos_left (by positivity)] at h
  rw [momentWeight, momentWeight_eq_integral hμ fun _ => rfl]
  exact mul_pos (by positivity) h

/-- For a finite measure carried by `[-1, 1]` and `0 < s < N`, the weight of a set of `s` among `N`
cells is positive exactly when the measure gives positive mass to `(-1, 1)`. -/
theorem momentWeight_pos_iff [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) {s : ℕ}
    (hs : 0 < s) (hsN : s < N) :
    0 < momentWeight (fun k => ∫ q, q ^ k ∂μ) N s ↔ 0 < μ (Set.Ioo (-1) 1) := by
  refine ⟨fun h => pos_iff_ne_zero.mpr fun h0 => h.ne' ?_, fun h0 => momentWeight_pos hμ h0 N s⟩
  rw [momentWeight, momentWeight_eq_integral hμ fun _ => rfl, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [hμ, measure_eq_zero_iff_ae_notMem.mp h0] with q hq hq'
  rcases hq.1.eq_or_lt with h1 | h1
  · rw [← h1, add_neg_cancel, zero_pow (Nat.sub_pos_of_lt hsN).ne', zero_mul, Pi.zero_apply]
  · rw [le_antisymm hq.2 (not_lt.mp fun h2 => hq' ⟨h1, h2⟩), sub_self, zero_pow hs.ne', mul_zero,
      Pi.zero_apply]

/-- A family is consistent exactly when every member is a marginal reading, the members do not
depend on the order of the cells, and the reading of two configurations of `N + 1` cells that agree
in the last cell is the reading of the first `N` cells. -/
theorem isConsistentFamily_iff_last : IsConsistentFamily f ↔
    (∀ N, IsMarginalReading (f N)) ∧
      (∀ (N : ℕ) (σ : Equiv.Perm (Fin N)) (x y : Fin N → unitary ℍ[ℝ]),
        f N (x ∘ σ) (y ∘ σ) = f N x y) ∧
      ∀ (N : ℕ) (x y : Fin (N + 1) → unitary ℍ[ℝ]), x (Fin.last N) = y (Fin.last N) →
        f (N + 1) x y = f N (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
  constructor
  · intro hf
    refine ⟨hf.isMarginalReading, fun N σ x y => hf.comp_perm σ x y, fun N x y h => ?_⟩
    simpa only [Fin.succAbove_last] using hf.succ_of_eq N (Fin.last N) x y h
  · rintro ⟨hM, hσ, hl⟩
    refine ⟨hM, fun N a x y h => ?_⟩
    let σ : Equiv.Perm (Fin (N + 1)) := (finRotate (N + 1)).trans a.cycleRange.symm
    have h1 : σ (Fin.last N) = a := by simp [σ]
    have h2 : ⇑σ ∘ Fin.castSucc = a.succAbove := by
      funext b
      simp [σ, Fin.coeSucc_eq_succ]
    rw [← hσ (N + 1) σ x y, hl N _ _ (by simpa only [Function.comp_apply, h1] using h),
      Function.comp_assoc, Function.comp_assoc, h2]

end D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
