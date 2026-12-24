/- GID: D5/S3/Quantum/AURICOmega/Products/TwoCellReadingClassification
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/TwoCellReadingClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The marginal readings of two unit-quaternion cells are the family with |eps| <= 1. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
import D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
import D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity

/-! Classification of the joint readings of two unit-quaternion cells.

A real function of two pairs of unit quaternions is invariant under two-sided translation, has
nonnegative finite Gram forms and reads a pair that differs from the pair of ones in one cell as
that cell alone exactly when it is the joint reading `k₁ k₂ + ε (1 - k₁) (1 - k₂)` for some
`-1 ≤ ε ≤ 1`. The parameter is the value on the joint flip, so it is unique. This identifies the
marginal readings of two cells with the family whose Gram forms, least values and feature ranks
are computed in the modules on the joint reading. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity (kappa_mul_mul)
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank

/-- The parameter of a joint reading is its value on the joint flip, so it is determined by the
reading. -/
private theorem eq_of_reading_eq {ε ε' : ℝ} (h : reading ε = reading ε') : ε = ε' := by
  have h₁ := reading_neg_neg ε (1, 1)
  rw [h] at h₁
  exact h₁.symm.trans (reading_neg_neg ε' (1, 1))

/-- The four sets of two cells. -/
private theorem univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
  decide

/-- A function of two pairs of unit quaternions is a joint reading with a unique parameter
`-1 ≤ ε ≤ 1` if and only if it is invariant under two-sided translation, has nonnegative finite
Gram forms, and reads a pair that differs from the pair of ones in one cell as that cell alone. -/
theorem existsUnique_reading_iff
    (κ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → unitary ℍ[ℝ] × unitary ℍ[ℝ] → ℝ) :
    (∃! ε : ℝ, (-1 ≤ ε ∧ ε ≤ 1) ∧ κ = reading ε) ↔
      (∀ g h x y : unitary ℍ[ℝ] × unitary ℍ[ℝ], κ (g * x * h) (g * y * h) = κ x y) ∧
        (∀ (n : ℕ) (p : Fin n → unitary ℍ[ℝ] × unitary ℍ[ℝ]) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * κ (p i) (p j)) ∧
        (∀ v : unitary ℍ[ℝ], κ 1 (v, 1) = quaternionModel.kappa 1 v) ∧
        ∀ v : unitary ℍ[ℝ], κ 1 (1, v) = quaternionModel.kappa 1 v := by
  constructor
  · rintro ⟨ε, ⟨hε, rfl⟩, -⟩
    refine ⟨fun g h x y => ?_, (gram_nonneg_iff ε).mpr hε, fun v => ?_, fun v => ?_⟩
    · simp only [reading, Prod.fst_mul, Prod.snd_mul, kappa_mul_mul]
    · simp only [reading, Prod.fst_one, Prod.snd_one, quaternionModel.kappa_self]
      ring
    · simp only [reading, Prod.fst_one, Prod.snd_one, quaternionModel.kappa_self]
      ring
  · rintro ⟨hT, hG, hM₁, hM₂⟩
    let κ' : (Fin 2 → unitary ℍ[ℝ]) → (Fin 2 → unitary ℍ[ℝ]) → ℝ :=
      fun x y => κ (x 0, x 1) (y 0, y 1)
    have hκ' : IsMarginalReading κ' := by
      refine ⟨fun g h x y => hT (g 0, g 1) (h 0, h 1) (x 0, x 1) (y 0, y 1),
        fun n p c => hG n (fun i => (p i 0, p i 1)) c, ?_⟩
      intro a v
      have h1 : ((1 : unitary ℍ[ℝ]), (1 : unitary ℍ[ℝ])) = 1 := rfl
      fin_cases a
      · simpa [κ', h1] using hM₁ v
      · simpa [κ', h1] using hM₂ v
    obtain ⟨c, ⟨hc, hκ⟩, -⟩ := (isMarginalReading_iff κ').mp hκ'
    have e₀ := hc.sum_mem 0
    have e₁ := hc.sum_mem 1
    have e₂ := hc.sum_notMem 0
    have e₃ := hc.sum_notMem 1
    simp only [Finset.sum_filter, univ_finset_fin_two] at e₀ e₁ e₂ e₃
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at e₀ e₁ e₂ e₃
    simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert, Fin.isValue,
      zero_ne_one, one_ne_zero, or_true, or_false, ite_true, ite_false,
      not_true_eq_false, not_false_eq_true] at e₀ e₁ e₂ e₃
    have n₀ := hc.nonneg ∅
    have n₁ := hc.nonneg {0}
    have c₀ : c {0} = 1 / 2 - c ∅ := by linarith
    have c₁ : c {1} = 1 / 2 - c ∅ := by linarith
    have c₀₁ : c {0, 1} = c ∅ := by linarith
    have hread : κ = reading (4 * c ∅ - 1) := by
      funext p q
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨q₁, q₂⟩ := q
      have h := congrFun (congrFun hκ ![p₁, p₂]) ![q₁, q₂]
      change κ (p₁, p₂) (q₁, q₂) = _ at h
      rw [h, mixture, univ_finset_fin_two, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.prod_empty, Finset.prod_singleton, Finset.prod_singleton,
        Finset.prod_pair (by decide), reading_eq_inner, c₀, c₁, c₀₁]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨4 * c ∅ - 1, ⟨⟨by linarith, by linarith⟩, hread⟩, fun ε' hε' => ?_⟩
    exact eq_of_reading_eq (hε'.2.symm.trans hread)

end D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification
