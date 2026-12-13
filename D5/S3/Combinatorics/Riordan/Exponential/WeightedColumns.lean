/- GID: D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Riordan/Exponential/WeightedColumns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted Riordan entries, their product, and symbol recovery. -/

import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Substitution

open scoped BigOperators
open PowerSeries

namespace RiordanWeighted

section Coefficients

variable {R : Type*} [CommRing R]

private theorem X_pow_dvd_mul_pow (A F : PowerSeries R)
    (hF : F.constantCoeff = 0) (k : ℕ) :
    (X : PowerSeries R) ^ k ∣ A * F ^ k :=
  dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hF) k) A

/-- Row `n` of multiplication after substitution depends only on the truncation at `n + 1`. -/
private theorem coeff_mul_subst (A F q : PowerSeries R) (hF : F.constantCoeff = 0) (n : ℕ) :
    coeff n (A * q.subst F) =
      ∑ k ∈ Finset.range (n + 1), coeff n (A * F ^ k) * coeff k q := by
  have hSubst := HasSubst.of_constantCoeff_zero' hF
  let tail : PowerSeries R := PowerSeries.mk (fun i => coeff (i + (n + 1)) q)
  have hq : q = X ^ (n + 1) * tail + (q.trunc (n + 1) : PowerSeries R) :=
    eq_X_pow_mul_shift_add_trunc (n + 1) q
  have hTail : coeff n (A * (F ^ (n + 1) * tail.subst F)) = 0 := by
    apply X_pow_dvd_iff.mp _ n (Nat.lt_succ_self n)
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (X_pow_dvd_mul_pow A F hF (n + 1)) _
  calc
    coeff n (A * q.subst F) =
        coeff n (A * ((q.trunc (n + 1) : PowerSeries R).subst F)) := by
      conv_lhs => rw [hq]
      rw [subst_add hSubst, subst_mul hSubst, subst_pow hSubst, subst_X hSubst,
        mul_add, map_add, hTail, zero_add]
    _ = ∑ k ∈ Finset.range (n + 1), coeff n (A * F ^ k) * coeff k q := by
      rw [subst_coe hSubst, Polynomial.aeval_def, eval₂_trunc_eq_sum_range,
        PowerSeries.algebraMap_eq, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show A * (C (coeff k q) * F ^ k) = A * F ^ k * C (coeff k q) by ac_rfl,
        coeff_mul_C]

end Coefficients

variable {K : Type*} [Field K]

/-- He’s weighted entry in row `n` and column `k`. -/
noncomputable def entry (w : ℕ → K) (A F : PowerSeries K) (n k : ℕ) : K :=
  (w n / w k) * coeff n (A * F ^ k)

/-- The sequence represented by a series in the generating basis `X^n / w n`. -/
private noncomputable def weightedCoeff (w : ℕ → K) (q : PowerSeries K) (n : ℕ) : K :=
  w n * coeff n q
private theorem entry_mul_weightedCoeff (w : ℕ → K) (hw : ∀ n, w n ≠ 0)
    (A F q : PowerSeries K) (n k : ℕ) :
    entry w A F n k * weightedCoeff w q k =
      w n * (coeff n (A * F ^ k) * coeff k q) := by
  calc
    _ = (w n / w k * w k) * (coeff n (A * F ^ k) * coeff k q) := by
      unfold entry weightedCoeff
      ac_rfl
    _ = _ := by rw [div_mul_cancel₀ _ (hw k)]

/-- Finite row action for the weighted array of `(A, F)`. -/
private theorem weighted_action (w : ℕ → K) (hw : ∀ n, w n ≠ 0)
    (A F q : PowerSeries K) (hF : F.constantCoeff = 0) (n : ℕ) :
    weightedCoeff w (A * q.subst F) n =
      ∑ k ∈ Finset.range (n + 1), entry w A F n k * weightedCoeff w q k := by
  rw [weightedCoeff, coeff_mul_subst A F q hF n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (entry_mul_weightedCoeff w hw A F q n k).symm

/-- Columns `0` and `1` determine `(A, F)` when `A` is a unit. -/
theorem entry_injective (w : ℕ → K) (hw : ∀ n, w n ≠ 0)
    {A F B G : PowerSeries K} (hA : IsUnit A)
    (h : entry w A F = entry w B G) : A = B ∧ F = G := by
  have hcol (k : ℕ) : A * F ^ k = B * G ^ k := by
    apply PowerSeries.ext
    intro n
    exact mul_left_cancel₀ (div_ne_zero (hw n) (hw k)) (congrFun (congrFun h n) k)
  have hAB : A = B := by simpa only [pow_zero, mul_one] using hcol 0
  have hAF : A * F = A * G := by simpa only [pow_one, ← hAB] using hcol 1
  exact ⟨hAB, hA.mul_right_injective hAF⟩

private theorem entry_eq_weightedCoeff_mul_inv (w : ℕ → K) (A F : PowerSeries K) (n k : ℕ) :
    entry w A F n k = weightedCoeff w (A * F ^ k) n * (w k)⁻¹ := by
  rw [entry, weightedCoeff, div_eq_mul_inv, mul_right_comm]

/-- The product uses the paper’s order `(A * B(F), G(F))`. -/
theorem entry_mul_range (w : ℕ → K) (hw : ∀ n, w n ≠ 0)
    (A F B G : PowerSeries K) (hF : F.constantCoeff = 0) (n k : ℕ) :
    entry w (A * B.subst F) (G.subst F) n k =
      ∑ j ∈ Finset.range (n + 1), entry w A F n j * entry w B G j k := by
  have hSubst := HasSubst.of_constantCoeff_zero' hF
  have h := weighted_action w hw A F (B * G ^ k) hF n
  rw [subst_mul hSubst, subst_pow hSubst, ← mul_assoc] at h
  calc
    _ = weightedCoeff w ((A * B.subst F) * (G.subst F) ^ k) n * (w k)⁻¹ :=
      entry_eq_weightedCoeff_mul_inv w _ _ n k
    _ = (∑ j ∈ Finset.range (n + 1), entry w A F n j * weightedCoeff w (B * G ^ k) j) *
          (w k)⁻¹ := by rw [h]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [entry_eq_weightedCoeff_mul_inv w B G j k, mul_assoc]
end RiordanWeighted
