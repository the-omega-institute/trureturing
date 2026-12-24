/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset]
   utility: none
   digest: Bounds for the scalar coefficients and matrix traces in the variance sum. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.WordCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Bounds for the scalar coefficients and matrix traces in the variance sum. -/

open Filter Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval ProbabilityTheory

set_option autoImplicit false

namespace Jadav42427
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def bernBound (p : I) : ℝ := max 1 (max |standard p True| |standard p False|)

theorem one_le_bernBound (p : I) : 1 ≤ bernBound p := le_max_left _ _

theorem abs_bernMoment_le (p : I) (a : ℕ) :
    |bernMoment p a| ≤ bernBound p ^ a := by
  have hp : 0 ≤ (p : ℝ) := p.property.1
  have hp' : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have hT : |standard p True| ≤ bernBound p := (le_max_left _ _).trans (le_max_right _ _)
  have hF : |standard p False| ≤ bernBound p := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ ≤ |(p : ℝ) * standard p True ^ a| + |(1 - (p : ℝ)) * standard p False ^ a| :=
      abs_add_le _ _
    _ = (p : ℝ) * |standard p True| ^ a + (1 - (p : ℝ)) * |standard p False| ^ a := by
      simp only [abs_mul, abs_of_nonneg hp, abs_of_nonneg hp', abs_pow]
    _ ≤ (p : ℝ) * bernBound p ^ a + (1 - (p : ℝ)) * bernBound p ^ a := by gcongr
    _ = _ := by ring

theorem abs_momentProduct_le (p : I) (a : Edge V → ℕ) :
    |momentProduct p a| ≤ bernBound p ^ (∑ e, a e) := by
  rw [momentProduct, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_bernMoment_le _ _)

theorem abs_word_pairWeight_le (p : I) {k : ℕ} (w z : Fin k → Edge V) :
    |pairWeight p (multiplicity w) (multiplicity z)| ≤ 2 * bernBound p ^ (2*k) := by
  have hw := abs_momentProduct_le p (multiplicity w)
  have hz := abs_momentProduct_le p (multiplicity z)
  have hwz := abs_momentProduct_le p (fun e ↦ multiplicity w e + multiplicity z e)
  rw [sum_multiplicity] at hw hz
  rw [sum_add_distrib, sum_multiplicity, sum_multiplicity] at hwz
  unfold pairWeight
  calc
    _ ≤ |momentProduct p (fun e ↦ multiplicity w e + multiplicity z e)| +
        |momentProduct p (multiplicity w) * momentProduct p (multiplicity z)| := abs_sub _ _
    _ ≤ bernBound p ^ (k+k) + bernBound p ^ k * bernBound p ^ k := by
      rw [abs_mul]
      exact add_le_add hwz (mul_le_mul hw hz (abs_nonneg _)
        (pow_nonneg (zero_le_one.trans (one_le_bernBound p)) _))
    _ = _ := by rw [two_mul k, pow_add]; ring

omit [Fintype V] in
theorem abs_adjEdge_apply_le_one (e : Edge V) (i j : V) : |adjEdge e i j| ≤ 1 := by
  simp only [adjEdge, Matrix.of_apply]
  split <;> norm_num

theorem abs_lapEdge_apply_le_one (e : Edge V) (i j : V) : |lapEdge e i j| ≤ 1 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_mkEdge e
  rw [lapEdge_mkEdge]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply]
  split_ifs <;> norm_num at * <;> grind

theorem abs_wordMatrix_apply_le (M : Edge V → Matrix V V ℝ)
    (hM : EdgeSupported M) (hB : ∀ e i j, |M e i j| ≤ 1) :
    ∀ {k : ℕ} (w : Fin k → Edge V) (i j : V), |wordMatrix M w i j| ≤ (2 : ℝ)^k := by
  intro k
  induction k with
  | zero =>
    intro w i j
    by_cases h : i = j <;> simp [wordMatrix, Matrix.one_apply, h]
  | succ k ih =>
    intro w i j
    let S := (w 0).val.toFinset
    have hcard : S.card = 2 := Sym2.card_toFinset_of_not_isDiag _ (w 0).property
    let f (a : V) := M (w 0) i a * wordMatrix M (fun t : Fin k ↦ w t.succ) a j
    have hp : wordMatrix M w i j = ∑ a ∈ S, f a := by
      rw [wordMatrix, Matrix.mul_apply]
      symm
      apply Finset.sum_subset (subset_univ _)
      intro a _ ha
      have hz : M (w 0) i a = 0 := by
        by_contra hn
        exact ha (Sym2.mem_toFinset.mpr (hM _ _ _ hn).2)
      simp [f, hz]
    rw [hp]
    calc
      _ ≤ ∑ a ∈ S, |f a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, (2 : ℝ)^k := Finset.sum_le_sum fun a _ ↦ by
        simp only [f, abs_mul]
        simpa only [one_mul] using
          mul_le_mul (hB _ _ _) (ih _ _ _) (abs_nonneg _) zero_le_one
      _ = _ := by simp [hcard, pow_succ, mul_comm]

theorem abs_trace_wordMatrix_le (M : Edge V → Matrix V V ℝ)
    (hM : EdgeSupported M) (hB : ∀ e i j, |M e i j| ≤ 1)
    {k : ℕ} (hk : 0 < k) (w : Fin k → Edge V) :
    |trace (wordMatrix M w)| ≤ (2 : ℝ)^(k+1) := by
  cases k with
  | zero => omega
  | succ k =>
    let S := (w 0).val.toFinset
    have hcard : S.card = 2 := Sym2.card_toFinset_of_not_isDiag _ (w 0).property
    have hs : trace (wordMatrix M w) = ∑ a ∈ S, wordMatrix M w a a := by
      unfold Matrix.trace
      symm
      apply Finset.sum_subset (subset_univ _)
      intro a _ ha
      rw [wordMatrix, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      have hz : M (w 0) a j = 0 := by
        by_contra hn
        exact ha (Sym2.mem_toFinset.mpr (hM _ _ _ hn).1)
      simp [hz]
    rw [hs]
    calc
      _ ≤ ∑ a ∈ S, |wordMatrix M w a a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, (2 : ℝ)^(k+1) :=
        Finset.sum_le_sum fun _ _ ↦ abs_wordMatrix_apply_le M hM hB w _ _
      _ = _ := by simp [hcard, pow_succ, mul_comm]

def covarianceBound (p : I) (k : ℕ) : ℝ :=
  ((2 : ℝ)^(k+1) * 2^(k+1)) * (2 * bernBound p^(2*k))

theorem abs_pair_covariance_le (p : I) (M : Edge V → Matrix V V ℝ)
    (hM : EdgeSupported M) (hB : ∀ e i j, |M e i j| ≤ 1)
    {k : ℕ} (hk : 0 < k) (w z : Fin k → Edge V) :
    |(trace (wordMatrix M w) * trace (wordMatrix M z)) *
      pairWeight p (multiplicity w) (multiplicity z)| ≤ covarianceBound p k := by
  simp only [abs_mul, covarianceBound]
  have hw := abs_trace_wordMatrix_le M hM hB hk w
  have hz := abs_trace_wordMatrix_le M hM hB hk z
  have hc := abs_word_pairWeight_le p w z
  gcongr

end
end Jadav42427
