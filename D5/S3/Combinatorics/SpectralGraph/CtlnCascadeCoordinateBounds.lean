/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Bounds for the CTLN cascade denominator and the coordinates of a unit-forced solution. -/

import D5.S3.Combinatorics.SpectralGraph.CtlnCascade
import D5.S3.Combinatorics.SpectralGraph.CtlnCascadeFactors
import D5.S3.Zeros.SeparatedComplexProduct
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The separated frequencies bound the denominator on the left half-plane.
For bounded shifts, the forced coordinate identity and the level recurrence
then control every coordinate of the cascade solution.
-/

namespace CtlnCascadeDenominator
open scoped BigOperators Polynomial
open Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (U cascadeE cascadeP)
open CtlnCascadeFactorization (cascadeScale)

/-- The frequencies in the ratio brackets give a denominator bound throughout the left half-plane. -/
theorem cascadeP_denominator_bound (k : ℕ) (hk : 3 ≤ k) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    ∃ ω : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ω i ^ 2 ∧
        ω i ^ 2 < (5 / 4 : ℝ) * cascadeScale k i) ∧
      cascadeE k = (∏ i, (X ^ 2 + C ((ω i ^ 2 : ℝ) : ℂ))) ∧
      ∀ t : ℂ, t.re ≤ -(1 / (k : ℝ)) →
        (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L) ≤
          ‖(cascadeP k).eval t‖ := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  obtain ⟨ρ, ω, hbracket, hsqrt, hω, hgap, hL, hlinear⟩ :=
    CtlnCascadeFrequencyBounds.cascadeE_frequency_bounds k hk
  have hkpos : 0 < k := by omega
  have hstep (i j : Fin k) (hij : j.val = i.val + 1) : 16 * ω i < ω j := by
    have hj := j.isLt
    have hi : i.val + 1 < k := by omega
    have heq : (⟨i.val + 1, hi⟩ : Fin k) = j := Fin.ext hij.symm
    simpa only [heq] using hgap i hi
  let c := SeparatedComplexProduct.center ω
  have hcenters : cascadeE k = ∏ p : Fin k × Bool, (X - C (c p)) := by
    rw [hlinear, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  have hquadratic : cascadeE k = ∏ i, (X ^ 2 + C ((ω i ^ 2 : ℝ) : ℂ)) := by
    rw [hlinear]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsq : ((ω i : ℂ) * Complex.I) ^ 2 = -((ω i ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_neg_one]
    calc
      _ = X ^ 2 - C ((ω i : ℂ) * Complex.I) ^ 2 := by
        rw [Polynomial.C_neg]
        ring
      _ = _ := by rw [← Polynomial.C_pow, hsq, Polynomial.C_neg, sub_neg_eq_add]
  refine ⟨ω, fun i => ?_, hquadratic, ?_⟩
  · rw [(hsqrt i).2]
    exact hbracket i
  · intro t ht
    have heval : (cascadeE k).eval t =
        ∏ i : Fin k, (t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ)) := by
      rw [hcenters]
      simp only [eval_prod, eval_sub, eval_X, eval_C]
      exact SeparatedComplexProduct.prod_sub_center_eq ω t
    have hprod :
        (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) ≤
          ‖(cascadeE k).eval t‖ := by
      rw [heval]
      exact SeparatedComplexProduct.norm_prod_lower_bound hkpos ω L hω hL hstep t ht
    have hcard : Fintype.card (Fin k × Bool) = 2 * k := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
    have hre (p : Fin k × Bool) : (c p).re = 0 := by
      rcases p with ⟨i, b⟩
      cases b <;> simp [c, SeparatedComplexProduct.center, Complex.neg_re]
    have hsep (p q : Fin k × Bool) (hpq : p ≠ q) : 8 < ‖c p - c q‖ :=
      SeparatedComplexProduct.center_separated ω hω hstep hpq
    have hpert : ‖(cascadeE k).eval t‖ / 4 ≤ ‖(cascadeP k).eval t‖ := by
      unfold cascadeP
      rw [hcenters]
      simpa only [one_div] using
        (SeparatedComplexLogDerivative.bounds hkpos hcard c t hre hsep ht).2
    have hdenom :
        (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L = ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) * 4 := by
      rw [pow_succ]
      ring
    rw [hdenom, ← div_div]
    exact (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 4)).trans hpert

end CtlnCascadeDenominator

namespace CtlnCascadeSuffixEstimate
open scoped BigOperators Polynomial
open Finset Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (U cascadeE cascadeP)
open CtlnCascadeFactorization (cascadeScale)

/-- The lower radius bracket suffices to bound every normalized cascade suffix. -/
private theorem normalized_suffix_le (k : ℕ) (hk : 0 < k) (ω : Fin k → ℝ)
    (hbracket : ∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ω i ^ 2)
    (t : ℂ) (ℓ : ℕ) :
    (∏ j ∈ Ioc ℓ (k - 1), ‖(U k j : ℂ) / t ^ 2‖) ≤
      (4 / 3 : ℝ) ^ k * ∏ i : Fin k, max 1 (ω i ^ 2 / ‖t‖ ^ 2) := by
  classical
  let s : Finset ℕ := Ioc ℓ (k - 1)
  let q (i : Fin k) : ℝ := max 1 (ω i ^ 2 / ‖t‖ ^ 2)
  let g (i : Fin k) : ℝ := (4 / 3 : ℝ) * q i
  have hq (i : Fin k) : 1 ≤ q i := le_max_left _ _
  have hg (i : Fin k) : 1 ≤ g i := by
    calc
      1 ≤ (4 / 3 : ℝ) := by norm_num
      _ = (4 / 3 : ℝ) * 1 := (mul_one _).symm
      _ ≤ g i := mul_le_mul_of_nonneg_left (hq i) (by norm_num)
  have hfull : (∏ i : Fin k, g i) = (4 / 3 : ℝ) ^ k * ∏ i : Fin k, q i := by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (∏ j ∈ s, ‖(U k j : ℂ) / t ^ 2‖) ≤ (4 / 3 : ℝ) ^ k * ∏ i : Fin k, q i
  rw [← hfull]
  by_cases hempty : k - 1 ≤ ℓ
  · have hs : s = ∅ := Finset.Ioc_eq_empty_of_le hempty
    rw [hs, Finset.prod_empty]
    exact Finset.one_le_prod₀ fun i _ => hg i
  -- The paper uses the one-based frequency j + 1, which has Fin value j.
  let shift (j : ℕ) : Fin k := if hj : j < k then ⟨j, hj⟩ else ⟨0, hk⟩
  have hbounds {j : ℕ} (hj : j ∈ s) : 0 < j ∧ j < k := by
    have h := Finset.mem_Ioc.mp (show j ∈ Ioc ℓ (k - 1) from hj)
    omega
  have hshift {j : ℕ} (hj : j ∈ s) : (shift j).val = j := by
    simp [shift, (hbounds hj).2]
  have hinj : Set.InjOn shift (↑s : Set ℕ) := by
    intro a ha b hb hab
    calc
      a = (shift a).val := (hshift (Finset.mem_coe.mp ha)).symm
      _ = (shift b).val := congrArg Fin.val hab
      _ = b := hshift (Finset.mem_coe.mp hb)
  refine Finset.prod_le_prod_of_injOn₀ (t := Finset.univ) shift hinj
    (Finset.subset_univ _) ?_ (fun j _ => norm_nonneg _) (fun i _ _ => hg i)
  intro j hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (hbounds hj).1
  have hratio : (1 : ℝ) ≤ ((j : ℝ) + 1) / (j : ℝ) :=
    (le_div_iff₀ hjpos).2 (by linarith)
  have hscale : (U k j : ℝ) ≤ cascadeScale k j := by
    rw [cascadeScale, ite_eq_right (Nat.ne_of_gt (hbounds hj).1)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg (U k j))
  have hω := hbracket (shift j)
  change (3 / 4 : ℝ) * cascadeScale k (shift j).val < ω (shift j) ^ 2 at hω
  rw [hshift hj] at hω
  have hU : (U k j : ℝ) ≤ (4 / 3 : ℝ) * ω (shift j) ^ 2 := by
    linarith only [hscale, hω]
  calc
    ‖(U k j : ℂ) / t ^ 2‖ = (U k j : ℝ) / ‖t‖ ^ 2 := by
      rw [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast]
    _ ≤ ((4 / 3 : ℝ) * ω (shift j) ^ 2) / ‖t‖ ^ 2 :=
      div_le_div_of_nonneg_right hU (sq_nonneg ‖t‖)
    _ = (4 / 3 : ℝ) * (ω (shift j) ^ 2 / ‖t‖ ^ 2) := mul_div_assoc _ _ _
    _ ≤ g (shift j) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- The denominator bound and all suffix bounds use the same frequency family. -/
private theorem cascadeP_denominator_and_suffix_bound (k : ℕ) (hk : 3 ≤ k) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    ∃ ω : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ω i ^ 2 ∧
        ω i ^ 2 < (5 / 4 : ℝ) * cascadeScale k i) ∧
      cascadeE k = (∏ i, (X ^ 2 + C ((ω i ^ 2 : ℝ) : ℂ))) ∧
      (∀ t : ℂ, t.re ≤ -(1 / (k : ℝ)) →
        (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L) ≤
          ‖(cascadeP k).eval t‖) ∧
      (∀ (t : ℂ) (ℓ : ℕ),
        (∏ j ∈ Ioc ℓ (k - 1), ‖(U k j : ℂ) / t ^ 2‖) ≤
          (4 / 3 : ℝ) ^ k * ∏ i : Fin k, max 1 (ω i ^ 2 / ‖t‖ ^ 2)) := by
  dsimp only
  obtain ⟨ω, hbracket, hfactor, hdenom⟩ :=
    CtlnCascadeDenominator.cascadeP_denominator_bound k hk
  exact ⟨ω, hbracket, hfactor, hdenom,
    normalized_suffix_le k (by omega) ω (fun i => (hbracket i).1)⟩

end CtlnCascadeSuffixEstimate

namespace CtlnCascadeNodeOneBound
open scoped BigOperators Polynomial
open Finset
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex M R U W₀ cascadeP cascadeShift cascade_resolvent_coordinate nodeOne)

/-- The bound on the vertex-one coordinate of a unit-forced cascade solution for
`t.re ≤ -1 / k` and `‖t‖ ≤ L`. -/
private theorem cascade_resolvent_nodeOne_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ (32 : ℝ) ^ k * L ^ 4 := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  change ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ (32 : ℝ) ^ k * L ^ 4
  intro htL
  let a : ℝ := ‖t‖
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk₁
  have ha_lower : 1 / (k : ℝ) ≤ a := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ a := Complex.abs_re_le_norm t
  -- The half-plane keeps t and every power of its norm away from zero.
  have ha : 0 < a := (div_pos zero_lt_one hkpos).trans_le ha_lower
  have ht_ne : t ≠ 0 := norm_pos_iff.mp ha
  have ha_sq : 0 < a ^ 2 := pow_pos ha _
  have ha_mul : 1 ≤ a * (k : ℝ) := (div_le_iff₀ hkpos).mp ha_lower
  have hinv : ‖t⁻¹‖ ≤ (k : ℝ) := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ ha).2 (by simpa only [mul_comm] using ha_mul)
  have huNat : 0 < U k (k - 1) := by
    unfold U M W₀
    have hR : 0 < R := by norm_num [R]
    exact mul_pos (mul_pos (pow_pos hR _) (mul_pos hR (Nat.lcmUpto_pos _))) (pow_pos hR _)
  have hu : (1 : ℝ) ≤ (U k (k - 1) : ℝ) :=
    by exact_mod_cast (show 1 ≤ U k (k - 1) from huNat)
  have hL : 16 * (k : ℝ) ^ 2 ≤ L := by
    change 16 * (k : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) (sq_nonneg (k : ℝ)))
  have hLpos : 0 < L :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (pow_pos hkpos 2)).trans_le hL
  let D : ℝ := (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L
  have hD : 0 < D :=
    mul_pos (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 4) _) (pow_pos hkpos _)) hLpos

  obtain ⟨ω, _, _, hdenom, hsuffix⟩ :=
    CtlnCascadeSuffixEstimate.cascadeP_denominator_and_suffix_bound k hk
  let Q : ℝ := ∏ i : Fin k, max 1 (ω i ^ 2 / a ^ 2)
  have hQ₁ : 1 ≤ Q := Finset.one_le_prod₀ fun _ _ => le_max_left _ _
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one hQ₁
  -- Extract one factor of a² from each of the k denominator factors.
  have hprod : (∏ i : Fin k, max (a ^ 2) (ω i ^ 2)) = a ^ (2 * k) * Q := by
    calc
      _ = ∏ i : Fin k, a ^ 2 * max 1 (ω i ^ 2 / a ^ 2) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        symm
        rw [mul_max_of_nonneg _ _ ha_sq.le, mul_one,
          mul_comm (a ^ 2) (ω i ^ 2 / a ^ 2), div_mul_cancel₀ _ ha_sq.ne']
      _ = a ^ (2 * k) * Q := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul]

  let coefficient : ℂ := (cascadeP k).eval t / t ^ (2 * k - 2)
  let suffix (ℓ : ℕ) : ℂ := ∏ j ∈ Ioc ℓ (k - 1), (U k j : ℂ) / t ^ 2
  let suffixSum : ℂ := ∑ ℓ ∈ Icc 1 (k - 1), suffix ℓ
  let numerator : ℂ := t + (1 + t⁻¹) * suffixSum
  have hcoordinate : coefficient * x (nodeOne k) = numerator :=
    cascade_resolvent_coordinate k hk t ht_ne x hx
  have hcoordinateNorm : ‖coefficient‖ * ‖x (nodeOne k)‖ = ‖numerator‖ := by
    simpa only [Complex.norm_mul] using congrArg (fun z : ℂ => ‖z‖) hcoordinate

  have hdenom' : (a ^ (2 * k) * Q) / D ≤ ‖(cascadeP k).eval t‖ := by
    rw [← hprod]
    exact hdenom t ht
  have ha_pow : 0 < a ^ (2 * k - 2) := pow_pos ha _
  have hcoefficient_mul :
      ‖coefficient‖ * a ^ (2 * k - 2) = ‖(cascadeP k).eval t‖ := by
    dsimp only [coefficient]
    rw [Complex.norm_div, Complex.norm_pow]
    exact div_mul_cancel₀ _ ha_pow.ne'
  have hcoefficient : a ^ 2 * Q ≤ ‖coefficient‖ * D := by
    apply le_of_mul_le_mul_right _ ha_pow
    calc
      (a ^ 2 * Q) * a ^ (2 * k - 2) = a ^ (2 * k) * Q := by
        rw [mul_right_comm, ← pow_add, show 2 + (2 * k - 2) = 2 * k by omega]
      _ ≤ ‖(cascadeP k).eval t‖ * D := (div_le_iff₀ hD).mp hdenom'
      _ = (‖coefficient‖ * a ^ (2 * k - 2)) * D :=
        congrArg (fun r : ℝ => r * D) hcoefficient_mul.symm
      _ = (‖coefficient‖ * D) * a ^ (2 * k - 2) := mul_right_comm _ _ _

  have hterm (ℓ : ℕ) : ‖suffix ℓ‖ ≤ (4 / 3 : ℝ) ^ k * Q := by
    dsimp only [suffix]
    rw [Complex.norm_prod]
    exact hsuffix t ℓ
  have hsum : ‖suffixSum‖ ≤ (k : ℝ) * ((4 / 3 : ℝ) ^ k * Q) := by
    have hcard : ((Icc 1 (k - 1)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show (Icc 1 (k - 1)).card ≤ k by rw [Nat.card_Icc]; omega)
    calc
      ‖suffixSum‖ ≤ ∑ ℓ ∈ Icc 1 (k - 1), ‖suffix ℓ‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ ∈ Icc 1 (k - 1), (4 / 3 : ℝ) ^ k * Q :=
        Finset.sum_le_sum fun ℓ _ => hterm ℓ
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (pow_nonneg (by norm_num) _) hQ.le)
  have hforce : ‖(1 : ℂ) + t⁻¹‖ ≤ 1 + (k : ℝ) := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖t⁻¹‖ := norm_add_le _ _
      _ ≤ _ := by simpa only [norm_one] using add_le_add (le_refl _) hinv
  have hlevels : (1 + (k : ℝ)) * (k : ℝ) ≤ L := by
    refine le_trans ?_ hL
    nlinarith only [mul_nonneg hkpos.le (sub_nonneg.mpr hk₁), sq_nonneg (k : ℝ)]
  have hbase : (4 / 3 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have htwoQ : 1 ≤ (2 : ℝ) ^ k * Q := by
    simpa only [one_mul] using
      mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ k)
        hQ₁ zero_le_one (pow_nonneg (by norm_num) _)
  have hnum : ‖numerator‖ ≤ 2 * L * (2 : ℝ) ^ k * Q := by
    have hQbase : 0 ≤ (4 / 3 : ℝ) ^ k * Q :=
      mul_nonneg (pow_nonneg (by norm_num) _) hQ.le
    calc
      ‖numerator‖ ≤ a + ‖(1 : ℂ) + t⁻¹‖ * ‖suffixSum‖ := by
        dsimp only [numerator, a]
        simpa only [Complex.norm_mul] using norm_add_le t ((1 + t⁻¹) * suffixSum)
      _ ≤ L + (1 + (k : ℝ)) * ((k : ℝ) * ((4 / 3 : ℝ) ^ k * Q)) :=
        add_le_add htL (mul_le_mul hforce hsum (norm_nonneg _) (add_nonneg zero_le_one hkpos.le))
      _ = L + ((1 + (k : ℝ)) * (k : ℝ)) * ((4 / 3 : ℝ) ^ k * Q) :=
        congrArg (fun r : ℝ => L + r) (mul_assoc _ _ _).symm
      _ ≤ L + L * ((4 / 3 : ℝ) ^ k * Q) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hlevels hQbase)
      _ ≤ L * ((2 : ℝ) ^ k * Q) + L * ((2 : ℝ) ^ k * Q) := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left htwoQ hLpos.le
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase hQ.le) hLpos.le
      _ = 2 * L * (2 : ℝ) ^ k * Q := by ring

  -- Cancel the common positive frequency product before bounding the inverse radius.
  have hcancel : a ^ 2 * ‖x (nodeOne k)‖ ≤ 2 * L * (2 : ℝ) ^ k * D := by
    apply le_of_mul_le_mul_right _ hQ
    calc
      (a ^ 2 * ‖x (nodeOne k)‖) * Q = (a ^ 2 * Q) * ‖x (nodeOne k)‖ :=
        mul_right_comm _ _ _
      _ ≤ (‖coefficient‖ * D) * ‖x (nodeOne k)‖ :=
        mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _)
      _ = ‖numerator‖ * D := by rw [mul_right_comm, hcoordinateNorm]
      _ ≤ (2 * L * (2 : ℝ) ^ k * Q) * D := mul_le_mul_of_nonneg_right hnum hD.le
      _ = (2 * L * (2 : ℝ) ^ k * D) * Q := mul_right_comm _ _ _
  have ha_inv_sq : 1 ≤ (k : ℝ) ^ 2 * a ^ 2 := by
    have hs := pow_le_pow_left₀ zero_le_one ha_mul 2
    simpa only [one_pow, mul_pow, mul_comm (a ^ 2) ((k : ℝ) ^ 2)] using hs
  have hbudget : 8 * (k : ℝ) ^ 4 ≤ L ^ 2 := by
    have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
      (sq_nonneg (k : ℝ))) hL 2
    nlinarith only [hs, sq_nonneg ((k : ℝ) ^ 2)]
  have hpowers : (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) = 4 * (8 : ℝ) ^ k := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, show (2 : ℝ) * 4 = 8 by norm_num, mul_comm]
  calc
    ‖x (nodeOne k)‖ ≤ ((k : ℝ) ^ 2 * a ^ 2) * ‖x (nodeOne k)‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha_inv_sq (norm_nonneg _)
    _ = (k : ℝ) ^ 2 * (a ^ 2 * ‖x (nodeOne k)‖) := mul_assoc _ _ _
    _ ≤ (k : ℝ) ^ 2 * (2 * L * (2 : ℝ) ^ k * D) :=
      mul_le_mul_of_nonneg_left hcancel (sq_nonneg (k : ℝ))
    _ = ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * (2 * (k : ℝ) ^ 4 * L ^ 2) := by
      dsimp only [D]
      ring
    _ = (8 : ℝ) ^ k * ((8 * (k : ℝ) ^ 4) * L ^ 2) := by
      rw [hpowers]
      ring
    _ ≤ (8 : ℝ) ^ k * (L ^ 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbudget (sq_nonneg L))
        (pow_nonneg (by norm_num) _)
    _ = (8 : ℝ) ^ k * L ^ 4 := by ring
    _ ≤ (32 : ℝ) ^ k * L ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (pow_nonneg hLpos.le _)

end CtlnCascadeNodeOneBound

namespace MonotoneRecurrenceBound

/-- Two endpoint bounds control a recurrence whose multiplier norms are nondecreasing.
The recurrence and forcing are needed only on `[2, k - 1]`. -/
private theorem norm_le_of_monotone_recurrence {A : Type*} [SeminormedRing A] [NormMulClass A]
    {k : ℕ} {B : ℝ} {r s f : ℕ → A}
    (hmono : MonotoneOn (fun j => ‖r j‖) (Set.Icc 2 (k - 1)))
    (hrec : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → s j = r j * s (j - 1) + f j)
    (hforcing : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → ‖f j‖ ≤ B)
    (hleft : ‖s 1‖ ≤ B) (hright : ‖s (k - 1)‖ ≤ B) :
    ∀ ⦃j⦄, j ∈ Set.Icc 1 (k - 1) → ‖s j‖ ≤ (k : ℝ) * B := by
  classical
  intro j hj
  obtain ⟨hj_left, hj_right⟩ := Set.mem_Icc.mp hj
  have hB : 0 ≤ B := (norm_nonneg _).trans hleft
  have hfirst_le : 1 ≤ k - 1 := hj_left.trans hj_right
  -- Include the left endpoint even if every recurrence multiplier has norm above one.
  let eligible (i : ℕ) : Prop := i = 1 ∨ (2 ≤ i ∧ ‖r i‖ ≤ 1)
  let m := Nat.findGreatest eligible (k - 1)
  have hfirst : eligible 1 := Or.inl rfl
  have hm_left : 1 ≤ m := Nat.le_findGreatest hfirst_le hfirst
  have hm_right : m ≤ k - 1 := Nat.findGreatest_le (P := eligible) _
  have hm_eligible : eligible m := Nat.findGreatest_spec hfirst_le hfirst
  have hsmall {i : ℕ} (hi : 2 ≤ i) (him : i ≤ m) : ‖r i‖ ≤ 1 := by
    rcases hm_eligible with hm_eq | ⟨hm_two, hm_norm⟩
    · omega
    · exact (hmono ⟨hi, him.trans hm_right⟩ ⟨hm_two, hm_right⟩ him).trans hm_norm
  have hlarge {i : ℕ} (hmi : m < i) (hi : i ≤ k - 1) : 1 < ‖r i‖ := by
    have hnot : ¬ eligible i := Nat.findGreatest_is_greatest hmi hi
    exact lt_of_not_ge (fun h => hnot (Or.inr ⟨by omega, h⟩))
  have hforward_step {i : ℕ} (hi : i ∈ Set.Icc 2 (k - 1)) (hri : ‖r i‖ ≤ 1) :
      ‖s i‖ ≤ ‖s (i - 1)‖ + B := calc
    ‖s i‖ = ‖r i * s (i - 1) + f i‖ := by rw [hrec hi]
    _ ≤ ‖r i‖ * ‖s (i - 1)‖ + ‖f i‖ := by
      simpa only [norm_mul] using norm_add_le (r i * s (i - 1)) (f i)
    _ ≤ ‖s (i - 1)‖ + B :=
      add_le_add (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hri (norm_nonneg (s (i - 1)))) (hforcing hi)
  have hbackward_step {i : ℕ} (hi : i ∈ Set.Icc 2 (k - 1)) (hri : 1 ≤ ‖r i‖) :
      ‖s (i - 1)‖ ≤ ‖s i‖ + B := by
    have heq : s i - f i = r i * s (i - 1) := by
      rw [hrec hi, add_sub_cancel_right]
    calc
      ‖s (i - 1)‖ ≤ ‖r i‖ * ‖s (i - 1)‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hri (norm_nonneg (s (i - 1)))
      _ = ‖s i - f i‖ := by rw [heq, norm_mul]
      _ ≤ ‖s i‖ + B := (norm_sub_le _ _).trans (add_le_add le_rfl (hforcing hi))
  have hforward (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : ‖s i‖ ≤ (i : ℝ) * B := by
    revert him
    refine Nat.le_induction (m := 1) (P := fun n _ => n ≤ m → ‖s n‖ ≤ (n : ℝ) * B)
      ?_ ?_ i hi
    · intro _
      simpa only [Nat.cast_one, one_mul] using hleft
    · intro n hn ih hn_succ
      have hstep := hforward_step
        (i := n + 1) ⟨by omega, hn_succ.trans hm_right⟩ (hsmall (by omega) hn_succ)
      calc
        ‖s (n + 1)‖ ≤ ‖s n‖ + B := by simpa only [Nat.add_sub_cancel] using hstep
        _ ≤ (n : ℝ) * B + B := add_le_add (ih (by omega)) le_rfl
        _ = ((n + 1 : ℕ) : ℝ) * B := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hbackward (i : ℕ) (hi : i ≤ k - 1) (hmi : m ≤ i) :
      ‖s i‖ ≤ ((k - i : ℕ) : ℝ) * B := by
    revert hmi
    refine Nat.decreasingInduction
      (motive := fun n _ => m ≤ n → ‖s n‖ ≤ ((k - n : ℕ) : ℝ) * B) ?_ ?_ hi
    · intro n hn ih hmn
      have hn_succ : n + 1 ≤ k - 1 := hn
      have hstep := hbackward_step
        (i := n + 1) ⟨by omega, hn_succ⟩ (hlarge (by omega) hn_succ).le
      have hdist : k - n = (k - (n + 1)) + 1 := by omega
      calc
        ‖s n‖ ≤ ‖s (n + 1)‖ + B := by simpa only [Nat.add_sub_cancel] using hstep
        _ ≤ ((k - (n + 1) : ℕ) : ℝ) * B + B := add_le_add (ih (by omega)) le_rfl
        _ = ((k - n : ℕ) : ℝ) * B := by
          rw [hdist, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · intro _
      have hdist : k - (k - 1) = 1 := by omega
      simpa only [hdist, Nat.cast_one, one_mul] using hright
  by_cases hjm : j ≤ m
  · exact (hforward j hj_left hjm).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hB)
  · exact (hbackward j hj_right (by omega)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k j)) hB)

end MonotoneRecurrenceBound

namespace CtlnCascadeLevelSumBound
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex Nonhub M R U W₀ cascadeShift hub nodeOne)

open private H levelSum shiftedSum mul_H hub_from_nonhub hub_row recurrence_base recurrence_step
  from D5.S3.Combinatorics.SpectralGraph.CtlnCascade

/-- Uniform bound on the unshifted level sums of a unit-forced cascade solution. -/
private theorem cascade_resolvent_levelSum_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    let X : ℝ := (32 : ℝ) ^ k * L ^ 4
    ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  let X : ℝ := (32 : ℝ) ^ k * L ^ 4
  change ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X
  intro htL hxOne
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hk₁
  have htLower : 1 / (k : ℝ) ≤ ‖t‖ := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ ‖t‖ := Complex.abs_re_le_norm t
  have htpos : 0 < ‖t‖ := (div_pos zero_lt_one hkpos).trans_le htLower
  have htne : t ≠ 0 := norm_pos_iff.mp htpos
  have htInv : ‖t⁻¹‖ ≤ (k : ℝ) := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ htpos).2 (by
      simpa only [mul_comm] using (div_le_iff₀ hkpos).mp htLower)

  have hR : (1 : ℝ) ≤ (R : ℝ) := by norm_num [R]
  have hW : (1 : ℝ) ≤ (W₀ k : ℝ) := by
    have hLCM : (1 : ℝ) ≤ (Nat.lcmUpto (k - 1) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.lcmUpto (k - 1) from Nat.lcmUpto_pos _)
    rw [W₀, Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul hR hLCM zero_le_one (by positivity)
  have hM₁ : (1 : ℝ) ≤ (M k : ℝ) := by
    rw [M, Nat.cast_pow]
    exact one_le_pow₀ hR
  have hMU (j : ℕ) : (M k : ℝ) ≤ (U k j : ℝ) := by
    rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    have hpow : 1 ≤ (R : ℝ) ^ (j - 1) := one_le_pow₀ hR
    have hMW : (M k : ℝ) ≤ (M k : ℝ) * (W₀ k : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (M k : ℝ))
    exact hMW.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ (M k : ℝ) * (W₀ k : ℝ) by positivity))
  have hUmono : Monotone (fun j : ℕ => (U k j : ℝ)) := by
    intro i j hij
    simp only [U, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (show i - 1 ≤ j - 1 by omega))
      (by positivity)
  have hUtop₁ : (1 : ℝ) ≤ (U k (k - 1) : ℝ) := hM₁.trans (hMU _)
  have hUtopL : (U k (k - 1) : ℝ) ≤ L := by
    change (U k (k - 1) : ℝ) ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    have hkSq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk₁
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 16 * (k : ℝ) ^ 2 by linarith)
        (by positivity : 0 ≤ (U k (k - 1) : ℝ))
  have hUL {j : ℕ} (hj : j ≤ k - 1) : (U k j : ℝ) ≤ L :=
    (hUmono hj).trans hUtopL
  have hML : (M k : ℝ) ≤ L := (hMU _).trans hUtopL
  have hkL : 1 + (k : ℝ) ≤ L := calc
    _ ≤ 16 * (k : ℝ) ^ 2 := by nlinarith only [hk₁, sq_nonneg ((k : ℝ) - 1)]
    _ ≤ L := by
      change 16 * (k : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hUtop₁
        (show 0 ≤ 16 * (k : ℝ) ^ 2 by positivity)
  have hL₁ : 1 ≤ L := by linarith only [hk₁, hkL]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hkL' : (k : ℝ) ≤ L := by linarith only [hkL]
  have hInvL : ‖t⁻¹‖ ≤ L := htInv.trans hkL'
  have hX₁ : 1 ≤ X := by
    change 1 ≤ (32 : ℝ) ^ k * L ^ 4
    simpa only [one_mul] using
      mul_le_mul (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 32))
        (one_le_pow₀ (n := 4) hL₁) zero_le_one (by positivity)
  have hX₀ : 0 ≤ X := zero_le_one.trans hX₁

  let B : ℝ := 4 * L ^ 5 * X
  let s : ℕ → ℂ := shiftedSum k t 1 x
  let r (j : ℕ) : ℂ := (U k j : ℂ) / t ^ 2
  let f (j : ℕ) : ℂ := (U k j : ℂ) * ((k : ℂ) / j + t⁻¹) * x (nodeOne k) - H t
  have hxNonhub : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = 1 :=
    fun i => congrFun hx (.inr i)
  have hH : ‖H t‖ ≤ L := calc
    ‖H t‖ ≤ 1 + ‖t⁻¹‖ := by
      simpa only [H, norm_one] using norm_add_le (1 : ℂ) t⁻¹
    _ ≤ L := (add_le_add (le_refl _) htInv).trans hkL
  have hLpow (n : ℕ) (hn : 1 ≤ n) : L ≤ L ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ hn
  have hShiftBudget : L ≤ L ^ 5 * X :=
    (hLpow 5 (by decide)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ (pow_nonneg hL₀ 5))
  have hQuadBudget : L ^ 2 * X ≤ L ^ 5 * X :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ (by decide : 2 ≤ 5)) hX₀
  have hBudget₀ : 0 ≤ L ^ 5 * X := mul_nonneg (pow_nonneg hL₀ _) hX₀

  have hmono : MonotoneOn (fun j => ‖r j‖) (Set.Icc 2 (k - 1)) := by
    intro i _ j _ hij
    simp only [r, Complex.norm_div, Complex.norm_natCast, Complex.norm_pow]
    exact div_le_div_of_nonneg_right (hUmono hij) (sq_nonneg ‖t‖)
  have hrec : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → s j = r j * s (j - 1) + f j := by
    intro j hj
    obtain ⟨hj₂, hjTop⟩ := Set.mem_Icc.mp hj
    simpa only [s, r, f, one_mul, add_sub_assoc] using
      recurrence_step k t 1 htne x hxNonhub j ⟨hj₂, by omega⟩
  have hforcing : ∀ ⦃j⦄, j ∈ Set.Icc 2 (k - 1) → ‖f j‖ ≤ B := by
    intro j hj
    obtain ⟨hj₂, hjTop⟩ := Set.mem_Icc.mp hj
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hratio : ‖(k : ℂ) / j‖ ≤ L := by
      simp only [Complex.norm_div, Complex.norm_natCast]
      exact (div_le_self hkpos.le hj₁).trans hkL'
    have hcoeff : ‖(k : ℂ) / j + t⁻¹‖ ≤ 2 * L := by
      calc
        _ ≤ ‖(k : ℂ) / j‖ + ‖t⁻¹‖ := norm_add_le _ _
        _ ≤ 2 * L := by linarith only [hratio, hInvL]
    have hterm : ‖(U k j : ℂ) * ((k : ℂ) / j + t⁻¹) * x (nodeOne k)‖ ≤
        2 * (L ^ 5 * X) := by
      simp only [Complex.norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (L * (2 * L)) * X :=
          mul_le_mul (mul_le_mul (hUL hjTop) hcoeff (norm_nonneg _) hL₀)
            hxOne (norm_nonneg _) (mul_nonneg hL₀ (by positivity))
        _ = 2 * (L ^ 2 * X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQuadBudget (by norm_num)
    calc
      ‖f j‖ ≤ ‖(U k j : ℂ) * ((k : ℂ) / j + t⁻¹) * x (nodeOne k)‖ + ‖H t‖ :=
        norm_sub_le _ _
      _ ≤ B := by
        dsimp only [B]
        linarith only [hterm, hH, hShiftBudget, hBudget₀]

  have hleft : ‖s 1‖ ≤ B := by
    have hbase : s 1 =
        (U k 1 : ℂ) * ((k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2) * x (nodeOne k) -
          H t := by
      simpa only [s, one_mul] using recurrence_base k hk t 1 htne x hxNonhub
    have hbaseExtra : ‖(k : ℂ) * M k / t ^ 2‖ ≤ L ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow]
      simp only [Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow]
      calc
        _ ≤ (L * L) * L ^ 2 :=
          mul_le_mul (mul_le_mul hkL' hML (by positivity) hL₀)
            (pow_le_pow_left₀ (norm_nonneg _) hInvL 2) (sq_nonneg _) (mul_nonneg hL₀ hL₀)
        _ = _ := by ring
    have hcoeff : ‖(k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2‖ ≤ 3 * L ^ 4 := calc
      _ ≤ ‖(k : ℂ) + t⁻¹‖ + ‖(k : ℂ) * M k / t ^ 2‖ := norm_add_le _ _
      _ ≤ (‖(k : ℂ)‖ + ‖t⁻¹‖) + ‖(k : ℂ) * M k / t ^ 2‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ _ := by
        rw [Complex.norm_natCast]
        linarith only [hkL', hInvL, hbaseExtra, hLpow 4 (by decide)]
    have hterm :
        ‖(U k 1 : ℂ) * ((k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2) * x (nodeOne k)‖ ≤
          3 * (L ^ 5 * X) := by
      simp only [Complex.norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (L * (3 * L ^ 4)) * X :=
          mul_le_mul (mul_le_mul (hUL (by omega : 1 ≤ k - 1)) hcoeff (norm_nonneg _) hL₀)
            hxOne (norm_nonneg _) (mul_nonneg hL₀ (by positivity))
        _ = _ := by ring
    rw [hbase]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [B]
    linarith only [hterm, hH, hShiftBudget]

  have hright : ‖s (k - 1)‖ ≤ B := by
    have hrow := hub_row k t x
    rw [congrFun hx (hub k), hub_from_nonhub k t 1 htne x hxNonhub] at hrow
    have htop : s (k - 1) = t - (t + 1) * t * x (nodeOne k) := by
      change levelSum k x (k - 1) - 1 * H t = _
      linear_combination hrow + mul_H t htne
    have htPlus : ‖t + 1‖ ≤ 2 * L := by
      have h := norm_add_le t (1 : ℂ)
      rw [norm_one] at h
      linarith only [h, htL, hL₁]
    have hterm : ‖(t + 1) * t * x (nodeOne k)‖ ≤ 2 * (L ^ 5 * X) := by
      simp only [Complex.norm_mul]
      calc
        _ ≤ ((2 * L) * L) * X :=
          mul_le_mul (mul_le_mul htPlus htL (norm_nonneg _) (by positivity))
            hxOne (norm_nonneg _) (mul_nonneg (by positivity) hL₀)
        _ = 2 * (L ^ 2 * X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQuadBudget (by norm_num)
    rw [htop]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [B]
    linarith only [htL, hterm, hShiftBudget, hBudget₀]

  intro ℓ hℓ₁ hℓk
  have hs := MonotoneRecurrenceBound.norm_le_of_monotone_recurrence
    hmono hrec hforcing hleft hright (j := ℓ) ⟨hℓ₁, by omega⟩
  have hUnshift : levelSum k x ℓ = s ℓ + H t := by
    simp only [s, shiftedSum, one_mul, sub_add_cancel]
  have hUnshiftBudget : L ≤ L ^ 6 * X :=
    (hLpow 6 (by decide)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ (pow_nonneg hL₀ 6))
  calc
    ‖levelSum k x ℓ‖ ≤ ‖s ℓ‖ + ‖H t‖ := by rw [hUnshift]; exact norm_add_le _ _
    _ ≤ (k : ℝ) * B + L := add_le_add hs hH
    _ ≤ L * B + L ^ 6 * X := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hkL' (mul_nonneg
          (mul_nonneg (by norm_num) (pow_nonneg hL₀ _)) hX₀)
      · exact hUnshiftBudget
    _ = 5 * L ^ 6 * X := by dsimp only [B]; ring

end CtlnCascadeLevelSumBound

namespace CtlnCascadeCoordinateBounds
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex Nonhub M R U W₀ cascadeShift hub nodeOne nodeTwo nodeThree nodeFour nodeFive)

section

open private tower H levelSum nonhub_base_rows nonhub_tower_rows hub_from_nonhub
  from D5.S3.Combinatorics.SpectralGraph.CtlnCascade

/-- Reconstruct and bound each coordinate from the unit-forced rows. -/
private theorem cascade_coordinate_bound_of_levelSum_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    let X : ℝ := (32 : ℝ) ^ k * L ^ 4
    ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X) →
      ∀ i : CoreIndex k, ‖x i‖ ≤ 9 * L ^ 8 * X := by
  classical
  let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
  let X : ℝ := (32 : ℝ) ^ k * L ^ 4
  change ‖t‖ ≤ L → ‖x (nodeOne k)‖ ≤ X →
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k → ‖levelSum k x ℓ‖ ≤ 5 * L ^ 6 * X) →
    ∀ i : CoreIndex k, ‖x i‖ ≤ 9 * L ^ 8 * X
  intro htL hxOne hlevels
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hk₁
  have htLower : 1 / (k : ℝ) ≤ ‖t‖ := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ ‖t‖ := Complex.abs_re_le_norm t
  have htpos : 0 < ‖t‖ := (div_pos zero_lt_one hkpos).trans_le htLower
  have htne : t ≠ 0 := norm_pos_iff.mp htpos
  have htInv : ‖t⁻¹‖ ≤ (k : ℝ) := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ htpos).2 (by
      simpa only [mul_comm] using (div_le_iff₀ hkpos).mp htLower)

  have hR : (1 : ℝ) ≤ (R : ℝ) := by norm_num [R]
  have hW : (1 : ℝ) ≤ (W₀ k : ℝ) := by
    have hlcm : (1 : ℝ) ≤ (Nat.lcmUpto (k - 1) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.lcmUpto (k - 1) from Nat.lcmUpto_pos _)
    rw [W₀, Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul hR hlcm zero_le_one (by positivity)
  have hM : (1 : ℝ) ≤ (M k : ℝ) := by
    rw [M, Nat.cast_pow]
    exact one_le_pow₀ hR
  have hMU : (M k : ℝ) ≤ (U k (k - 1) : ℝ) := by
    rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    have hfactor : (1 : ℝ) ≤ (W₀ k : ℝ) * (R : ℝ) ^ (k - 1 - 1) := by
      simpa only [one_mul] using
        mul_le_mul hW (one_le_pow₀ (n := k - 1 - 1) hR) zero_le_one (by positivity)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hfactor (show 0 ≤ (M k : ℝ) by positivity)
  have hU : (1 : ℝ) ≤ (U k (k - 1) : ℝ) := hM.trans hMU
  have hLlarge : 16 * (k : ℝ) ^ 2 ≤ L := by
    change 16 * (k : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU
      (show 0 ≤ 16 * (k : ℝ) ^ 2 by positivity)
  have hkL : (k : ℝ) ≤ L := by
    refine le_trans ?_ hLlarge
    nlinarith only [mul_le_mul_of_nonneg_left hk₁ hkpos.le]
  have hL₁ : 1 ≤ L := hk₁.trans hkL
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hInvL : ‖t⁻¹‖ ≤ L := htInv.trans hkL
  have hML : (M k : ℝ) ≤ L := by
    refine hMU.trans ?_
    change (U k (k - 1) : ℝ) ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    have hs : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk₁
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 16 * (k : ℝ) ^ 2 by linarith only [hs])
      (show 0 ≤ (U k (k - 1) : ℝ) by positivity)
  have hX₁ : 1 ≤ X := by
    change 1 ≤ (32 : ℝ) ^ k * L ^ 4
    simpa only [one_mul] using
      mul_le_mul (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 32))
        (one_le_pow₀ (n := 4) hL₁) zero_le_one (by positivity)

  let Y : ℝ := L ^ 6 * X
  have hY₀ : 0 ≤ Y := mul_nonneg (pow_nonneg hL₀ _) (zero_le_one.trans hX₁)
  have hbudget (n : ℕ) (hn : n ≤ 6) : L ^ n * X ≤ Y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hn) (zero_le_one.trans hX₁)
  have hX : X ≤ Y := by simpa only [pow_zero, one_mul] using hbudget 0 (by decide)
  have hLX : L * X ≤ Y := by simpa only [pow_one] using hbudget 1 (by decide)
  have hL : L ≤ Y := (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ hL₀ : L ≤ L * X).trans hLX
  have hY₁ : 1 ≤ Y := hX₁.trans hX
  have hYL : Y ≤ L * Y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL₁ hY₀
  have hLY₀ : 0 ≤ L * Y := mul_nonneg hL₀ hY₀
  have hLYL : L * Y ≤ L * (L * Y) := mul_le_mul_of_nonneg_left hYL hL₀

  -- Cancel the row's factor t and bound the resulting inverse.
  have rowBound {z rhs : ℂ} {B : ℝ} (hrow : t * z = rhs) (hrhs : ‖rhs‖ ≤ B) :
      ‖z‖ ≤ L * B := by
    have hsolve : z = t⁻¹ * rhs := by
      simpa only [← mul_assoc, inv_mul_cancel₀ htne, one_mul] using
        congrArg (fun w : ℂ => t⁻¹ * w) hrow
    rw [hsolve, Complex.norm_mul]
    exact mul_le_mul hInvL hrhs (norm_nonneg _) hL₀

  have hxNonhub : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = 1 :=
    fun i => congrFun hx (.inr i)
  obtain ⟨h₂, h₁, h₅, h₃, h₄⟩ := nonhub_base_rows k t 1 x hxNonhub
  have h₀ := hub_from_nonhub k t 1 htne x hxNonhub
  have hdEq : 1 - x (hub k) = t * x (nodeOne k) - t⁻¹ := by
    rw [h₀, H]
    ring
  have hd : ‖1 - x (hub k)‖ ≤ 2 * Y := calc
    _ ≤ ‖t * x (nodeOne k)‖ + ‖t⁻¹‖ := by rw [hdEq]; exact norm_sub_le _ _
    _ ≤ L * X + L := by
      rw [Complex.norm_mul]
      exact add_le_add (mul_le_mul htL hxOne (norm_nonneg _) hL₀) hInvL
    _ ≤ _ := by linarith only [hLX, hL]
  have hxHub : ‖x (hub k)‖ ≤ 3 * Y := calc
    _ = ‖(1 : ℂ) - (1 - x (hub k))‖ := by rw [sub_sub_cancel]
    _ ≤ 1 + ‖1 - x (hub k)‖ := by
      simpa only [norm_one] using norm_sub_le (1 : ℂ) (1 - x (hub k))
    _ ≤ _ := by linarith only [hd, hY₁]
  have hxTwo : ‖x (nodeTwo k)‖ ≤ Y := by
    have hb := rowBound h₂ (by rw [norm_one] : ‖(1 : ℂ)‖ ≤ 1)
    rw [mul_one] at hb
    exact hb.trans hL
  have hmass : ‖(M k : ℂ) * x (nodeOne k)‖ ≤ L * X := by
    rw [Complex.norm_mul, Complex.norm_natCast]
    exact mul_le_mul hML hxOne (norm_nonneg _) hL₀
  have hxFive : ‖x (nodeFive k)‖ ≤ 2 * Y := by
    have hrow : t * x (nodeFive k) = 1 + (M k : ℂ) * x (nodeOne k) := by
      linear_combination h₅
    have hrhs : ‖1 + (M k : ℂ) * x (nodeOne k)‖ ≤ 2 * (L * X) := calc
      _ ≤ 1 + ‖(M k : ℂ) * x (nodeOne k)‖ := by
        simpa only [norm_one] using norm_add_le (1 : ℂ) ((M k : ℂ) * x (nodeOne k))
      _ ≤ _ := by
        have hone : 1 ≤ L * X := hL₁.trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hX₁ hL₀)
        linarith only [hmass, hone]
    calc
      _ ≤ L * (2 * (L * X)) := rowBound hrow hrhs
      _ = 2 * (L ^ 2 * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbudget 2 (by decide)) (by norm_num)

  -- The remaining rows have right-hand sides of the form 1 - x(hub) + v.
  have addRowBound {z v : ℂ} {B : ℝ} (hrow : t * z = (1 - x (hub k)) + v)
      (hv : ‖v‖ ≤ B) : ‖z‖ ≤ L * (2 * Y + B) :=
    rowBound hrow ((norm_add_le _ _).trans (add_le_add hd hv))
  have hxThree : ‖x (nodeThree k)‖ ≤ 7 * (L * Y) := calc
    _ ≤ L * (2 * Y + 2 * Y) := addRowBound (by linear_combination h₃) hxFive
    _ = 4 * (L * Y) := by ring
    _ ≤ _ := by linarith only [hLY₀]
  have hxFour : ‖x (nodeFour k)‖ ≤ 7 * (L * Y) := by
    have hrow : t * x (nodeFour k) =
        (1 - x (hub k)) + ((M k : ℂ) * x (nodeOne k) + x (nodeFive k)) := by
      linear_combination h₄
    have hrhs : ‖(M k : ℂ) * x (nodeOne k) + x (nodeFive k)‖ ≤ 3 * Y := calc
      _ ≤ ‖(M k : ℂ) * x (nodeOne k)‖ + ‖x (nodeFive k)‖ := norm_add_le _ _
      _ ≤ Y + 2 * Y := add_le_add (hmass.trans hLX) hxFive
      _ = _ := by ring
    calc
      _ ≤ L * (2 * Y + 3 * Y) := addRowBound hrow hrhs
      _ = 5 * (L * Y) := by ring
      _ ≤ _ := by linarith only [hLY₀]

  have hsmall (z : ℂ) (hz : ‖z‖ ≤ 7 * (L * Y)) : ‖z‖ ≤ 9 * (L * (L * Y)) := by
    linarith only [hz, hLY₀, hLYL]
  have hsmallY (z : ℂ) (hz : ‖z‖ ≤ 3 * Y) : ‖z‖ ≤ 9 * (L * (L * Y)) :=
    hsmall z (by linarith only [hz, hYL, hLY₀])

  intro i
  have htarget : 9 * L ^ 8 * X = 9 * (L * (L * Y)) := by dsimp only [Y]; ring
  rw [htarget]
  rcases i with u | i
  · cases u
    exact hsmallY _ hxHub
  rcases i with i | ⟨j, q⟩
  · fin_cases i
    · exact hsmallY _ (hxTwo.trans (by linarith only [hY₀]))
    · exact hsmallY _ ((hxOne.trans hX).trans (by linarith only [hY₀]))
    · exact hsmallY _ (hxFive.trans (by linarith only [hY₀]))
    · exact hsmall _ hxThree
    · exact hsmall _ hxFour
  · obtain ⟨hP, hB, hA⟩ := nonhub_tower_rows k t 1 x hxNonhub j
    have hxP : x (tower k j 0) = x (nodeOne k) := by
      apply mul_left_cancel₀ htne
      linear_combination hP - h₁
    have hj := j.isLt
    have hprev : ‖levelSum k x (j.val + 1)‖ ≤ 5 * Y := by
      simpa only [Y, mul_assoc] using hlevels (j.val + 1) (by omega) (by omega)
    have hxB : ‖x (tower k j 1)‖ ≤ 7 * (L * Y) := calc
      _ ≤ L * (2 * Y + 5 * Y) := addRowBound (by linear_combination hB) hprev
      _ = _ := by ring
    have hxA : ‖x (tower k j 2)‖ ≤ 9 * (L * (L * Y)) := calc
      _ ≤ L * (2 * Y + 7 * (L * Y)) := addRowBound (by linear_combination hA) hxB
      _ ≤ L * (9 * (L * Y)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hYL]) hL₀
      _ = _ := by ring
    fin_cases q
    · change ‖x (tower k j 0)‖ ≤ _
      rw [hxP]
      exact hsmallY _ ((hxOne.trans hX).trans (by linarith only [hY₀]))
    · exact hsmall _ hxB
    · exact hxA

end

/-- All core coordinates of the unit-forced solution satisfy the same resolvent bound. -/
theorem cascade_resolvent_coordinate_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ)
    (ht : t.re ≤ -(1 / (k : ℝ))) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    let X : ℝ := (32 : ℝ) ^ k * L ^ 4
    ‖t‖ ≤ L → ∀ i : CoreIndex k, ‖x i‖ ≤ 9 * L ^ 8 * X := by
  dsimp only
  intro htL
  have hxOne := CtlnCascadeNodeOneBound.cascade_resolvent_nodeOne_bound k hk t ht x hx htL
  exact cascade_coordinate_bound_of_levelSum_bound k hk t ht x hx htL hxOne
    (CtlnCascadeLevelSumBound.cascade_resolvent_levelSum_bound k hk t ht x hx htL hxOne)

end CtlnCascadeCoordinateBounds
