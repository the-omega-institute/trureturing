/- GID: D5/S3/Analytic/Interpolation/PortSpacingReciprocal
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/PortSpacingReciprocal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Barycentric moments and reciprocal sums at arbitrary distinct pole offsets. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reciprocal sums for arbitrary pole offsets

Finite Lagrange weights have vanishing moments below the top interpolation
degree. Evaluating the interpolant off the nodes gives the reciprocal identity
and its polynomial numerator form. For ordered nodes with odd degree, the
alternating signs yield two normalized laws.
-/

open scoped BigOperators Polynomial

noncomputable section

namespace PortSpacingReciprocal

open Lagrange (nodalWeight)

section FiniteOffsets

variable {ι : Type*} [DecidableEq ι]

/-- Moments through degree `s.card - 1` are coefficients of the interpolated monomial. -/
theorem sum_weight_mul_pow (s : Finset ι) (u : ι → ℝ) (hu : Set.InjOn u ↑s)
    {k : ℕ} (hk : k < s.card) :
    (∑ j ∈ s, nodalWeight s u j * u j ^ k) = if s.card - 1 = k then 1 else 0 := by
  have hdeg : ((Polynomial.X : ℝ[X]) ^ k).degree < s.card := by
    rwa [Polynomial.degree_X_pow, Nat.cast_lt]
  simpa only [Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
    nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm] using
    (Lagrange.coeff_eq_sum hu hdeg).symm

theorem sum_weight_mul_pow_of_lt (s : Finset ι) (u : ι → ℝ) (hu : Set.InjOn u ↑s)
    {k : ℕ} (hk : k < s.card - 1) :
    (∑ j ∈ s, nodalWeight s u j * u j ^ k) = 0 := by
  have hk' : k < s.card := by omega
  simpa only [ite_eq_right (Nat.ne_of_gt hk)] using sum_weight_mul_pow s u hu hk'

/-- The affine reciprocal sum for a nonempty set of distinct real offsets. -/
theorem sum_nodalWeight_div_affine (s : Finset ι) (u : ι → ℝ) (hu : Set.InjOn u ↑s)
    (hs : s.Nonempty) (b eps : ℝ) (hden : ∀ j ∈ s, b + eps * u j ≠ 0) :
    (∑ j ∈ s, nodalWeight s u j / (b + eps * u j)) =
      (-eps) ^ (s.card - 1) / (∏ j ∈ s, (b + eps * u j)) := by
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr hden)).2
  rw [Finset.sum_mul]
  calc
    _ = ∑ j ∈ s, nodalWeight s u j * ∏ i ∈ s.erase j, (b + eps * u i) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_prod_erase s (fun i => b + eps * u i) hj,
        ← mul_assoc, div_mul_cancel₀ _ (hden j hj)]
    _ = (-eps) ^ (s.card - 1) := by
      by_cases heps : eps = 0
      · subst eps
        have hmass : (∑ j ∈ s, nodalWeight s u j) =
            if s.card - 1 = 0 then 1 else 0 := by
          simpa only [pow_zero, mul_one] using sum_weight_mul_pow s u hu hs.card_pos
        have hprod : (∑ j ∈ s, nodalWeight s u j * ∏ i ∈ s.erase j, (b + 0 * u i)) =
            ∑ j ∈ s, nodalWeight s u j * b ^ (s.card - 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [zero_mul, add_zero, Finset.prod_const, Finset.card_erase_of_mem hj]
        rw [hprod, ← Finset.sum_mul, hmass]
        by_cases hd : s.card - 1 = 0
        · simp [hd]
        · simp [hd, zero_pow hd]
      · let x : ℝ := -b / eps
        have hscale (i : ι) : b + eps * u i = (-eps) * (x - u i) := by
          dsimp [x]
          field_simp [heps]
          ring
        have hinterp : (∑ j ∈ s, nodalWeight s u j * ∏ i ∈ s.erase j, (x - u i)) = 1 := by
          have h := Lagrange.interpolate_eq_sum (s := s) (v := u) (1 : ι → ℝ)
          rw [Lagrange.interpolate_one hu hs] at h
          simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
            Pi.one_apply, one_div, nodalWeight, Finset.prod_inv_distrib] using
            congrArg (Polynomial.eval x) h.symm
        calc
          _ = (-eps) ^ (s.card - 1) *
                (∑ j ∈ s, nodalWeight s u j * ∏ i ∈ s.erase j, (x - u i)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [hscale, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_erase_of_mem hj, mul_left_comm]
          _ = _ := by rw [hinterp, mul_one]

private theorem degree_comp_scale_le (Q : ℝ[X]) (a : ℝ) :
    (Q.comp (Polynomial.C a * Polynomial.X)).degree ≤ Q.degree := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_eq_zero_of_degree_lt hk, zero_mul]

/-- A polynomial numerator of degree at most the top interpolation degree can
be evaluated by its normalized nodal residues divided by the affine factors. -/
theorem sum_nodalWeight_mul_eval_div_affine (s : Finset ι) (u : ι → ℝ)
    (hu : Set.InjOn u ↑s) (hs : s.Nonempty) (b eps : ℝ) (Q : ℝ[X])
    (hQ : Q.degree ≤ ↑(s.card - 1)) (hden : ∀ j ∈ s, b + eps * u j ≠ 0) :
    (∑ j ∈ s, nodalWeight s u j * Q.eval (-eps * u j) / (b + eps * u j)) =
      (-eps) ^ (s.card - 1) * Q.eval b / (∏ j ∈ s, (b + eps * u j)) := by
  by_cases heps : eps = 0
  · subst eps
    calc
      _ = (∑ j ∈ s, nodalWeight s u j / (b + 0 * u j)) * Q.eval 0 := by
        rw [Finset.sum_mul]
        simp only [neg_zero, zero_mul, div_mul_eq_mul_div₀]
      _ = _ := by
        rw [sum_nodalWeight_div_affine s u hu hs b 0 hden, div_mul_eq_mul_div₀]
        by_cases hd : s.card - 1 = 0
        · have hconst : Q = Polynomial.C (Q.coeff 0) :=
            Polynomial.eq_C_of_degree_le_zero (by simpa only [hd, Nat.cast_zero] using hQ)
          rw [hconst]
          simp only [Polynomial.eval_C]
        · simp only [neg_zero, zero_pow hd, zero_mul]
  · let x : ℝ := -b / eps
    have hx : (-eps) * x = b := by
      dsimp [x]
      field_simp [heps]
    have hscale (i : ι) : b + eps * u i = (-eps) * (x - u i) := by
      rw [mul_sub, hx, neg_mul, sub_neg_eq_add]
    have hcard : (↑(s.card - 1) : WithBot ℕ) < ↑s.card :=
      WithBot.coe_lt_coe.mpr (Nat.sub_lt hs.card_pos Nat.zero_lt_one)
    have hdeg : (Q.comp (Polynomial.C (-eps) * Polynomial.X)).degree < ↑s.card :=
      (degree_comp_scale_le Q (-eps)).trans_lt (hQ.trans_lt hcard)
    have hinterp := Lagrange.eq_interpolate hu hdeg
    rw [Lagrange.interpolate_eq_sum] at hinterp
    have hvalue :
        (∑ j ∈ s, nodalWeight s u j * Q.eval (-eps * u j) *
          ∏ i ∈ s.erase j, (x - u i)) = Q.eval b := by
      have heval := congrArg (Polynomial.eval x) hinterp.symm
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_comp, hx]
        at heval
      simpa only [nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm] using heval
    apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr hden)).2
    rw [Finset.sum_mul]
    calc
      _ = ∑ j ∈ s, nodalWeight s u j * Q.eval (-eps * u j) *
            ∏ i ∈ s.erase j, (b + eps * u i) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.mul_prod_erase s (fun i => b + eps * u i) hj,
          ← mul_assoc, div_mul_cancel₀ _ (hden j hj)]
      _ = (-eps) ^ (s.card - 1) *
            (∑ j ∈ s, nodalWeight s u j * Q.eval (-eps * u j) *
              ∏ i ∈ s.erase j, (x - u i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [hscale, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem hj, mul_left_comm]
      _ = _ := by rw [hvalue]

/-- A numerator of degree strictly below `s.card - 1` gives zero total residue. -/
theorem sum_nodalWeight_mul_eval_eq_zero (s : Finset ι) (u : ι → ℝ)
    (hu : Set.InjOn u ↑s) (eps : ℝ) (Q : ℝ[X]) (hQ : Q.degree < ↑(s.card - 1)) :
    (∑ j ∈ s, nodalWeight s u j * Q.eval (-eps * u j)) = 0 := by
  have hdeg : (Q.comp (Polynomial.C (-eps) * Polynomial.X)).degree < ↑(s.card - 1) :=
    (degree_comp_scale_le Q (-eps)).trans_lt hQ
  have hcard : (↑(s.card - 1) : WithBot ℕ) ≤ ↑s.card :=
    WithBot.coe_le_coe.mpr (Nat.sub_le s.card 1)
  have h := Lagrange.coeff_eq_sum hu (hdeg.trans_le hcard)
  rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg] at h
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm] using h.symm

end FiniteOffsets

section OrderedOffsets

open Finset

variable {d : ℕ}

/-- The sign of a weight is `(-1) ^ (d - j.val)`, since precisely the later offsets exceed `u j`. -/
theorem ordered_weight_sign (u : Fin (d + 1) → ℝ) (hu : StrictMono u) (j : Fin (d + 1)) :
    ∃ magnitude : ℝ, 0 < magnitude ∧
      nodalWeight univ u j = (-1 : ℝ) ^ (d - j.val) * magnitude := by
  have hsplit : (univ : Finset (Fin (d + 1))).erase j = Iio j ∪ Ioi j := by
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisjoint : Disjoint (Iio j) (Ioi j) := disjoint_left.mpr fun i hi hj =>
    (not_lt_of_ge (mem_Iio.mp hi).le) (mem_Ioi.mp hj)
  let lower : ℝ := ∏ i ∈ Iio j, (u j - u i)⁻¹
  let upper : ℝ := ∏ i ∈ Ioi j, (u i - u j)⁻¹
  have hlower : 0 < lower := prod_pos fun i hi => inv_pos.mpr (sub_pos.mpr (hu (mem_Iio.mp hi)))
  have hupper : 0 < upper := prod_pos fun i hi => inv_pos.mpr (sub_pos.mpr (hu (mem_Ioi.mp hi)))
  refine ⟨lower * upper, mul_pos hlower hupper, ?_⟩
  have hupper_sign : (∏ i ∈ Ioi j, (u j - u i)⁻¹) = (-1 : ℝ) ^ (d - j.val) * upper := by
    calc
      _ = ∏ i ∈ Ioi j, (-1 : ℝ) * (u i - u j)⁻¹ := by
        refine prod_congr rfl fun i _ => ?_
        have hsub : u j - u i = -(u i - u j) := (neg_sub _ _).symm
        simp only [hsub, inv_neg, neg_one_mul]
      _ = _ := by
        simp only [prod_mul_distrib, prod_const, Fin.card_Ioi, Nat.add_sub_cancel, upper]
  rw [nodalWeight, hsplit, prod_union hdisjoint, hupper_sign]
  exact mul_left_comm lower _ upper

/-- For odd `d`, the positive weights are precisely those with odd zero-based index. -/
theorem ordered_weight_parity (u : Fin (d + 1) → ℝ) (hu : StrictMono u) (hd : Odd d)
    (j : Fin (d + 1)) :
    if Odd j.val then 0 < nodalWeight univ u j else nodalWeight univ u j < 0 := by
  obtain ⟨magnitude, hm, hweight⟩ := ordered_weight_sign u hu j
  have hdmod := Nat.odd_iff.mp hd
  have hjle : j.val ≤ d := Nat.le_of_lt_succ j.isLt
  by_cases hj : Odd j.val
  · have hjmod := Nat.odd_iff.mp hj
    have hparity : Even (d - j.val) := by
      apply Nat.not_odd_iff_even.mp
      rw [Nat.not_odd_iff]
      omega
    simpa only [ite_eq_left hj, hweight, hparity.neg_one_pow, one_mul] using hm
  · have hjmod := Nat.not_odd_iff.mp hj
    have hparity : Odd (d - j.val) := by
      rw [Nat.odd_iff]
      omega
    simpa only [ite_eq_right hj, hweight, hparity.neg_one_pow, neg_one_mul] using neg_neg_of_pos hm

/-- The total weight of the odd-indexed nodes. -/
def oddMass (u : Fin (d + 1) → ℝ) : ℝ :=
  ∑ j ∈ univ.filter (fun j => Odd j.val), nodalWeight univ u j

def limitingOddLaw (u : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  if Odd j.val then nodalWeight univ u j / oddMass u else 0

def limitingEvenLaw (u : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  if ¬ Odd j.val then -nodalWeight univ u j / oddMass u else 0

theorem limiting_law_sub (u : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    limitingOddLaw u j - limitingEvenLaw u j = nodalWeight univ u j / oddMass u := by
  by_cases hj : Odd j.val <;> simp [limitingOddLaw, limitingEvenLaw, hj, neg_div]

theorem oddMass_pos (u : Fin (d + 1) → ℝ) (hu : StrictMono u) (hd : Odd d) : 0 < oddMass u := by
  unfold oddMass
  apply Finset.sum_pos
  · intro j hj
    simpa only [ite_eq_left (mem_filter.mp hj).2] using ordered_weight_parity u hu hd j
  · exact ⟨⟨d, Nat.lt_succ_self d⟩, mem_filter.mpr ⟨mem_univ _, hd⟩⟩

/-- The odd and even weights at confluence define probability laws on the ordered offsets. -/
theorem limiting_laws_normalized (u : Fin (d + 1) → ℝ) (hu : StrictMono u) (hd : Odd d) :
    (∀ j, 0 ≤ limitingOddLaw u j) ∧ (∑ j, limitingOddLaw u j) = 1 ∧
      (∀ j, 0 ≤ limitingEvenLaw u j) ∧ (∑ j, limitingEvenLaw u j) = 1 := by
  have hmass := oddMass_pos u hu hd
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => Nat.not_odd_zero (h ▸ hd)
  have hcard : 0 < (univ : Finset (Fin (d + 1))).card - 1 := by
    simpa only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] using hdpos
  have hzero : (∑ j, nodalWeight univ u j) = 0 := by
    simpa only [pow_zero, mul_one] using sum_weight_mul_pow_of_lt univ u hu.injective.injOn hcard
  have hbalance : -(∑ j ∈ univ.filter (fun j => ¬ Odd j.val), nodalWeight univ u j) = oddMass u :=
    (eq_neg_of_add_eq_zero_left
      ((sum_filter_add_sum_filter_not univ (fun j : Fin (d + 1) => Odd j.val)
        (nodalWeight univ u)).trans hzero)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : Odd j.val
    · rw [limitingOddLaw, ite_eq_left hj]
      have hw : 0 < nodalWeight univ u j := by
        simpa only [ite_eq_left hj] using ordered_weight_parity u hu hd j
      exact (div_pos hw hmass).le
    · simp [limitingOddLaw, hj]
  · unfold limitingOddLaw
    rw [← sum_filter, ← sum_div]
    exact div_self hmass.ne'
  · intro j
    by_cases hj : Odd j.val
    · simp [limitingEvenLaw, hj]
    · rw [limitingEvenLaw, ite_eq_left hj]
      have hw : nodalWeight univ u j < 0 := by
        simpa only [ite_eq_right hj] using ordered_weight_parity u hu hd j
      exact (div_pos (neg_pos.mpr hw) hmass).le
  · unfold limitingEvenLaw
    rw [← sum_filter, ← sum_div, sum_neg_distrib, hbalance, div_self hmass.ne']

/-- The normalized signed weights annihilate powers below `d` and have leading moment `1 / S`. -/
theorem limiting_laws_moment (u : Fin (d + 1) → ℝ) (hu : StrictMono u)
    {k : ℕ} (hk : k < d + 1) :
    (∑ j, (limitingOddLaw u j - limitingEvenLaw u j) * u j ^ k) =
      if d = k then (oddMass u)⁻¹ else 0 := by
  have hcard : k < (univ : Finset (Fin (d + 1))).card := by
    simpa only [card_univ, Fintype.card_fin] using hk
  have h := sum_weight_mul_pow univ u hu.injective.injOn hcard
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  calc
    _ = (∑ j, nodalWeight univ u j * u j ^ k) / oddMass u := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [limiting_law_sub, div_mul_eq_mul_div₀]
    _ = _ := by
      rw [h]
      by_cases hdk : d = k <;> simp [hdk, one_div]

/-- The shifted reciprocal difference of the two limiting laws. For odd `d` their common
normalizer is positive. -/
theorem limiting_laws_shifted_reciprocal (u : Fin (d + 1) → ℝ) (hu : StrictMono u)
    (b eps ξ : ℝ) (hden : ∀ j, b + eps * (ξ + u j) ≠ 0) :
    (∑ j, (limitingOddLaw u j - limitingEvenLaw u j) / (b + eps * (ξ + u j))) =
      (-eps) ^ d / (oddMass u * ∏ j, (b + eps * (ξ + u j))) := by
  have hshift (j : Fin (d + 1)) : b + eps * ξ + eps * u j = b + eps * (ξ + u j) := by
    rw [mul_add, add_assoc]
  have h := sum_nodalWeight_div_affine univ u hu.injective.injOn
    ⟨0, mem_univ _⟩ (b + eps * ξ) eps (fun j _ => by simpa only [hshift] using hden j)
  simp only [hshift, card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  calc
    _ = (∑ j, nodalWeight univ u j / (b + eps * (ξ + u j))) / oddMass u := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [limiting_law_sub, div_right_comm]
    _ = _ := by rw [h, div_div, mul_comm (∏ j, (b + eps * (ξ + u j))) (oddMass u)]

/-- The residue at an ordered pole before dividing by the positive mass. -/
def prescribedResidue (u : Fin (d + 1) → ℝ) (eps : ℝ) (Q : ℝ[X]) (j : Fin (d + 1)) : ℝ :=
  nodalWeight univ u j * Q.eval (-eps * u j)

def prescribedOddMass (u : Fin (d + 1) → ℝ) (eps : ℝ) (Q : ℝ[X]) : ℝ :=
  ∑ j ∈ univ.filter (fun j => Odd j.val), prescribedResidue u eps Q j

def prescribedOddLaw (u : Fin (d + 1) → ℝ) (eps : ℝ) (Q : ℝ[X]) (j : Fin (d + 1)) : ℝ :=
  if Odd j.val then prescribedResidue u eps Q j / prescribedOddMass u eps Q else 0

def prescribedEvenLaw (u : Fin (d + 1) → ℝ) (eps : ℝ) (Q : ℝ[X]) (j : Fin (d + 1)) : ℝ :=
  if ¬ Odd j.val then -prescribedResidue u eps Q j / prescribedOddMass u eps Q else 0

theorem prescribed_law_sub (u : Fin (d + 1) → ℝ) (eps : ℝ) (Q : ℝ[X]) (j : Fin (d + 1)) :
    prescribedOddLaw u eps Q j - prescribedEvenLaw u eps Q j =
      prescribedResidue u eps Q j / prescribedOddMass u eps Q := by
  by_cases hj : Odd j.val <;> simp [prescribedOddLaw, prescribedEvenLaw, hj, neg_div]

/-- Positive numerator values at the poles preserve the signs of the nodal weights.
The strict degree bound makes the positive and negative masses equal. -/
theorem prescribed_laws_normalized (u : Fin (d + 1) → ℝ) (hu : StrictMono u) (hd : Odd d)
    (eps : ℝ) (Q : ℝ[X]) (hQ : Q.degree < ↑d) (hpos : ∀ j, 0 < Q.eval (-eps * u j)) :
    0 < prescribedOddMass u eps Q ∧
      (∀ j, 0 ≤ prescribedOddLaw u eps Q j) ∧ (∑ j, prescribedOddLaw u eps Q j) = 1 ∧
      (∀ j, 0 ≤ prescribedEvenLaw u eps Q j) ∧ (∑ j, prescribedEvenLaw u eps Q j) = 1 := by
  have hodd (j : Fin (d + 1)) (hj : Odd j.val) : 0 < prescribedResidue u eps Q j :=
    mul_pos (by simpa only [ite_eq_left hj] using ordered_weight_parity u hu hd j) (hpos j)
  have heven (j : Fin (d + 1)) (hj : ¬ Odd j.val) : prescribedResidue u eps Q j < 0 :=
    mul_neg_of_neg_of_pos (by simpa only [ite_eq_right hj] using ordered_weight_parity u hu hd j)
      (hpos j)
  have hmass : 0 < prescribedOddMass u eps Q := by
    unfold prescribedOddMass
    exact Finset.sum_pos (fun j hj => hodd j (mem_filter.mp hj).2)
      ⟨⟨d, Nat.lt_succ_self d⟩, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
  have hQ' : Q.degree < ↑((univ : Finset (Fin (d + 1))).card - 1) := by
    simpa only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] using hQ
  have hzero : (∑ j, prescribedResidue u eps Q j) = 0 :=
    sum_nodalWeight_mul_eval_eq_zero univ u hu.injective.injOn eps Q hQ'
  have hbalance :
      -(∑ j ∈ univ.filter (fun j => ¬ Odd j.val), prescribedResidue u eps Q j) =
        prescribedOddMass u eps Q :=
    (eq_neg_of_add_eq_zero_left
      ((sum_filter_add_sum_filter_not univ (fun j : Fin (d + 1) => Odd j.val)
        (prescribedResidue u eps Q)).trans hzero)).symm
  refine ⟨hmass, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : Odd j.val
    · rw [prescribedOddLaw, ite_eq_left hj]
      exact (div_pos (hodd j hj) hmass).le
    · simp [prescribedOddLaw, hj]
  · unfold prescribedOddLaw
    rw [← sum_filter, ← sum_div]
    exact div_self hmass.ne'
  · intro j
    by_cases hj : Odd j.val
    · simp [prescribedEvenLaw, hj]
    · rw [prescribedEvenLaw, ite_eq_left hj]
      exact (div_pos (neg_pos.mpr (heven j hj)) hmass).le
  · unfold prescribedEvenLaw
    rw [← sum_filter, ← sum_div, sum_neg_distrib, hbalance, div_self hmass.ne']

/-- The scalar resolvent difference of the two laws, with the common mass in the denominator. -/
theorem prescribed_laws_reciprocal (u : Fin (d + 1) → ℝ) (hu : StrictMono u)
    (b eps : ℝ) (Q : ℝ[X]) (hQ : Q.degree ≤ ↑d) (hden : ∀ j, b + eps * u j ≠ 0) :
    (∑ j, (prescribedOddLaw u eps Q j - prescribedEvenLaw u eps Q j) / (b + eps * u j)) =
      (-eps) ^ d * Q.eval b / (prescribedOddMass u eps Q * ∏ j, (b + eps * u j)) := by
  have hQ' : Q.degree ≤ ↑((univ : Finset (Fin (d + 1))).card - 1) := by
    simpa only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] using hQ
  have h := sum_nodalWeight_mul_eval_div_affine univ u hu.injective.injOn
    ⟨0, mem_univ _⟩ b eps Q hQ' (fun j _ => hden j)
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  calc
    _ = (∑ j, prescribedResidue u eps Q j / (b + eps * u j)) / prescribedOddMass u eps Q := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [prescribed_law_sub, div_right_comm]
    _ = _ := by
      simp only [prescribedResidue]
      rw [h, div_div, mul_comm (∏ j, (b + eps * u j)) (prescribedOddMass u eps Q)]

end OrderedOffsets

end PortSpacingReciprocal
