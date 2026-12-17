/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicBaseTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicBaseTransfer
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Base Transfer for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicMask
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicColumnPairing
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicRowTransform
import Mathlib.Tactic.ReduceModChar
import Mathlib.RingTheory.PowerSeries.Inverse

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

def CubicColumnsVanish : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K → ∀ e < halfSize K - 2,
    let h := halfSize K - 1
    (∑ d ∈ cubicRows K a b, (flipColumn (R := F) h (labelMismatch h a b true) e).coeff d) = 0

theorem cubic_columns_vanish : CubicColumnsVanish := by
  intro K a b hK e he
  dsimp only
  rw [cubic_row_transform K a b hK]
  exact transformed_flipColumn_pairing K e a b hK he

end BlattnerAffine.Cubic


namespace BlattnerAffine

open Cubic (CubicColumnsVanish F)

private noncomputable def fiberPolynomial (h : ℕ) (k z : ℕ → Bool) : ℤ[X] :=
  signed (fiberWord h k z) 0 (2 * h + 1)

noncomputable def cubicBase (K : ℕ) (a b : Bool) : ℤ[X] :=
  let h := halfSize K - 1
  fiberPolynomial h (labelMismatch h a b true) (fun _ => false)

noncomputable def cubicBaseQuotient (K : ℕ) (a b : Bool) : F[X] :=
  (cubicBase K a b - labelPolynomial a b true).sum
    (fun d q => monomial d ((q / 4 : ℤ) : F))

def baseSupport (a b : Bool) : List ℕ :=
  if b then
    if a then [3, 4, 9, 10, 12, 13, 14, 15] else [1, 4, 10, 11, 12, 13, 14, 15]
  else
    if a then [3, 4, 6, 9, 10, 12, 13, 15] else [1, 4, 6, 10, 11, 12, 13, 15]

/-- Binary form of the base transfer identity below its first discarded degree. -/
def CubicBaseSeriesReadout : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K →
    (∀ d, (4 : ℤ) ∣ (cubicBase K a b - labelPolynomial a b true).coeff d) →
    ∀ u < halfSize K - 2,
      PowerSeries.coeff u (Cubic.subst (cubicBaseQuotient K a b)) =
        Cubic.ind (u % 16 ∈ baseSupport a b) + Cubic.ind (u = halfSize K / 2)

def CubicBaseRow : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K →
    (∀ d, (4 : ℤ) ∣ (cubicBase K a b - labelPolynomial a b true).coeff d) →
    Int.ModEq 8 (∑ d ∈ cubicRows K a b, (cubicBase K a b).coeff d) 4

private def reduce82 : ZMod 8 →+* F := ZMod.castHom (by decide) F

private theorem affine_row_eq (S : Finset ℕ) (h : ℕ) (k z : ℕ → Bool)
    (hz : z (h - 1) = false)
    (hcolumns : ∀ e < h - 1, (∑ d ∈ S, (flipColumn (R := F) h k e).coeff d) = 0) :
    Int.ModEq 8 (∑ d ∈ S, (fiberPolynomial h k z).coeff d)
      (∑ d ∈ S, (fiberPolynomial h k (fun _ => false)).coeff d) := by
  let Q : F[X] := flipCorrection h k z (fun _ => false)
  have hQ : (∑ d ∈ S, Q.coeff d) = 0 := by
    simp only [Q, flipCorrection, finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    rw [← Finset.mul_sum, hcolumns e (Finset.mem_range.mp he), mul_zero]
  let δ : ℕ → ℤ := fun d => (fiberPolynomial h k z).coeff d -
    (fiberPolynomial h k (fun _ => false)).coeff d
  have hcoeff (d : ℕ) : (4 : ℤ) ∣ δ d ∧ ((δ d / 4 : ℤ) : F) = Q.coeff d := by
    simpa only [δ, Q, fiberPolynomial, coeff_sub] using
      normalized_flip_formula_A h k z (fun _ => false) hz rfl d
  have hfactor (d : ℕ) : δ d = 4 * (δ d / 4) := by
    obtain ⟨q, hq⟩ := (hcoeff d).1
    omega
  let q : ℤ := ∑ d ∈ S, δ d / 4
  have hq : (q : F) = 0 := by
    rw [show (q : F) = ∑ d ∈ S, ((δ d / 4 : ℤ) : F) by exact Int.cast_sum _ _]
    exact (Finset.sum_congr rfl fun d _ => (hcoeff d).2).trans hQ
  have hsum : (∑ d ∈ S, δ d) = 4 * q := by
    rw [show 4 * q = ∑ d ∈ S, 4 * (δ d / 4) by exact Finset.mul_sum ..]
    exact Finset.sum_congr rfl fun d _ => hfactor d
  have hscalar : ∀ x : ZMod 8, reduce82 x = 0 → (4 : ZMod 8) * x = 0 := by decide
  have hzero : (4 : ZMod 8) * (q : ZMod 8) = 0 :=
    hscalar _ (by simpa only [reduce82, map_intCast] using hq)
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  apply sub_eq_zero.mp
  rw [← Int.cast_sub, ← Finset.sum_sub_distrib]
  change ((∑ d ∈ S, δ d : ℤ) : ZMod 8) = 0
  rw [hsum, Int.cast_mul]
  exact hzero

private theorem cubicRows_witness_normalized (hbase : CubicBaseRow)
    (s : ℕ → ℤ) (K : ℕ) (a b : Bool) (hK : 7 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a b true)
    (hc : s (halfSize K - 2) = 1) :
    Int.ModEq 8 (∑ d ∈ cubicRows K a b, (matchingPolynomial s K).coeff d) 4 := by
  let h := halfSize K - 1
  let k := labelMismatch h a b true
  have hfiber : matchingPolynomial s K = fiberPolynomial h k (negativeBit s) :=
    matchingPolynomial_eq_fiber s K a b true (by omega) hs hl
  have hnormalized : negativeBit s (h - 1) = false := normalized_negativeBit hc
  have hdiv (d : ℕ) : (4 : ℤ) ∣ (cubicBase K a b - labelPolynomial a b true).coeff d := by
    have hlabel := congrArg (fun P : (ZMod 4)[X] => P.coeff d) hl
    have hactual : (4 : ℤ) ∣ (matchingPolynomial s K - labelPolynomial a b true).coeff d := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      rw [coeff_sub, Int.cast_sub, sub_eq_zero]
      simp only [coeff_map] at hlabel
      exact hlabel
    have hdiff : (4 : ℤ) ∣ (matchingPolynomial s K - cubicBase K a b).coeff d := by
      rw [hfiber]
      exact (normalized_flip_formula_A h k (negativeBit s) (fun _ => false)
        hnormalized rfl d).1
    have H := dvd_sub hactual hdiff
    rwa [← coeff_sub, sub_sub_sub_cancel_left] at H
  rw [hfiber]
  exact (affine_row_eq (cubicRows K a b) h k (negativeBit s) hnormalized
    (Cubic.cubic_columns_vanish K a b hK)).trans (hbase K a b hK hdiv)

private theorem cubicRows_negate (s : ℕ → ℤ) (K : ℕ) (a b : Bool) (hK : 6 ≤ K)
    (hl : ModFourLabel s K a b true) :
    Int.ModEq 8 (∑ d ∈ cubicRows K a b, (matchingPolynomial (fun e => -s e) K).coeff d)
      (∑ d ∈ cubicRows K a b, (matchingPolynomial s K).coeff d) := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  rw [Int.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  change ((signed (fun e => -s e) 0 (2 ^ K - 1) : ℤ[X]).coeff d : ZMod 8) =
    ((matchingPolynomial s K).coeff d : ZMod 8)
  rw [signed_coeff_negate]
  obtain ⟨q, hq⟩ := high_coeff_dvd_four hl d (by
    have := (cubicRows_bounds K hK a b d hd).1
    omega)
  change (((-1 : ℤ)^d * (matchingPolynomial s K).coeff d : ℤ) : ZMod 8) =
    ((matchingPolynomial s K).coeff d : ZMod 8)
  rw [hq]
  rcases neg_one_pow_eq_or (R := ℤ) d with hp | hp
  · simp [hp]
  · rw [hp]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination -(q : ZMod 8) * h8

/-- Uniform endpoint once the two independent row identities have been proved. -/
theorem cubicRows_witness_of_six_le (hbase : CubicBaseRow)
    (s : ℕ → ℤ) (K : ℕ) (a b : Bool) (hK : 6 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a b true) :
    Int.ModEq 8 (∑ d ∈ cubicRows K a b, (matchingPolynomial s K).coeff d) 4 := by
  by_cases hk : K = 6
  · subst K
    exact cubicRows_witness_six s a b hs hl
  have hlarge : 7 ≤ K := by omega
  have hcenter : halfSize K - 2 < 2 ^ K - 2 := by
    have := dyadicSize K (by omega)
    have := halfSize_at_least_thirty_two K hK
    omega
  rcases hs (halfSize K - 2) hcenter with hc | hc
  · exact cubicRows_witness_normalized hbase s K a b hlarge hs hl hc
  · have hs' : EdgeSigns (fun e => -s e) K := by
      intro e he
      rcases hs e he with h | h <;> simp [h]
    exact (cubicRows_negate s K a b hK hl).symm.trans
      (cubicRows_witness_normalized hbase (fun e => -s e) K a b hlarge hs'
        (mod_four_label_negate hl) (by simp [hc]))

theorem cubic_label_exclusion_of_six_le (hbase : CubicBaseRow)
    (s : ℕ → ℤ) (K : ℕ) (a b : Bool) (hK : 6 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a b true) :
    3 < (matchingPolynomial s K).natDegree := by
  by_contra! hd
  have h := cubicRows_witness_of_six_le hbase s K a b hK hs hl
  rw [Finset.sum_eq_zero (fun d hm => coeff_eq_zero_of_natDegree_lt
    (by have := (cubicRows_bounds K hK a b d hm).1; omega))] at h
  exact (by decide : ¬ Int.ModEq 8 0 4) h

end BlattnerAffine

end

section

open Polynomial

namespace BlattnerAffine
open Cubic

def baseValue (K : ℕ) (a b : Bool) (u : ℕ) : F :=
  ind (u % 16 ∈ baseSupport a b) + ind (u = halfSize K / 2)

private theorem dyadic_mod16 (j : ℕ) (hj : 4 ≤ j) : 2 ^ j % 16 = 0 := by
  rw [show j = 4 + (j - 4) by omega, pow_add]
  omega

private theorem multiple_dyadic_mod16 (d j : ℕ) (hj : 4 ≤ j) : d * 2 ^ j % 16 = 0 := by
  rw [Nat.mul_mod, dyadic_mod16 j hj, mul_zero, Nat.zero_mod]

private theorem sum_list_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem true_dyadic (K : ℕ) (a : Bool) (hK : 7 ≤ K) :
    ((List.range (K - 4)).map (fun j => baseValue K a true (2 ^ (j + 3)))).sum = 1 := by
  have hH : halfSize K / 2 = 2 ^ (K - 2) := by
    rw [halfSize, show K - 1 = K - 2 + 1 by omega, pow_succ]
    omega
  have hmask : ∀ j, ¬ (2 ^ (j + 3) % 16 ∈ baseSupport a true) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · cases a <;> decide
    · rw [dyadic_mod16 _ (by omega)]
      cases a <;> decide
  rw [sum_list_range, Finset.sum_eq_single (K - 5)]
  · have hh := hmask (K - 5)
    rw [show K - 5 + 3 = K - 2 by omega] at hh
    simp [baseValue, hh, ind, hH, show K - 5 + 3 = K - 2 by omega]
  · intro j hj hne
    have hh := Finset.mem_range.mp hj
    have hlt : 2 ^ (j + 3) < (2 : ℕ) ^ (K - 2) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    simp [baseValue, hmask, ind, hH, hlt.ne]
  · simp [show K - 5 < K - 4 by omega]

private theorem false_dyadic (K : ℕ) (a : Bool) (d : ℕ) (hK : 7 ≤ K)
    (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) :
    ((List.range (K - 3)).map (fun j => baseValue K a false (d * 2 ^ j))).sum =
      ((List.range 4).map (fun j => ind (d * 2 ^ j % 16 ∈ baseSupport a false))).sum := by
  have hH : halfSize K / 2 = 2 ^ (K - 2) := by
    rw [halfSize, show K - 1 = K - 2 + 1 by omega, pow_succ]
    omega
  have hne (j : ℕ) (hj : j < K - 3) : d * 2 ^ j ≠ halfSize K / 2 := by
    rw [hH, show K - 2 = j + (K - 2 - j) by omega, pow_add]
    intro heq
    have hh : d = 2 ^ (K - 2 - j) := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j) (by
      rw [Nat.mul_comm (2 ^ j)] at heq
      exact heq)
    rw [show K - 2 - j = (K - 3 - j) + 1 by omega, pow_succ] at hh
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hz (j : ℕ) (hj : 4 ≤ j) : ¬ (d * 2 ^ j % 16 ∈ baseSupport a false) := by
    rw [multiple_dyadic_mod16 d j hj]
    cases a <;> decide
  simp only [sum_list_range]
  calc
    _ = ∑ j ∈ Finset.range (K - 3), ind (d * 2 ^ j % 16 ∈ baseSupport a false) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [baseValue, ind, hne j (Finset.mem_range.mp hj)]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have hj' : 4 ≤ j := by simpa using hj
      simp [ind, hz j hj']

theorem base_support_pairing (K : ℕ) (a b : Bool) (hK : 7 ≤ K) :
    ((transformedRows K a b).map (baseValue K a b)).sum = 1 := by
  cases b
  · cases a
    · simp only [transformedRows, Bool.false_eq_true, ite_false, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
          Function.comp_def]
      rw [false_dyadic K false 1 hK (by decide), false_dyadic K false 7 hK (by decide)]
      decide
    · simp only [transformedRows, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
          Function.comp_def]
      rw [false_dyadic K true 3 hK (by decide), false_dyadic K true 5 hK (by decide)]
      decide
  · let L := halfSize K
    have hL : L = 64 * 2 ^ (K - 7) := by
      change halfSize K = _
      rw [halfSize, show K - 1 = 6 + (K - 7) by omega, pow_add]
      rfl
    have hp := Nat.two_pow_pos (K - 7)
    have h1 : (L - 4) % 16 = 12 := by omega
    have h2 : (L / 2 - 2) % 16 = 14 := by omega
    have h3 : (L / 2 + 2) % 16 = 2 := by omega
    have h4 : (L / 4 - 1) % 16 = 15 := by omega
    have h5 : (L / 4 + 1) % 16 = 1 := by omega
    have h6 : (3 * (L / 4) - 1) % 16 = 15 := by omega
    have h7 : (3 * (L / 4) + 1) % 16 = 1 := by omega
    have e1 : ¬ L - 4 = L / 2 := by omega
    have e2 : ¬ L / 2 - 2 = L / 2 := by omega
    have e3 : ¬ L / 2 + 2 = L / 2 := by omega
    have e4 : ¬ L / 4 - 1 = L / 2 := by omega
    have e5 : ¬ L / 4 + 1 = L / 2 := by omega
    have e6 : ¬ 3 * (L / 4) - 1 = L / 2 := by omega
    have e7 : ¬ 3 * (L / 4) + 1 = L / 2 := by omega
    change ((((List.range (K - 4)).map (fun j => 2 ^ (j + 3))) ++
      [L - 4, L / 2 - 2, L / 2 + 2, L / 4 - 1, L / 4 + 1] ++
      (if a then [3 * (L / 4) - 1, 3 * (L / 4) + 1] else [])).map
      (baseValue K a true)).sum = 1
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [true_dyadic K a hK]
    cases a <;>
      simp only [ite_true, Bool.false_eq_true, ite_false, List.map_nil, List.map_cons,
        List.sum_nil, List.sum_cons, baseValue, show halfSize K = L from rfl,
        h1, h2, h3, h4, h5, h6, h7, e1, e2, e3, e4, e5, e6, e7, ind] <;> decide

theorem cubicBaseQuotient_coeff (K : ℕ) (a b : Bool) (d : ℕ) :
    (cubicBaseQuotient K a b).coeff d =
      (((cubicBase K a b - labelPolynomial a b true).coeff d / 4 : ℤ) : F) := by
  rw [cubicBaseQuotient, Polynomial.coeff_sum]
  unfold Polynomial.sum
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ h
    simp [coeff_monomial, h]
  · intro h
    have hz := notMem_support_iff.mp h
    simp [hz]

theorem cubic_base_row_of_series_readout (hreadout : CubicBaseSeriesReadout) : CubicBaseRow := by
  intro K a b hK hdiv
  have hbinary : (∑ d ∈ cubicRows K a b, (cubicBaseQuotient K a b).coeff d) = 1 := by
    rw [cubic_row_transform K a b hK]
    calc
      _ = ((transformedRows K a b).map (baseValue K a b)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro u hu
        exact hreadout K a b hK hdiv u (transformedRows_bounds K a b hK hu).2
      _ = _ := base_support_pairing K a b hK
  let q : ℤ := ∑ d ∈ cubicRows K a b,
    (cubicBase K a b - labelPolynomial a b true).coeff d / 4
  have hq : (q : F) = 1 := by
    simpa only [cubicBaseQuotient_coeff, q, Int.cast_sum] using hbinary
  have hodd : Int.ModEq 2 q 1 :=
    (ZMod.intCast_eq_intCast_iff q 1 2).mp (by simpa using hq)
  have hsum : (∑ d ∈ cubicRows K a b, (cubicBase K a b).coeff d) = 4 * q := by
    dsimp only [q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd4 := (cubicRows_bounds K (by omega) a b d hd).1
    have hd0 : (labelPolynomial a b true).coeff d = 0 := by
      simp [labelPolynomial, coeff_add, coeff_X_pow, coeff_X, coeff_one,
        show d ≠ 0 by omega, show 1 ≠ d by omega, show d ≠ 2 by omega, show d ≠ 3 by omega]
    rw [coeff_sub, hd0, sub_zero]
    obtain ⟨t, ht⟩ := hdiv d
    rw [coeff_sub, hd0, sub_zero] at ht
    omega
  rw [hsum]
  change q % 2 = 1 % 2 at hodd
  change (4 * q) % 8 = 4 % 8
  omega

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

abbrev R8 := ZMod 8
abbrev Series8 := PowerSeries R8
noncomputable abbrev t8 : Series8 := PowerSeries.X
noncomputable abbrev inv8 : Series8 := (PowerSeries.invOneSubPow R8 1).val
noncomputable abbrev psi8 : Series8 := t8 * inv8 ^ 2

noncomputable def subst8 : ℤ[X] →+* Series8 :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp (Int.castRingHom R8)) psi8

def reduce8 : R8 →+* F := ZMod.castHom (by decide) F

def lift4 : F →+ R8 where
  toFun x := 4 * (x.val : R8)
  map_zero' := by decide
  map_add' := by decide

theorem lift4_injective : Function.Injective lift4 := by decide

private theorem lift4_mul (x : F) (y : R8) :
    lift4 (x * reduce8 y) = lift4 x * y := by
  revert x y
  decide

private theorem int_lift4 (n : ℤ) (h : (4 : ℤ) ∣ n) :
    (n : R8) = lift4 ((n / 4 : ℤ) : F) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 4 * q / 4 = q := by omega
  rw [hq, Int.cast_mul]
  have hf : ∀ x : R8, (4 : R8) * x = lift4 (reduce8 x) := by decide
  simpa using hf (q : R8)

private theorem map_inv8 : PowerSeries.map reduce8 inv8 = V := by
  ext (n : ℕ)
  change PowerSeries.coeff n (PowerSeries.map reduce8 inv8) =
    PowerSeries.coeff n (PowerSeries.invOneSubPow F 1).val
  have h8 : inv8 = PowerSeries.mk (fun _ => (1 : R8)) := by
    simpa using PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose R8 0
  have h2 : V = PowerSeries.mk (fun _ => (1 : F)) := by
    change (PowerSeries.invOneSubPow F 1).val = _
    simpa using PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose F 0
  change PowerSeries.coeff n (PowerSeries.map reduce8 inv8) = PowerSeries.coeff n V
  simp [PowerSeries.coeff_map, h8, h2]

private theorem map_psi8_pow (n : ℕ) :
    PowerSeries.map reduce8 (psi8 ^ n) = (T * V ^ 2) ^ n := by
  rw [map_pow, map_mul, map_pow, PowerSeries.map_X, map_inv8]

theorem base_transfer_coeff_lift (K : ℕ) (a b : Bool) (u : ℕ)
    (hdiv : ∀ d, (4 : ℤ) ∣ (cubicBase K a b - labelPolynomial a b true).coeff d) :
    PowerSeries.coeff u (subst8 (cubicBase K a b - labelPolynomial a b true)) =
      lift4 (PowerSeries.coeff u (subst (cubicBaseQuotient K a b))) := by
  let D := cubicBase K a b - labelPolynomial a b true
  change PowerSeries.coeff u (subst8 D) = lift4 (PowerSeries.coeff u
    (subst (D.sum (fun d q => monomial d ((q / 4 : ℤ) : F)))))
  have h8 : subst8 D = D.sum (fun d q => PowerSeries.C (q : R8) * psi8 ^ d) := by
    change D.eval₂ _ _ = _
    rw [Polynomial.eval₂_eq_sum]
    rfl
  rw [h8]
  classical
  unfold Polynomial.sum
  rw [map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hEval : subst (monomial d (((D.coeff d / 4 : ℤ) : F))) =
      PowerSeries.C (((D.coeff d / 4 : ℤ) : F)) * (T * V ^ 2) ^ d := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, subst_C, subst_X]
  rw [hEval, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    ← map_psi8_pow, PowerSeries.coeff_map, lift4_mul, ← int_lift4 _ (hdiv d)]

/-- Equation (11) before extracting the binary quotient. -/
def CubicBaseTransfer8 : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K → ∀ u < halfSize K - 2,
    PowerSeries.coeff u (subst8 (cubicBase K a b - labelPolynomial a b true)) =
      lift4 (baseValue K a b u)

theorem cubic_base_series_of_transfer8 (htransfer : CubicBaseTransfer8) :
    CubicBaseSeriesReadout := by
  intro K a b hK hdiv u hu
  apply lift4_injective
  exact (base_transfer_coeff_lift K a b u hdiv).symm.trans (htransfer K a b hK u hu)

theorem cubic_base_row_of_transfer8 (htransfer : CubicBaseTransfer8) : CubicBaseRow :=
  cubic_base_row_of_series_readout (cubic_base_series_of_transfer8 htransfer)

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

noncomputable abbrev p8 : Series8 := 1 - t8

theorem p8_mul_inv8 : p8 * inv8 = 1 := by
  simpa only [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] using
    (PowerSeries.invOneSubPow R8 1).inv_val

noncomputable def normalized (s : ℕ → ℤ) (n : ℕ) : Series8 :=
  p8 ^ n * subst8 (signed s 0 n)

@[simp] theorem normalized_zero (s : ℕ → ℤ) : normalized s 0 = 1 := by
  rw [normalized, show signed s 0 0 = 1 from rfl]
  simp

@[simp] theorem normalized_one (s : ℕ → ℤ) : normalized s 1 = p8 := by simp [normalized]

theorem normalized_step (s : ℕ → ℤ) (n : ℕ) :
    normalized s (n + 2) = p8 * normalized s (n + 1) +
      PowerSeries.C (s n : R8) * t8 * normalized s n := by
  have hC (z : ℤ) : subst8 (C z) = PowerSeries.C (z : R8) :=
    Polynomial.eval₂_C _ _
  have hX : subst8 X = psi8 := Polynomial.eval₂_X _ _
  simp only [normalized, signed_step s 0 n, Nat.zero_add, map_add, map_mul, hC, hX,
    pow_succ, mul_add]
  have hinv : (p8 * inv8)^2 = 1 := by rw [p8_mul_inv8, one_pow]
  linear_combination
    (PowerSeries.C (s n : R8) * t8 * p8 ^ n * subst8 (signed s 0 n)) * hinv

private theorem period_reflect (a b : Bool) (i : Fin 8) :
    period a b true (7 - i.val) = period a b true i.val := by
  revert a b i
  decide

private theorem labelMismatch_eq_period (h : ℕ) (a b : Bool) (e : ℕ) (he : e + 1 ≠ h) :
    labelMismatch h a b true e = period a b true (e + 1) := by
  have hp := labelMismatch_period h a b true e
  rw [ite_eq_right he, add_zero] at hp
  cases h1 : labelMismatch h a b true e <;> cases h2 : period a b true (e + 1) <;>
    simp_all [bit]

private theorem labelMismatch_center (h : ℕ) (a b : Bool) (hh : h % 8 = 7) (e : ℕ)
    (he : e + 1 = h) : labelMismatch h a b true e = !a := by
  have hp := labelMismatch_period h a b true e
  rw [he, ite_eq_left rfl, ← period_mod a b true h, hh] at hp
  cases h1 : labelMismatch h a b true e <;> cases a <;> cases b <;>
    simp_all [bit, period] <;> contradiction

/-- The normalized base word consists of its positive prefix, central connector and periodic tail. -/
theorem cubicBase_word (K : ℕ) (a b : Bool) (hK : 7 ≤ K) (e : ℕ)
    (he : e < 2 * (halfSize K - 1)) :
    fiberWord (halfSize K - 1) (labelMismatch (halfSize K - 1) a b true) (fun _ => false) e =
      if e < halfSize K - 1 then 1
      else if e = halfSize K - 1 then (if a then 1 else -1)
      else if period a b true (e + 1) then -1 else 1 := by
  let L := halfSize K
  change fiberWord (L - 1) (labelMismatch (L - 1) a b true) (fun _ => false) e = _
  have hL : L = 64 * 2 ^ (K - 7) := by
    change halfSize K = _
    rw [halfSize, show K - 1 = 6 + (K - 7) by omega, pow_add]
    rfl
  have hpos := Nat.two_pow_pos (K - 7)
  have hmod : L % 8 = 0 := by omega
  by_cases hleft : e < L - 1
  · simp [fiberWord, fiberBit, hleft, show halfSize K = L by rfl]
  simp only [show halfSize K = L by rfl] at he ⊢
  simp only [fiberWord, fiberBit, hleft, ite_false, Bool.false_xor]
  by_cases hcenter : e = L - 1
  · rw [ite_eq_left hcenter, labelMismatch_center _ _ _ (by omega) _ (by
      unfold mirror
      omega)]
    cases a <;> rfl
  rw [ite_eq_right hcenter, labelMismatch_eq_period _ _ _ _ (by unfold mirror; omega)]
  have hrefl : (mirror (L - 1) e + 1) % 8 = 7 - ((e + 1) % 8) := by
    unfold mirror
    omega
  rw [← period_mod a b true (mirror (L - 1) e + 1), hrefl,
    period_reflect a b ⟨(e + 1) % 8, Nat.mod_lt _ (by decide)⟩, period_mod]

private theorem series_eight : (8 : Series8) = 0 := by
  rw [← map_ofNat (PowerSeries.C : R8 →+* Series8), show (8 : R8) = 0 by decide, map_zero]

private theorem dyadic_poly_sq (y : Series8) :
    (1 + 4 * y + 6 * y^2 + 4 * y^3 + y^4)^2 =
      1 + 4 * y^2 + 6 * (y^2)^2 + 4 * (y^2)^3 + (y^2)^4 := by
  linear_combination
    (y + 3*y^2 + 7*y^3 + 8*y^4 + 7*y^5 + 3*y^6 + y^7) * series_eight

theorem p8_dyadic (j : ℕ) :
    p8 ^ (4 * 2 ^ (j + 1)) =
      1 + 4 * t8 ^ (2 ^ j + 2 ^ j) + 6 * (t8 ^ (2 ^ j + 2 ^ j))^2 +
        4 * (t8 ^ (2 ^ j + 2 ^ j))^3 + (t8 ^ (2 ^ j + 2 ^ j))^4 := by
  induction j with
  | zero =>
    change (1 - t8)^8 = 1 + 4 * t8^2 + 6 * (t8^2)^2 + 4 * (t8^2)^3 + (t8^2)^4
    linear_combination
      (-t8 + 3*t8^2 - 7*t8^3 + 8*t8^4 - 7*t8^5 + 3*t8^6 - t8^7) * series_eight
  | succ j ih =>
    rw [pow_succ (2 : ℕ) (_ + 1), ← mul_assoc, pow_mul, ih, dyadic_poly_sq]
    have hs : 2 ^ (j + 1) + 2 ^ (j + 1) = (2 ^ j + 2 ^ j) * 2 := by
      rw [pow_succ]
      omega
    simp only [hs, pow_mul t8]

end BlattnerAffine.Cubic

end
