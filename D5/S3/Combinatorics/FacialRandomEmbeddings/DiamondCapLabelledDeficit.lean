/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: The prescribed labelled cap-set fibre in the literal cyclic diamond model has an exact product deficit polynomial. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondCapOwnedMarkGluing
import D5.S3.Combinatorics.FacialRandomEmbeddings.MicrocanonicalCapDependence
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators
open Polynomial DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
namespace DiamondCapLabelledDeficit

open DiamondCapOwnedMarkGluing.CyclicFlags

/-- The literal cyclic readout of the original 64-flag word, with all
exteriors in successor order. -/
noncomputable def literalOwnedMarkTotal {n : ℕ} (w : Fin (n + 2) → Fin 64) : ℕ :=
  ∑ i, cyclicOwnedMarkCount w i

private theorem literalOwnedMarkTotal_eq_local_sum {n : ℕ} (w : Fin (n + 2) → Fin 64)
    (h : 2 ≤ (typePositions w 2).card) :
    literalOwnedMarkTotal w = ∑ i, ownedMarkCount (w i) (state 2) :=
  Finset.sum_congr rfl fun i _ => cyclic_ownedMarkCount_of_two_caps w i h

private noncomputable abbrev localLoss (w : Fin 64) : Nat :=
  6 - ownedMarkCount w (state 2)

private theorem typeLoss_table (t : Kind) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w = t),
      (X : ℕ[X]) ^ localLoss w) =
    if t = 2 then 18*X^5 else 4+8*X^3+4*X^4+7*X^5 := by
  classical
  let f := Finset.univ.filter (fun w : Fin 64 => returnType w = t)
  have hb (w : Fin 64) : ownedMarkCount w (state 2) ≤ 6 := by
    unfold ownedMarkCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)
  let d (w : Fin 64) : Fin 7 := ⟨ownedMarkCount w (state 2), Nat.lt_succ_of_le (hb w)⟩
  calc
    _ = ∑ j : Fin 7, ∑ w ∈ f with d w = j, (X : ℕ[X]) ^ (6-j.val) :=
      (Finset.sum_fiberwise' f d (fun j => (X : ℕ[X]) ^ (6-j.val))).symm
    _ = _ := by
      have h (j : Fin 7) :
          (f.filter fun w => d w = j) =
            Finset.univ.filter (fun w : Fin 64 => returnType w = t ∧
                ownedMarkCount w (state 2)=j.val) := by
        ext w
        simp [f,d, Fin.ext_iff]
      have hm := DiamondLiteralMarkTable.inventory_of_exterior t 2 []
      dsimp only at hm
      have hk : encoded (caps ([(2 : Fin 64)].map returnType))
          (swaps ([(2 : Fin 64)].map returnType)) = 2 := by decide
      have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 []) = ownedMarkCount w (state 2) :=
        by simpa only [hk] using ownedMarkCountExact w 2 []
      simp only [hr, hk] at hm
      simp only [h, Finset.sum_const, nsmul_eq_mul, hm]
      fin_cases t <;> norm_num [Fin.sum_univ_succ, Fin.val_succ]
      all_goals
        conv_lhs =>
          pattern (occs := *) (↑(_ : ℕ) : ℕ[X])
          all_goals (arg 1; reduce)
        ring

private theorem localLoss_table (wantCap : Bool) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => (decide (returnType w = 2) = wantCap)),
      (X : ℕ[X]) ^ localLoss w) =
    if wantCap then 18*X^5 else 8+16*X^3+8*X^4+14*X^5 := by
  classical
  cases wantCap
  · have he : (Finset.univ.filter (fun w : Fin 64 => decide (returnType w = 2) = false)) =
        (Finset.univ.filter (fun w : Fin 64 => returnType w = 0)) ∪
        (Finset.univ.filter (fun w : Fin 64 => returnType w = 1)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, decide_eq_false_iff_not]
      generalize returnType w = t
      fin_cases t <;> decide
    have hd : Disjoint (Finset.univ.filter fun w : Fin 64 => returnType w = 0)
        (Finset.univ.filter fun w : Fin 64 => returnType w = 1) := by
      rw [Finset.disjoint_left]
      intro w h0 h1
      have h01 : (0 : Fin 3) = 1 := ((Finset.mem_filter.mp h0).2).symm.trans (Finset.mem_filter.mp h1).2
      exact (by decide : (0 : Fin 3) ≠ 1) h01
    rw [he, Finset.sum_union hd, typeLoss_table, typeLoss_table]
    norm_num
    ring
  · simpa only [decide_eq_true_eq, ite_true] using typeLoss_table (2 : Kind)

private theorem loss_eq_of_many {n : ℕ} (w : Fin (n+2) → Fin 64)
    (h : 2 ≤ (Finset.univ.filter fun i => returnType (w i) = 2).card) :
    6*(n+2) - literalOwnedMarkTotal w = ∑ i, localLoss (w i) := by
  rw [literalOwnedMarkTotal_eq_local_sum w h]
  have hh (i : Fin (n+2)) :
      ownedMarkCount (w i) (state 2) + localLoss (w i) = 6 := by
    have hb : ownedMarkCount (w i) (state 2) ≤ 6 := by
      unfold ownedMarkCount
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)
    dsimp only [localLoss]
    omega
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n+2)))) rfl
    (fun i _ => hh i)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hs
  rw [Nat.mul_comm] at hs
  exact Nat.sub_eq_of_eq_add (hs.symm.trans (Nat.add_comm _ _))

noncomputable def labelledLossPolynomial {n : ℕ} (S : Finset (Fin (n+2))) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : Fin (n+2) → Fin 64 =>
    ∀ i, returnType (w i) = 2 ↔ i ∈ S),
    X ^ (6*(n+2) - literalOwnedMarkTotal w)

/-- The cap-labelled deficit polynomial factors into the local weights. -/
theorem labelledLossPolynomial_eq {n : ℕ} (S : Finset (Fin (n+2))) (hS : 2 ≤ S.card) :
    labelledLossPolynomial S =
      (18*X^5)^S.card * (8+16*X^3+8*X^4+14*X^5)^(n+2-S.card) := by
  classical
  let fiber (i : Fin (n+2)) := Finset.univ.filter (fun w : Fin 64 =>
    decide (returnType w = 2) = decide (i ∈ S))
  have hf :
      Finset.univ.filter (fun w : Fin (n+2) → Fin 64 =>
        ∀ i, returnType (w i) = 2 ↔ i ∈ S) = Fintype.piFinset fiber := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber]
    constructor <;> intro hw i <;> specialize hw i
    · by_cases hi : i ∈ S <;> simpa [hi] using hw
    · by_cases hi : i ∈ S <;> simp_all
  rw [labelledLossPolynomial]
  calc
    _ = ∑ w ∈ Fintype.piFinset fiber, ∏ i : Fin (n+2), (X : ℕ[X]) ^ localLoss (w i) := by
      rw [← hf]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' := (Finset.mem_filter.mp hw).2
      have he : (Finset.univ.filter fun i => returnType (w i) = 2) = S := by
        ext i
        simpa using hw' i
      rw [loss_eq_of_many w (he ▸ hS), Finset.prod_pow_eq_pow_sum]
    _ = _ := by
      rw [← Finset.prod_univ_sum fiber (fun _ w => (X : ℕ[X]) ^ localLoss w)]
      simp only [fiber, localLoss_table, decide_eq_true_eq]
      rw [Finset.prod_ite]
      simp only [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 2
      have he : (Finset.univ.filter (fun i => i ∉ S)) = Finset.univ \ S := by ext i; simp
      rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp

/-- This coefficient counts original cyclic words. -/
theorem labelledLossPolynomial_coeff {n : ℕ} (S : Finset (Fin (n+2))) (d : ℕ) :
    (labelledLossPolynomial S).coeff d =
      (Finset.univ.filter fun w : Fin (n+2) → Fin 64 =>
        (∀ i, returnType (w i) = 2 ↔ i ∈ S) ∧
          6*(n+2) - literalOwnedMarkTotal w = d).card := by
  classical
  rw [labelledLossPolynomial, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Finset.filter_filter]
  simp only [eq_comm (a := d), Nat.cast_id]

/-- At least two fixed literal caps give the exact deficit-ten count law on
the remaining sites. -/
theorem exactPins_deficitTen {n : ℕ} (R A : Finset (Fin (n+2))) (hd : Disjoint R A)
    (hR : 2 ≤ R.card) :
    (labelledLossPolynomial (R ∪ A)).coeff (5*R.card+10) =
      18^(R.card+A.card) *
      (((X : ℕ[X]) ^ (5*A.card)) *
        (8+16*X^3+8*X^4+14*X^5)^(n+2-R.card-A.card)).coeff 10 := by
  classical
  rw [labelledLossPolynomial_eq (R ∪ A) (hR.trans (Finset.card_le_card Finset.subset_union_left)),
    Finset.card_union_of_disjoint hd, mul_pow, ← pow_mul, ← C_ofNat, ← map_pow, mul_assoc, coeff_C_mul]
  rw [show 5*(R.card+A.card) = 5*R.card + 5*A.card by omega, pow_add (X : ℕ[X]) (5*R.card) (5*A.card), mul_assoc]
  rw [Nat.add_comm (5*R.card) 10, coeff_X_pow_mul, Nat.sub_sub]

/-- Exact cardinality of the fibre of original 64-flag words, after any
two or more named caps are pinned. -/
theorem literalExactPinsCount {n : ℕ} (R A : Finset (Fin (n+2))) (hd : Disjoint R A)
    (hR : 2 ≤ R.card) :
      (Finset.univ.filter fun w : Fin (n+2) → Fin 64 =>
        (∀ i, returnType (w i) = 2 ↔ i ∈ R ∪ A) ∧
          6*(n+2) - literalOwnedMarkTotal w = 5*R.card+10).card =
      18^(R.card+A.card) *
      (((X : ℕ[X]) ^ (5*A.card)) *
        (8+16*X^3+8*X^4+14*X^5)^(n+2-R.card-A.card)).coeff 10 := by
  classical
  rw [← labelledLossPolynomial_coeff, exactPins_deficitTen _ _ hd hR]

private noncomputable def through : ℕ[X] := 8 + 16 * X ^ 3 + 8 * X ^ 4 + 14 * X ^ 5

private theorem through_mul_coeff (p : ℕ[X]) (d : ℕ) :
    (through * p).coeff d =
      8 * p.coeff d
        + (if 3 ≤ d then 16 * p.coeff (d - 3) else 0)
        + (if 4 ≤ d then 8 * p.coeff (d - 4) else 0)
        + (if 5 ≤ d then 14 * p.coeff (d - 5) else 0) := by
  simp only [through, add_mul, coeff_add, mul_assoc, coeff_ofNat_mul, coeff_X_pow_mul']
  split_ifs <;> simp_all

open D5.S3.Combinatorics.FacialRandomEmbeddings.MicrocanonicalCapDependence
  (normalized_through_low_diagonal)

private theorem through_coeff_normalize (k d : ℕ) :
    ((through ^ k).coeff d : ℚ) =
      8 ^ k * D5.S3.Combinatorics.FacialRandomEmbeddings.MicrocanonicalCapDependence.through k d := by
  induction k generalizing d with
  | zero =>
    simp only [pow_zero, one_mul,
      D5.S3.Combinatorics.FacialRandomEmbeddings.MicrocanonicalCapDependence.through]
    by_cases hd : d = 0 <;> simp [coeff_one, hd]
  | succ k ih =>
    rw [pow_succ' through, through_mul_coeff, pow_succ']
    simp only [D5.S3.Combinatorics.FacialRandomEmbeddings.MicrocanonicalCapDependence.through]
    split_ifs <;> simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, ih] <;> ring

private theorem through_coeff_zero (m : ℕ) : (through ^ m).coeff 0 = 8 ^ m := by
  exact_mod_cast (by
    rw [through_coeff_normalize, (normalized_through_low_diagonal m).1, mul_one] :
    ((through ^ m).coeff 0 : ℚ) = (8 : ℚ) ^ m)

private theorem through_coeff_five (k : ℕ) :
    (through ^ (k + 1)).coeff 5 = 8 ^ k * (14 * (k + 1)) := by
  have h : ((through ^ (k + 1)).coeff 5 : ℚ) = (8 : ℚ) ^ k * (14 * ((k : ℚ) + 1)) := by
    rw [through_coeff_normalize, (normalized_through_low_diagonal (k + 1)).2.2.2.2.2.1,
      pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  exact_mod_cast h

private theorem through_coeff_ten (k : ℕ) :
    (through ^ (k + 2)).coeff 10 =
      8 ^ k * (196 * (k + 2).choose 2 + 768 * (k + 2).choose 3) := by
  let m := k + 2
  have hchoose : ((m.choose 3 : ℕ) : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
    have h := Nat.choose_succ_right_eq m 2
    have h' : (m.choose 3 : ℚ) * 3 = (m.choose 2 : ℚ) * ((m : ℚ) - 2) := by
      have lifted : (m.choose 3 : ℚ) * 3 =
          (m.choose 2 : ℚ) * ((m - 2 : ℕ) : ℚ) := by exact_mod_cast h
      simpa only [Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_ofNat] using lifted
    rw [Nat.cast_choose_two] at h'
    linarith only [h']
  have h : ((through ^ m).coeff 10 : ℚ) =
      (8 : ℚ) ^ k * (196 * (m.choose 2 : ℚ) + 768 * (m.choose 3 : ℚ)) := by
    rw [through_coeff_normalize, (normalized_through_low_diagonal m).2.2.2.2.2.2.2.2,
      Nat.cast_choose_two, hchoose, show m = k + 2 by rfl, pow_add]
    ring
  exact_mod_cast h

private theorem pinnedMask_weight (r m a : ℕ) (hm : 2 ≤ m) :
    18 ^ (r + a) * (X ^ (5 * a) * through ^ (m - a)).coeff 10 =
      18 ^ r * 8 ^ (m - 2) *
        (if a = 0 then 196 * m.choose 2 + 768 * m.choose 3
          else if a = 1 then 252 * (m - 1)
          else if a = 2 then 324 else 0) := by
  by_cases h0 : a = 0
  · subst a
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 2 = k by omega]
    simpa [mul_assoc] using congrArg (fun z : ℕ => 18 ^ r * z)
      (through_coeff_ten k)
  by_cases h1 : a = 1
  · subst a
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    change 18 ^ (r + 1) * (X ^ 5 * through ^ (k + 2 - 1)).coeff 10 =
      18 ^ r * 8 ^ (k + 2 - 2) * (252 * (k + 2 - 1))
    rw [coeff_X_pow_mul', show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
    norm_num only [Nat.reduceLeDiff, ite_true, Nat.reduceSub]
    rw [through_coeff_five, pow_succ (18 : ℕ) r]
    ring
  by_cases h2 : a = 2
  · subst a
    norm_num [coeff_X_pow_mul', through_coeff_zero, pow_add]
    ring
  have hlarge : ¬ 5 * a ≤ 10 := by omega
  simp [h0, h1, h2, coeff_X_pow_mul', hlarge]

/-- The literal deficit-ten fibre, after factoring out the common count scale
on the unpinned sites. The result distinguishes every exact additional cap mask. -/
theorem literalPinnedMask_deficitTen {n : ℕ} (R A : Finset (Fin (n + 2))) (hd : Disjoint R A)
    (hR : 2 ≤ R.card) (hm : 2 ≤ n + 2 - R.card) :
    let m := n + 2 - R.card
    (Finset.univ.filter fun w : Fin (n + 2) → Fin 64 =>
      (∀ i, returnType (w i) = 2 ↔ i ∈ R ∪ A) ∧
        6 * (n + 2) - literalOwnedMarkTotal w = 5 * R.card + 10).card =
      18 ^ R.card * 8 ^ (m - 2) *
        (if A.card = 0 then 196 * m.choose 2 + 768 * m.choose 3
         else if A.card = 1 then 252 * (m - 1)
         else if A.card = 2 then 324 else 0) := by
  dsimp only
  rw [literalExactPinsCount R A hd hR]
  exact pinnedMask_weight R.card (n + 2 - R.card) A.card hm

#print axioms literalPinnedMask_deficitTen
#print axioms literalExactPinsCount
#print axioms labelledLossPolynomial_coeff
#print axioms exactPins_deficitTen

#print axioms labelledLossPolynomial_eq
end DiamondCapLabelledDeficit
