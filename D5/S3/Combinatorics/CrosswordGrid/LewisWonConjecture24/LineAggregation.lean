/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/LineAggregation
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Aggregate the ranked line-product bounds across both axes. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.GridTotals

open scoped BigOperators
open D5.S3.Combinatorics.CrosswordRookCounts

open private sameAcross_single_black_iff single_black_row_degree_product_upper from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackGeometry

open private acrossLine_mk acrossLine_special mem_acrossLineWords singleRowAt_spec singleRep_left_lt singleRep_right_lt singleWord_disjoint singleWord_ordinary from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

open private acrossCapacity_left acrossCapacity_right from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.ChoiceBound

open private mem_goodRows card_goodRows from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Defect

open private exceptional_row_product acrossDegree_transpose from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.LineProducts

open private sum_special_row_words from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.GridTotals

open private goodRows_subset_special from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Defect

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n : ℕ} {W : Finset (Cell n)}

noncomputable def acrossFactor (W : Finset (Cell n)) (k : ℕ) (w : AcrossWords W) : ℝ :=
  Real.sqrt (acrossCapacity W w ^ 2 +
    ((n : ℝ) * Real.exp (64 * k / n)) * intersectionDegree Finset.univ acrossEndpoint w)

private theorem singleWord_line (right : Bool) (s : Fin (singleRows W).card) :
    acrossLine (singleWord W right s) = (singleRowAt W s).2 := rfl

private theorem singleRowAt_surj {i : Fin n} (hi : i ∈ goodRows W) :
    ∃ s : Fin (singleRows W).card, (singleRowAt W s).2 = i := by
  classical
  obtain ⟨j, hj⟩ := mem_goodRows.mp hi
  have hm : toLex (j, i) ∈ singleRows W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  let s := (singleRows W).orderIsoOfFin rfl |>.symm ⟨toLex (j,i), hm⟩
  refine ⟨s, ?_⟩
  change (ofLex (((singleRows W).orderIsoOfFin rfl) s).val).2 = i
  simp [s]

private theorem acrossLineWords_single (s : Fin (singleRows W).card) :
    acrossLineWords W (singleRowAt W s).2 =
      {singleWord W false s, singleWord W true s} := by
  classical
  ext w
  refine Quotient.inductionOn w ?_
  intro c
  rw [mem_acrossLineWords, acrossLine_mk, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi
    have h := singleRowAt_spec (W := W) s
    have hw : ((singleRowAt W s).2, c.val.2) ∈ W := by
      rw [← hi]
      exact c.property.1
    rcases lt_or_gt_of_ne ((h.1 _).mp hw) with hl | hr
    · left
      apply Quotient.sound
      change SameAcross W c.val (singleRep W false s).val
      rcases c with ⟨⟨i, j⟩, hw, hs⟩
      change i = (singleRowAt W s).2 at hi
      subst i
      exact (sameAcross_single_black_iff h).mpr (Or.inl ⟨hl, singleRep_left_lt s⟩)
    · right
      apply Quotient.sound
      change SameAcross W c.val (singleRep W true s).val
      rcases c with ⟨⟨i, j⟩, hw, hs⟩
      change i = (singleRowAt W s).2 at hi
      subst i
      exact (sameAcross_single_black_iff h).mpr (Or.inr ⟨hr, singleRep_right_lt s⟩)
  · rintro (he | he)
    · exact (congrArg acrossLine he).trans (singleWord_line false s)
    · exact (congrArg acrossLine he).trans (singleWord_line true s)

private theorem singleWord_ne (s : Fin (singleRows W).card) :
    singleWord W false s ≠ singleWord W true s :=
  fun h => Set.disjoint_left.mp (singleWord_disjoint W) ⟨s, rfl⟩ ⟨s, h.symm⟩

private theorem good_row_product (s : Fin (singleRows W).card) {k : ℕ}
    (hsparse : 256 * k ≤ n) (ha : (singleRows W).card ≤ k)
    (hc : ((ordinaryCols W)ᶜ).card ≤ k) :
    (∏ w ∈ acrossLineWords W (singleRowAt W s).2, acrossFactor W k w) ≤
      ((n : ℝ) / 2) ^ 2 *
        Real.exp (-2 * ((singleRows W).card : ℝ) / n + 452 * ((k : ℝ) / n) ^ 2) := by
  rw [acrossLineWords_single, Finset.prod_insert (by simpa using singleWord_ne s),
    Finset.prod_singleton, acrossFactor, acrossFactor, acrossCapacity_left,
    ← show rightWordRanked W s.rev = singleWord W true s by simp [rightWordRanked],
    acrossCapacity_right,
    show rightWordRanked W s.rev = singleWord W true s by simp [rightWordRanked]]
  simp only [singleWord_ordinary, Bool.false_eq_true, ite_false, ite_true]
  exact single_black_row_degree_product_upper (singleRowAt_spec s)
    (singleRep_left_lt s) (singleRep_right_lt s) s hsparse ha hc

noncomputable def exceptionalWords (W : Finset (Cell n)) : ℕ :=
  ∑ i ∈ (ordinaryRows W)ᶜ, if i ∈ goodRows W then 0 else (acrossLineWords W i).card

/-- Regroup across words by row, retaining the ranked exponent and exceptional loss. -/
private theorem across_factors_le (W : Finset (Cell n)) {k d : ℕ}
    (hn : 0 < n) (hsparse : 256 * k ≤ n) (ha : (singleRows W).card ≤ k)
    (hc : ((ordinaryCols W)ᶜ).card ≤ k)
    (htotal : (ordinaryRows W).card + Fintype.card (AcrossWords W) = n + d)
    (hp : ∀ i ∈ (ordinaryRows W)ᶜ, 0 < (acrossLineWords W i).card) :
    let a := ((singleRows W).card : ℝ)
    (∏ w, acrossFactor W k w) ≤
      (n : ℝ) ^ Fintype.card (AcrossWords W) * (1 / 4) ^ d * (2 / 3) ^ rowExcess W *
        Real.exp (-2 * a ^ 2 / n + 452 * a * ((k : ℝ) / n) ^ 2 +
          256 * (exceptionalWords W : ℝ) * k / n) := by
  classical
  dsimp only
  let S := (ordinaryRows W)ᶜ
  let p (i : Fin n) := (acrossLineWords W i).card
  let a : ℝ := (singleRows W).card
  let e := -2 * a / n + 452 * ((k : ℝ) / n) ^ 2
  let z (i : Fin n) := if i ∈ goodRows W then e else 256 * (p i : ℝ) * k / n
  have hword : ∑ i ∈ S, p i = Fintype.card (AcrossWords W) := sum_special_row_words W
  have hpow : ∑ i ∈ S, (p i - 1) = d := by
    have h := Finset.sum_congr (s₁ := S) rfl
      (g := p) (f := fun i => (p i - 1) + 1)
      (fun i hi => Nat.sub_add_cancel (hp i hi))
    rw [Finset.sum_add_distrib, Finset.sum_const_nat (m := 1) (fun _ _ => rfl),
      Nat.mul_one, hword] at h
    have hs : (ordinaryRows W).card + S.card = n := by simp [S]
    omega
  have hz : ∑ i ∈ S, z i =
      -2 * a ^ 2 / n + 452 * a * ((k : ℝ) / n) ^ 2 +
        256 * (exceptionalWords W : ℝ) * k / n := by
    have hsplit (i : Fin n) : z i = (if i ∈ goodRows W then e else 0) +
        256 * ((if i ∈ goodRows W then 0 else p i : ℕ) : ℝ) * k / n := by
      by_cases h : i ∈ goodRows W
      · simp only [z, ite_eq_left h, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
      · simp only [z, ite_eq_right h, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Nat.cast_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (goodRows_subset_special W), Finset.sum_const,
      nsmul_eq_mul, card_goodRows]
    change a * e + 256 * (exceptionalWords W : ℝ) * k / n = _
    dsimp only [e]
    ring
  have hline (i : Fin n) (hi : i ∈ S) :
      (∏ w ∈ acrossLineWords W i, acrossFactor W k w) ≤
        ((n : ℝ) ^ p i * lineLoss (p i)) * Real.exp (z i) := by
    by_cases hg : i ∈ goodRows W
    · obtain ⟨s, rfl⟩ := singleRowAt_surj hg
      have hcard : p (singleRowAt W s).2 = 2 := by
        unfold p
        rw [acrossLineWords_single, Finset.card_insert_of_notMem (by simpa using singleWord_ne s),
          Finset.card_singleton]
      rw [hcard, show z (singleRowAt W s).2 = e by simp only [z, ite_eq_left hg]]
      convert good_row_product s hsparse ha hc using 1
      change (n : ℝ)^2 * lineLoss 2 * Real.exp e = (n / 2 : ℝ)^2 * Real.exp e
      norm_num [lineLoss]
      ring
    · rw [show z i = 256 * (p i : ℝ) * k / n by simp only [z, ite_eq_right hg]]
      exact exceptional_row_product i hg hn hsparse hc
  rw [← Finset.prod_fiberwise_of_maps_to (g := acrossLine) (t := S)
    (fun w _ => by simpa [S] using acrossLine_special w)]
  refine (Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hline).trans_eq ?_
  simp only [lineLoss, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Real.exp_sum, hword, hpow, hz]
  simp only [mul_assoc, S, p, a, rowExcess]

private theorem down_factors_eq_transpose (W : Finset (Cell n)) (k : ℕ) :
    (∏ w : DownWords W, Real.sqrt (downCapacity W w ^ 2 +
      ((n : ℝ) * Real.exp (64 * k / n)) * intersectionDegree Finset.univ downEndpoint w)) =
        ∏ w, acrossFactor (transposeGrid W) k w := by
  apply Finset.prod_bijective (downWordTranspose W) (downWordTranspose W).bijective
  · simp
  · intro w _
    rw [acrossFactor, downCapacity, acrossDegree_transpose]

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
