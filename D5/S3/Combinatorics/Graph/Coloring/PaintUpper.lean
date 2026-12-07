/- GID: D5/S3/Combinatorics/Graph/Coloring/PaintUpper
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/PaintUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Painter wins on the balanced bipartite join with a clique of size 42m. -/

import D5.S3.Combinatorics.Graph.Coloring.PaintGame
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! # A linear upper bound for Sikora's painting threshold -/

namespace D5.S3.Combinatorics.Graph.Coloring.PaintUpper

open PaintGame
open scoped BigOperators

/-- The weight of a remaining side vertex with `t` tokens and `r` remaining
clique vertices. A painted vertex is removed from the sum. -/
def weight (r t : ℕ) : ℚ := (2 : ℚ) ^ r / (2 : ℚ) ^ t

private theorem weight_pos (r t : ℕ) : 0 < weight r t := by
  unfold weight
  positivity

/-- A marked side vertex that remains after a side choice doubles its weight. -/
private theorem weight_marked_side (r t : ℕ) (ht : 0 < t) :
    weight r (t - 1) = 2 * weight r t := by
  have ht' : t = (t - 1) + 1 := by omega
  conv_rhs => rw [ht']
  rw [weight, weight, pow_succ]
  have hpow : (2 : ℚ) ^ (t - 1) ≠ 0 := by positivity
  field_simp

/-- An unmarked side vertex halves its weight on a clique choice. -/
private theorem weight_unmarked_clique (r t : ℕ) (hr : 0 < r) :
    weight (r - 1) t = weight r t / 2 := by
  have hr' : r = (r - 1) + 1 := by omega
  conv_rhs => rw [hr']
  rw [weight, weight, pow_succ]
  have hpow : (2 : ℚ) ^ t ≠ 0 := by positivity
  field_simp

/-- A marked side vertex keeps its weight on a clique choice. -/
private theorem weight_marked_clique (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    weight (r - 1) (t - 1) = weight r t := by
  rw [weight_marked_side (r - 1) t ht, weight_unmarked_clique r t hr]
  ring

/-- Each argument is a pre-round subtotal. On a clique choice the marked
subtotals stay fixed and the unmarked subtotals halve. In phase one the
trigger is that the unmarked subtotal in A exceeds `1 / 8`. -/
private theorem phase_one_clique_drop {markedA unmarkedA markedB unmarkedB : ℚ}
    (hA : 1 / 8 < unmarkedA) (hB : 0 ≤ unmarkedB) :
    (markedA + unmarkedA / 2) + (markedB + unmarkedB / 2) + 1 / 16 <
      (markedA + unmarkedA) + (markedB + unmarkedB) := by
  linarith

abbrev Pos (m k : ℕ) := Position (sikoraParts m k)
abbrev V (m k : ℕ) := Vertex (sikoraParts m k)

variable {m k : ℕ}

def sideA (k : ℕ) : Fin (k + 2) := ⟨0, by omega⟩
def sideB (k : ℕ) : Fin (k + 2) := ⟨1, by omega⟩

def clique (S : Finset (V m k)) : Finset (V m k) :=
  S.filter fun v => 2 ≤ v.1.val

def cliqueCount (p : Pos m k) : ℕ := (clique p.remaining).card

def CliqueBudget (p : Pos m k) (slack : ℕ) : Prop :=
  ∀ v ∈ clique p.remaining, cliqueCount p + slack ≤ p.tokens v

def subtotal (p : Pos m k) (S : Finset (V m k)) (i : Fin (k + 2)) : ℚ :=
  ∑ v ∈ inPart S i, weight (cliqueCount p) (p.tokens v)

def sideWeight (p : Pos m k) (i : Fin (k + 2)) : ℚ := subtotal p p.remaining i

private theorem subtotal_nonneg (p : Pos m k) (S : Finset (V m k)) (i : Fin (k + 2)) :
    0 ≤ subtotal p S i :=
  Finset.sum_nonneg fun v _ => (weight_pos (cliqueCount p) (p.tokens v)).le

private theorem sideWeight_nonneg (p : Pos m k) (i : Fin (k + 2)) :
    0 ≤ sideWeight p i :=
  subtotal_nonneg p p.remaining i

private theorem sum_side_split {p : Pos m k} {M : Finset (V m k)}
    (hm : LegalMark p M) (i : Fin (k + 2)) (f : V m k → ℚ) :
    ∑ v ∈ inPart p.remaining i, f v =
      (∑ v ∈ inPart M i, f v) + ∑ v ∈ inPart (p.remaining \ M) i, f v := by
  have hu : inPart M i ∪ inPart (p.remaining \ M) i = inPart p.remaining i := by
    ext v
    simp only [inPart, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨hv, hi⟩ | ⟨⟨hv, _⟩, hi⟩)
      · exact ⟨hm.2 hv, hi⟩
      · exact ⟨hv, hi⟩
    · intro ⟨hv, hi⟩
      by_cases h : v ∈ M
      · exact Or.inl ⟨h, hi⟩
      · exact Or.inr ⟨⟨hv, h⟩, hi⟩
  rw [← hu, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun v hv hw =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hv).1

private theorem sideWeight_split {p : Pos m k} {M : Finset (V m k)}
    (hm : LegalMark p M) (i : Fin (k + 2)) :
    sideWeight p i = subtotal p M i + subtotal p (p.remaining \ M) i :=
  sum_side_split hm i _

private theorem clique_next_side (p : Pos m k) (M : Finset (V m k))
    {i : Fin (k + 2)} (hi : i.val < 2) :
    clique (next p M (inPart M i)).remaining = clique p.remaining := by
  ext v
  simp only [clique, next, inPart, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · exact fun ⟨⟨hv, _⟩, hc⟩ => ⟨hv, hc⟩
  · intro ⟨hv, hc⟩
    refine ⟨⟨hv, ?_⟩, hc⟩
    rintro ⟨_, rfl⟩
    omega

private theorem clique_next_clique (p : Pos m k) (M : Finset (V m k)) (v : V m k) :
    clique (next p M {v}).remaining = (clique p.remaining).erase v := by
  ext w
  simp only [clique, next, Finset.mem_filter, Finset.mem_erase,
    Finset.mem_sdiff, Finset.mem_singleton]
  tauto

private theorem count_next_clique {p : Pos m k} {M : Finset (V m k)}
    (hm : LegalMark p M) {v : V m k} (hv : v ∈ clique M) :
    cliqueCount (next p M {v}) = cliqueCount p - 1 := by
  have hv' := Finset.mem_filter.mp hv
  unfold cliqueCount
  have hmem : v ∈ clique p.remaining := Finset.mem_filter.mpr ⟨hm.2 hv'.1, hv'.2⟩
  rw [clique_next_clique, Finset.card_erase_of_mem hmem]

private theorem count_pos {p : Pos m k} {M : Finset (V m k)}
    (hm : LegalMark p M) {v : V m k} (hv : v ∈ clique M) : 0 < cliqueCount p := by
  have hv' := Finset.mem_filter.mp hv
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hm.2 hv'.1, hv'.2⟩⟩

private theorem cliqueBudget_next_side {p : Pos m k} {M : Finset (V m k)}
    {i : Fin (k + 2)} (hi : i.val < 2) {slack slack' : ℕ}
    (hb : CliqueBudget p slack) (hle : slack' ≤ slack)
    (hmark : (clique M).Nonempty → slack' + 1 ≤ slack) :
    CliqueBudget (next p M (inPart M i)) slack' := by
  unfold CliqueBudget
  have hc := clique_next_side p M hi
  have hr : cliqueCount (next p M (inPart M i)) = cliqueCount p := congrArg Finset.card hc
  rw [hc, hr]
  intro v hv
  have ht := hb v hv
  by_cases h : v ∈ M
  · have hlt := hmark ⟨v, Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hv).2⟩⟩
    simp only [next, ite_eq_left h]
    omega
  · simp only [next, ite_eq_right h]
    omega

private theorem cliqueBudget_next_clique {p : Pos m k} {M : Finset (V m k)}
    (hm : LegalMark p M) {v : V m k} (hv : v ∈ clique M)
    {slack : ℕ} (hb : CliqueBudget p slack) :
    CliqueBudget (next p M {v}) slack := by
  unfold CliqueBudget
  rw [clique_next_clique, count_next_clique hm hv]
  intro w hw
  have ht := hb w (Finset.mem_erase.mp hw).2
  have hr := count_pos hm hv
  by_cases h : w ∈ M
  · simp only [next, ite_eq_left h]
    omega
  · simp only [next, ite_eq_right h]
    omega

private theorem weight_next_same_side {p : Pos m k} {M : Finset (V m k)}
    {i : Fin (k + 2)} (hi : i.val < 2) :
    sideWeight (next p M (inPart M i)) i = subtotal p (p.remaining \ M) i := by
  have hset : inPart (next p M (inPart M i)).remaining i = inPart (p.remaining \ M) i := by
    ext v
    simp only [inPart, next, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hr : cliqueCount (next p M (inPart M i)) = cliqueCount p :=
    congrArg Finset.card (clique_next_side p M hi)
  unfold sideWeight subtotal
  rw [hset, hr]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [inPart, Finset.mem_filter, Finset.mem_sdiff] at hv
  simp [next, hv.1.2]

private theorem weight_next_other_side {p : Pos m k} {M : Finset (V m k)}
    (hs : Safe p) (hm : LegalMark p M) {i j : Fin (k + 2)} (hi : i.val < 2)
    (hij : i ≠ j) :
    sideWeight (next p M (inPart M i)) j =
      2 * subtotal p M j + subtotal p (p.remaining \ M) j := by
  have hset : inPart (next p M (inPart M i)).remaining j = inPart p.remaining j := by
    ext v
    simp only [next, inPart, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · exact fun ⟨⟨hv, _⟩, hj⟩ => ⟨hv, hj⟩
    · intro ⟨hv, hj⟩
      exact ⟨⟨hv, fun h => hij (h.2.symm.trans hj)⟩, hj⟩
  have hr : cliqueCount (next p M (inPart M i)) = cliqueCount p :=
    congrArg Finset.card (clique_next_side p M hi)
  unfold sideWeight subtotal
  rw [hset, hr, Finset.mul_sum]
  rw [sum_side_split hm j]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    have h := (Finset.mem_filter.mp hv).1
    simpa only [next, ite_eq_left h] using weight_marked_side _ _ (hs v (hm.2 h))
  · apply Finset.sum_congr rfl
    intro v hv
    have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    simp only [next, ite_eq_right h]

private theorem weight_next_clique {p : Pos m k} {M : Finset (V m k)}
    (hs : Safe p) (hm : LegalMark p M) {v : V m k} (hv : v ∈ clique M)
    {i : Fin (k + 2)} (hi : i.val < 2) :
    sideWeight (next p M {v}) i = subtotal p M i + subtotal p (p.remaining \ M) i / 2 := by
  have hset : inPart (next p M {v}).remaining i = inPart p.remaining i := by
    ext w
    simp only [inPart, next, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · exact fun ⟨⟨hw, _⟩, hwi⟩ => ⟨hw, hwi⟩
    · intro ⟨hw, hwi⟩
      refine ⟨⟨hw, ?_⟩, hwi⟩
      rintro rfl
      have hc := (Finset.mem_filter.mp hv).2
      have he := congrArg Fin.val hwi
      omega
  unfold sideWeight subtotal
  rw [hset, count_next_clique hm hv, sum_side_split hm i, Finset.sum_div]
  have hr := count_pos hm hv
  congr 1
  · apply Finset.sum_congr rfl
    intro w hw
    have h := (Finset.mem_filter.mp hw).1
    simpa only [next, ite_eq_left h] using weight_marked_clique _ _ hr (hs w (hm.2 h))
  · apply Finset.sum_congr rfl
    intro w hw
    have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    simpa only [next, ite_eq_right h] using weight_unmarked_clique _ _ hr

private theorem sideA_lt (k : ℕ) : (sideA k).val < 2 := by simp [sideA]
private theorem sideB_lt (k : ℕ) : (sideB k).val < 2 := by simp [sideB]

private theorem sides_ne (k : ℕ) : sideA k ≠ sideB k := by
  intro h
  have he := congrArg Fin.val h
  simp [sideA, sideB] at he

private theorem side_of_not_clique (i : Fin (k + 2)) (h : ¬ 2 ≤ i.val) :
    i = sideA k ∨ i = sideB k := by
  by_cases hz : i.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

/-- The clique budget protects clique vertices, and a side weight below the
weight of a zero-token vertex protects that side. -/
theorem safe_of_sideWeights {p : Pos m k} {slack : ℕ} (hb : CliqueBudget p slack)
    (hA : sideWeight p (sideA k) < (2 : ℚ) ^ cliqueCount p)
    (hB : sideWeight p (sideB k) < (2 : ℚ) ^ cliqueCount p) : Safe p := by
  intro v hv
  by_cases hc : 2 ≤ v.1.val
  · have hmem : v ∈ clique p.remaining := Finset.mem_filter.mpr ⟨hv, hc⟩
    have hr : 0 < cliqueCount p := Finset.card_pos.mpr ⟨v, hmem⟩
    have ht := hb v hmem
    omega
  by_contra! hz
  have ht : p.tokens v = 0 := by omega
  have hsingle (i : Fin (k + 2)) (hi : v.1 = i) :
      (2 : ℚ) ^ cliqueCount p ≤ sideWeight p i := by
    simpa [sideWeight, subtotal, inPart, weight, ht] using
      (Finset.single_le_sum (f := fun w => weight (cliqueCount p) (p.tokens w))
        (fun w _ => (weight_pos (cliqueCount p) (p.tokens w)).le)
        (Finset.mem_filter.mpr ⟨hv, hi⟩ : v ∈ inPart p.remaining i))
  rcases side_of_not_clique v.1 hc with hi | hi
  · exact (not_lt_of_ge (hsingle _ hi)) hA
  · exact (not_lt_of_ge (hsingle _ hi)) hB

private theorem singleton_reply {M : Finset (V m k)} {v : V m k}
    (hv : v ∈ clique M) : LegalReply M {v} := by
  simp [LegalReply, (Finset.mem_filter.mp hv).1]

/-- On a round without a clique mark, choosing the side with the larger
scaled marked weight preserves the scaled potential and clique budget. -/
private theorem free_reply {p : Pos m k} {M : Finset (V m k)}
    (hs : Safe p) (hm : LegalMark p M) (hc : ¬ (clique M).Nonempty)
    {slack : ℕ} (hb : CliqueBudget p slack) (a b : ℚ) :
    ∃ P, LegalReply M P ∧ CliqueBudget (next p M P) slack ∧
      cliqueCount (next p M P) = cliqueCount p ∧
      a * sideWeight (next p M P) (sideA k) + b * sideWeight (next p M P) (sideB k) ≤
        a * sideWeight p (sideA k) + b * sideWeight p (sideB k) := by
  have hA := sideWeight_split hm (sideA k)
  have hB := sideWeight_split hm (sideB k)
  by_cases h : b * subtotal p M (sideB k) ≤ a * subtotal p M (sideA k)
  · refine ⟨_, legalReply_inPart M (sideA k),
      cliqueBudget_next_side (sideA_lt k) hb le_rfl (fun hne => (hc hne).elim),
      congrArg Finset.card (clique_next_side p M (sideA_lt k)), ?_⟩
    rw [weight_next_same_side (sideA_lt k),
      weight_next_other_side hs hm (sideA_lt k) (sides_ne k), hA, hB]
    linarith
  · refine ⟨_, legalReply_inPart M (sideB k),
      cliqueBudget_next_side (sideB_lt k) hb le_rfl (fun hne => (hc hne).elim),
      congrArg Finset.card (clique_next_side p M (sideB_lt k)), ?_⟩
    rw [weight_next_same_side (sideB_lt k),
      weight_next_other_side hs hm (sideB_lt k) (sides_ne k).symm, hA, hB]
    linarith

def totalWeight (p : Pos m k) : ℚ := sideWeight p (sideA k) + sideWeight p (sideB k)

/-- After both permitted side replies, the remaining clique has its token
budget and the small total side weight stays invariant through play. -/
theorem winning_final_phase (p : Pos m k) (hb : CliqueBudget p 0)
    (hw : totalWeight p ≤ 5 / 8) : Winning p := by
  induction p using round_wellFounded.induction with
  | h p ih =>
    have hA := sideWeight_nonneg p (sideA k)
    have hB := sideWeight_nonneg p (sideB k)
    have hpow : (1 : ℚ) ≤ 2 ^ cliqueCount p :=
      one_le_pow₀ (by norm_num)
    have hs : Safe p := safe_of_sideWeights hb
      (by unfold totalWeight at hw; linarith)
      (by unfold totalWeight at hw; linarith)
    apply (winning_iff p).mpr
    refine ⟨hs, fun M hm => ?_⟩
    by_cases hc : (clique M).Nonempty
    · obtain ⟨v, hv⟩ := hc
      have hp := singleton_reply hv
      refine ⟨{v}, hp, ih _ ⟨hs, M, {v}, hm, hp, rfl⟩
        (cliqueBudget_next_clique hm hv hb) ?_⟩
      unfold totalWeight at hw ⊢
      rw [weight_next_clique hs hm hv (sideA_lt k), weight_next_clique hs hm hv (sideB_lt k)]
      rw [sideWeight_split hm (sideA k), sideWeight_split hm (sideB k)] at hw
      linarith [subtotal_nonneg p (p.remaining \ M) (sideA k),
        subtotal_nonneg p (p.remaining \ M) (sideB k)]
    · obtain ⟨P, hp, hb', _, hle⟩ := free_reply hs hm hc hb 1 1
      exact ⟨P, hp, ih _ ⟨hs, M, P, hm, hp, rfl⟩ hb'
        ((by simpa [totalWeight] using hle : totalWeight (next p M P) ≤ totalWeight p).trans hw)⟩

private theorem safe_of_cliqueCount {p : Pos m k} {slack : ℕ} (hb : CliqueBudget p slack)
    (hr : (2 * (m : ℚ)) ≤ cliqueCount p) (hA : sideWeight p (sideA k) ≤ 2 * (m : ℚ))
    (hB : sideWeight p (sideB k) ≤ 2 * (m : ℚ)) : Safe p := by
  have hpow : (cliqueCount p : ℚ) < 2 ^ cliqueCount p := by
    exact_mod_cast (cliqueCount p).lt_two_pow_self
  exact safe_of_sideWeights hb (hA.trans_lt (hr.trans_lt hpow)) (hB.trans_lt (hr.trans_lt hpow))

private theorem weight_other_side_le {p : Pos m k} {M : Finset (V m k)}
    (hs : Safe p) (hm : LegalMark p M) {i j : Fin (k + 2)} (hi : i.val < 2) (hij : i ≠ j) :
    sideWeight (next p M (inPart M i)) j ≤ 2 * sideWeight p j := by
  rw [weight_next_other_side hs hm hi hij, sideWeight_split hm j]
  linarith [subtotal_nonneg p (p.remaining \ M) j]

private theorem count_next_clique_cast {p : Pos m k} {M : Finset (V m k)}
    (hm : LegalMark p M) {v : V m k} (hv : v ∈ clique M) :
    (cliqueCount (next p M {v}) : ℚ) = (cliqueCount p : ℚ) - 1 := by
  rw [count_next_clique hm hv, Nat.cast_sub (count_pos hm hv)]
  norm_num

/-- The phase-two potential multiplied by `m`, so each clique choice
spends at least `1/16` in either phase. -/
private def scaledWeight (p : Pos m k) : ℚ :=
  (8 * (m : ℚ)) * sideWeight p (sideA k) + sideWeight p (sideB k)

-- Sixteen times the potential plus the reserved clique count fits within
-- the remaining clique. A clique reply spends one vertex and at least 1/16.
private theorem winning_phase_two (hmpos : 0 < m) (p : Pos m k)
    (hb : CliqueBudget p 1) (hw : scaledWeight p ≤ 2 * (m : ℚ))
    (hcredit : 16 * scaledWeight p + 2 * (m : ℚ) ≤ cliqueCount p) : Winning p := by
  have hmRat : (1 : ℚ) ≤ m := by exact_mod_cast hmpos
  have hcoeff : (0 : ℚ) < 8 * (m : ℚ) := by linarith
  induction p using round_wellFounded.induction with
  | h p ih =>
    have hA := sideWeight_nonneg p (sideA k)
    have hB := sideWeight_nonneg p (sideB k)
    have hscaledA := mul_nonneg hcoeff.le hA
    have hWnonneg : 0 ≤ scaledWeight p := add_nonneg hscaledA hB
    have hAquarter : sideWeight p (sideA k) ≤ 1 / 4 := by
      apply le_of_mul_le_mul_left ?_ hcoeff
      unfold scaledWeight at hw
      linarith
    have hs : Safe p := safe_of_cliqueCount hb
      (by linarith) (by linarith) (by unfold scaledWeight at hw; linarith)
    apply (winning_iff p).mpr
    refine ⟨hs, fun M hm => ?_⟩
    by_cases hc : (clique M).Nonempty
    · by_cases hu : subtotal p (p.remaining \ M) (sideB k) ≤ 1 / 8
      · refine ⟨_, legalReply_inPart M (sideB k), winning_final_phase _
          (cliqueBudget_next_side (sideB_lt k) hb (by omega) (fun _ => by omega)) ?_⟩
        unfold totalWeight
        rw [weight_next_same_side (sideB_lt k)]
        linarith [weight_other_side_le hs hm (sideB_lt k) (sides_ne k).symm]
      · obtain ⟨v, hv⟩ := hc
        have hp := singleton_reply hv
        have hdrop : scaledWeight (next p M {v}) + 1 / 16 ≤ scaledWeight p := by
          have hleA : sideWeight (next p M {v}) (sideA k) ≤ sideWeight p (sideA k) := by
            rw [weight_next_clique hs hm hv (sideA_lt k), sideWeight_split hm (sideA k)]
            linarith [subtotal_nonneg p (p.remaining \ M) (sideA k)]
          have hleB : sideWeight (next p M {v}) (sideB k) + 1 / 16 ≤
              sideWeight p (sideB k) := by
            rw [weight_next_clique hs hm hv (sideB_lt k), sideWeight_split hm (sideB k)]
            linarith
          unfold scaledWeight
          linarith [mul_le_mul_of_nonneg_left hleA hcoeff.le]
        exact ⟨{v}, hp, ih _ ⟨hs, M, {v}, hm, hp, rfl⟩ (cliqueBudget_next_clique hm hv hb)
          (by linarith) (by rw [count_next_clique_cast hm hv]; linarith)⟩
    · obtain ⟨P, hp, hb', hr, hle⟩ := free_reply hs hm hc hb (8 * (m : ℚ)) 1
      have hW : scaledWeight (next p M P) ≤ scaledWeight p := by
        simpa [scaledWeight] using hle
      exact ⟨P, hp, ih _ ⟨hs, M, P, hm, hp, rfl⟩ hb'
        (hW.trans hw) (by rw [hr]; linarith)⟩

-- Phase one reserves 34 * m clique vertices. This leaves room for the
-- phase-two initial charge of 32 * m and its reserve of 2 * m.
private theorem winning_phase_one (hmpos : 0 < m) (p : Pos m k)
    (hb : CliqueBudget p 2) (hw : totalWeight p ≤ (m : ℚ) / 2)
    (hcredit : 16 * totalWeight p + 34 * (m : ℚ) ≤ cliqueCount p) : Winning p := by
  have hmRat : (0 : ℚ) < m := by exact_mod_cast hmpos
  induction p using round_wellFounded.induction with
  | h p ih =>
    have hA := sideWeight_nonneg p (sideA k)
    have hB := sideWeight_nonneg p (sideB k)
    have htotal : 0 ≤ totalWeight p := add_nonneg hA hB
    have hs : Safe p := safe_of_cliqueCount hb (by linarith)
      (by unfold totalWeight at hw; linarith) (by unfold totalWeight at hw; linarith)
    apply (winning_iff p).mpr
    refine ⟨hs, fun M hm => ?_⟩
    by_cases hc : (clique M).Nonempty
    · by_cases hu : subtotal p (p.remaining \ M) (sideA k) ≤ 1 / 8
      · have hW : scaledWeight (next p M (inPart M (sideA k))) ≤ 2 * (m : ℚ) := by
          unfold scaledWeight
          rw [weight_next_same_side (sideA_lt k)]
          have hleA := mul_le_mul_of_nonneg_left hu (show 0 ≤ 8 * (m : ℚ) by positivity)
          have hleB := weight_other_side_le hs hm (sideA_lt k) (sides_ne k)
          unfold totalWeight at hw
          linarith
        have hr : cliqueCount (next p M (inPart M (sideA k))) = cliqueCount p :=
          congrArg Finset.card (clique_next_side p M (sideA_lt k))
        exact ⟨_, legalReply_inPart M (sideA k), winning_phase_two hmpos _
          (cliqueBudget_next_side (sideA_lt k) hb (by omega) (fun _ => by omega))
          hW (by rw [hr]; linarith)⟩
      · obtain ⟨v, hv⟩ := hc
        have hp := singleton_reply hv
        have hdrop : totalWeight (next p M {v}) + 1 / 16 < totalWeight p := by
          unfold totalWeight
          rw [weight_next_clique hs hm hv (sideA_lt k), weight_next_clique hs hm hv (sideB_lt k),
            sideWeight_split hm (sideA k), sideWeight_split hm (sideB k)]
          exact phase_one_clique_drop (lt_of_not_ge hu) (subtotal_nonneg p _ _)
        exact ⟨{v}, hp, ih _ ⟨hs, M, {v}, hm, hp, rfl⟩ (cliqueBudget_next_clique hm hv hb)
          (by linarith) (by rw [count_next_clique_cast hm hv]; linarith)⟩
    · obtain ⟨P, hp, hb', hr, hle⟩ := free_reply hs hm hc hb 1 1
      have hW : totalWeight (next p M P) ≤ totalWeight p := by
        simpa [totalWeight] using hle
      exact ⟨P, hp, ih _ ⟨hs, M, P, hm, hp, rfl⟩ hb'
        (hW.trans hw) (by rw [hr]; linarith)⟩

private theorem initial_cliqueCount (m k : ℕ) :
    cliqueCount (initial (sikoraParts m k) (k + 2)) = k := by
  change (clique (Finset.univ : Finset (V m k))).card = k
  apply Eq.trans _ (Finset.card_range k)
  refine Finset.card_bij (fun v _ => v.1.val - 2) ?_ ?_ ?_
  · intro v hv
    apply Finset.mem_range.mpr
    have hr := v.1.isLt
    have hv' := (Finset.mem_filter.mp hv).2
    omega
  · intro v hv w hw he
    have hv' := (Finset.mem_filter.mp hv).2
    have hw' := (Finset.mem_filter.mp hw).2
    have hpart : v.1 = w.1 := Fin.ext (by omega)
    rcases v with ⟨i, v⟩
    rcases w with ⟨j, w⟩
    change i = j at hpart
    subst j
    change 2 ≤ i.val at hv'
    have hsize : sikoraParts m k i = 1 := ite_eq_right (by omega)
    have hsub : Subsingleton (Fin (sikoraParts m k i)) := by
      rw [hsize]
      infer_instance
    rw [hsub.elim w v]
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    let i : Fin (k + 2) := ⟨d + 2, by omega⟩
    have hsize : sikoraParts m k i = 1 := by simp [sikoraParts, i]
    refine ⟨⟨i, ⟨0, by simp [hsize]⟩⟩, ?_, by simp [i]⟩
    simp [clique, i]

private theorem initial_sideCard {i : Fin (k + 2)} (hi : i.val < 2) :
    (inPart (Finset.univ : Finset (V m k)) i).card = m := by
  have hsize : sikoraParts m k i = m := ite_eq_left hi
  rw [← Finset.card_range m]
  refine Finset.card_bij (fun v _ => v.2.val) ?_ ?_ ?_
  · intro v hv
    have hpart := (Finset.mem_filter.mp hv).2
    apply Finset.mem_range.mpr
    simpa [hpart, hsize] using v.2.isLt
  · intro v hv w hw he
    have hpart := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
    rcases v with ⟨j, v⟩
    rcases w with ⟨l, w⟩
    change j = l at hpart
    subst l
    have hvertex : v = w := Fin.ext he
    rw [hvertex]
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    exact ⟨⟨i, ⟨d, by simpa [hsize] using hd'⟩⟩, by simp [inPart], rfl⟩

private theorem initial_sideWeight {i : Fin (k + 2)} (hi : i.val < 2) :
    sideWeight (initial (sikoraParts m k) (k + 2)) i = (m : ℚ) / 4 := by
  have hweight : weight k (k + 2) = 1 / 4 := by
    unfold weight
    rw [pow_add]
    have hn : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp
    norm_num
  unfold sideWeight subtotal
  rw [initial_cliqueCount]
  change (∑ _v ∈ inPart (Finset.univ : Finset (V m k)) i, weight k (k + 2)) = _
  rw [hweight, Finset.sum_const, initial_sideCard hi]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- A clique of size `42 * m` makes the graph paintable with `42 * m + 2` tokens. -/
theorem sikora_paintable_upper (m : ℕ) (hm : 0 < m) : SikoraPaintable m (42 * m) := by
  let k := 42 * m
  change Winning (initial (sikoraParts m k) (k + 2))
  have hW : totalWeight (initial (sikoraParts m k) (k + 2)) = (m : ℚ) / 2 := by
    unfold totalWeight
    rw [initial_sideWeight (sideA_lt k), initial_sideWeight (sideB_lt k)]
    ring
  apply winning_phase_one hm
  · unfold CliqueBudget
    rw [initial_cliqueCount]
    exact fun _ _ => le_rfl
  · exact hW.le
  · rw [hW, initial_cliqueCount]
    push_cast [k]
    linarith

end D5.S3.Combinatorics.Graph.Coloring.PaintUpper
