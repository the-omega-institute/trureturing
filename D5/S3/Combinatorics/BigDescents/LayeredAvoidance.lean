/- GID: D5/S3/Combinatorics/BigDescents/LayeredAvoidance
   generality: G
   mirror-B: none(waiver:covered-by-big-descent-distribution-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The zero-score distribution for avoiders of 231 and 312. -/

import D5.S3.Combinatorics.BigDescents.SkewAvoidance
import D5.S3.Combinatorics.BigDescents.WeightedCompositions
import Mathlib.Data.List.Permutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

open D5.S3.Combinatorics.Nonnesting
open NonnestingDefs

/-- Reflect the values of a permutation of [n]. -/
private def layeredComplement (n : ℕ) (p : List ℕ) : List ℕ :=
  p.map (fun v => n + 1 - v)

private theorem layered_word_bounds (n : ℕ) (p : List ℕ)
    (hp : p.Perm (List.range' 1 n)) (v : ℕ) (hv : v ∈ p) :
    1 ≤ v ∧ v ≤ n := by
  have h := List.mem_range'_1.mp (hp.mem_iff.mp hv)
  omega

private theorem layeredComplement_perm (n : ℕ) (p : List ℕ)
    (hp : p.Perm (List.range' 1 n)) :
    (layeredComplement n p).Perm (List.range' 1 n) := by
  have hreverse : layeredComplement n (List.range' 1 n) =
      (List.range' 1 n).reverse := by
    unfold layeredComplement
    rw [List.reverse_range', List.range'_eq_map_range, List.map_map]
    apply List.map_congr_left
    intro value hvalue
    dsimp
    omega
  have hm : (layeredComplement n p).Perm (layeredComplement n (List.range' 1 n)) := hp.map _
  rw [hreverse] at hm
  exact hm.trans (List.reverse_perm _)

private theorem layeredComplement_twice (n : ℕ) (p : List ℕ)
    (hp : p.Perm (List.range' 1 n)) :
    layeredComplement n (layeredComplement n p) = p := by
  unfold layeredComplement
  rw [List.map_map]
  conv_rhs => rw [← List.map_id p]
  apply List.map_congr_left
  intro value hvalue
  have := layered_word_bounds n p hp value hvalue
  dsimp
  omega

private theorem layered_pattern_bounds (r : List ℕ) (hr : r.Perm [1, 2, 3])
    (v : ℕ) (hv : v ∈ r) : 1 ≤ v ∧ v ≤ 3 := by
  have h := hr.mem_iff.mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> omega

private theorem layered_letters_three (r : List ℕ) (hr : r.Perm [1, 2, 3]) :
    letters r = 3 := by
  have h := hr.foldr_eq (f := max) 0
  simpa [letters] using h

private theorem layeredComplement_pattern (r : List ℕ) (hr : r.Perm [1, 2, 3]) :
    (layeredComplement 3 r).Perm [1, 2, 3] := by
  exact (hr.map (fun v => 4 - v)).trans (show ([1, 2, 3].map (fun v : ℕ => 4 - v)).Perm [1, 2, 3] by decide)

/-- Value complement transports all six classical patterns of length three. -/
private theorem layeredComplement_occurs (n : ℕ) (r p : List ℕ)
    (hr : r.Perm [1, 2, 3]) (hp : p.Perm (List.range' 1 n)) :
    Occurs r p → Occurs (layeredComplement 3 r) (layeredComplement n p) := by
  have hletters := layered_letters_three r hr
  have hcomp := layered_letters_three _ (layeredComplement_pattern r hr)
  rintro ⟨witness, hinc, hmem, hsub, _⟩
  let reflected : ℕ → ℕ := fun rank => n + 1 - witness (4 - rank)
  have witness_bounds (rank : ℕ) (hlow : 1 ≤ rank) (hhigh : rank ≤ 3) :
      1 ≤ witness rank ∧ witness rank ≤ n :=
    layered_word_bounds n p hp _ (hmem rank hlow (by simpa [hletters] using hhigh))
  refine ⟨reflected, ?_, ?_, ?_, by simp⟩
  · intro rank hlow hhigh
    rw [hcomp] at hhigh
    have hstep := hinc (3 - rank) (by omega) (by rw [hletters]; omega)
    have hindex : 3 - rank + 1 = 4 - rank := by omega
    rw [hindex] at hstep
    have hbound := witness_bounds (4 - rank) (by omega) (by omega)
    dsimp [reflected]
    have hnext : 4 - (rank + 1) = 3 - rank := by omega
    rw [hnext]
    omega
  · intro rank hlow hhigh
    rw [hcomp] at hhigh
    exact List.mem_map.mpr ⟨witness (4 - rank),
      hmem (4 - rank) (by omega) (by rw [hletters]; omega), rfl⟩
  · have hmapped := hsub.map (fun value => n + 1 - value)
    convert hmapped using 1 <;> try rfl
    unfold layeredComplement
    simp only [List.map_map]
    apply List.map_congr_left
    intro value hvalue
    have := layered_pattern_bounds r hr value hvalue
    dsimp [reflected]
    congr 2
    omega

private theorem layeredComplement_occurs_iff (n : ℕ) (r p : List ℕ)
    (hr : r.Perm [1, 2, 3]) (hp : p.Perm (List.range' 1 n)) :
    Occurs (layeredComplement 3 r) (layeredComplement n p) ↔ Occurs r p := by
  constructor
  · intro h
    have hback := layeredComplement_occurs n _ _ (layeredComplement_pattern r hr)
      (layeredComplement_perm n p hp) h
    have hr' : r.Perm (List.range' 1 3) := hr
    rw [layeredComplement_twice 3 r hr', layeredComplement_twice n p hp] at hback
    exact hback
  · exact layeredComplement_occurs n r p hr hp

private theorem layered_pair_split (p : List ℕ) (a b : ℕ)
    (h : (a, b) ∈ p.consecutivePairs) :
    ∃ pre post : List ℕ, p = pre ++ a :: b :: post := by
  induction p with
  | nil => simp [List.consecutivePairs] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.consecutivePairs] at h
    | cons y ys =>
      simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨[], ys, rfl⟩
      · obtain ⟨pre, post, heq⟩ := ih h
        exact ⟨x :: pre, post, congrArg (List.cons x) heq⟩

private theorem layered_occurs_of_sublist (r p : List ℕ)
    (hr : r.Perm [1, 2, 3]) (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (hsub : (r.map (fun i => if i = 1 then a else if i = 2 then b else c)).Sublist p) :
    Occurs r p := by
  let x : ℕ → ℕ := fun i => if i = 1 then a else if i = 2 then b else c
  refine ⟨x, ?_, ?_, hsub, by simp⟩
  · intro i hi hlt
    rw [layered_letters_three r hr] at hlt
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl
    · simpa [x] using hab
    · simpa [x] using hbc
  · intro i hi hle
    apply hsub.subset
    apply List.mem_map.mpr
    refine ⟨i, hr.mem_iff.mpr ?_, rfl⟩
    rw [layered_letters_three r hr] at hle
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- Avoidance of the two layered forbidden triples precludes any big descent.
A missing intermediate value would have to precede or follow the adjacent pair. -/
private theorem layered_count_big_descents_zero (n : ℕ) (p : List ℕ)
    (hp : p.Perm (List.range' 1 n))
    (h231 : ¬ Occurs [2, 3, 1] p) (h312 : ¬ Occurs [3, 1, 2] p) :
    p.consecutivePairs.countP (fun q => decide (q.2 + 1 < q.1)) = 0 := by
  apply List.countP_eq_zero.mpr
  rintro ⟨a, b⟩ hpair
  intro hgap
  have hgap' : b + 1 < a := of_decide_eq_true hgap
  obtain ⟨pre, post, hform⟩ := layered_pair_split p a b hpair
  have ha : a ∈ p := by rw [hform]; simp
  have hb : b ∈ p := by rw [hform]; simp
  have hbnd := layered_word_bounds n p hp b hb
  have habnd := layered_word_bounds n p hp a ha
  let z := b + 1
  have hzp : z ∈ p := hp.symm.subset (List.mem_range'_1.mpr ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩)
  have hzna : z ≠ a := by dsimp [z]; omega
  have hznb : z ≠ b := by dsimp [z]; omega
  rw [hform] at hzp
  simp only [List.mem_append, List.mem_cons, hzna, hznb, false_or] at hzp
  rcases hzp with hz | hz
  · apply h231
    apply layered_occurs_of_sublist [2, 3, 1] p (by decide) b z a (by dsimp [z]; omega) (by dsimp [z]; omega)
    change [z, a, b].Sublist p
    rw [hform]
    exact (List.singleton_sublist.mpr hz).append (List.sublist_append_left [a, b] post)
  · apply h312
    apply layered_occurs_of_sublist [3, 1, 2] p (by decide) b z a (by dsimp [z]; omega) (by dsimp [z]; omega)
    change [a, b, z].Sublist p
    rw [hform]
    exact List.sublist_append_of_sublist_right ((List.singleton_sublist.mpr hz).cons_cons b |>.cons_cons a)

/-- Every positive big-descent fibre of Case L is empty. -/
private theorem layered_positive_fibre_ncard (n k : ℕ) (patterns : List (List ℕ))
    (h231 : [2, 3, 1] ∈ patterns) (h312 : [3, 1, 2] ∈ patterns) (hk : 0 < k) :
    ({p : List ℕ | p.Perm (List.range' 1 n) ∧
      (∀ r ∈ patterns, ¬ Occurs r p) ∧
      p.consecutivePairs.countP (fun q => decide (q.2 + 1 < q.1)) = k} :
      Set (List ℕ)).ncard = 0 := by
  have heq : ({p : List ℕ | p.Perm (List.range' 1 n) ∧
      (∀ r ∈ patterns, ¬ Occurs r p) ∧
      p.consecutivePairs.countP (fun q => decide (q.2 + 1 < q.1)) = k} :
      Set (List ℕ)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hperm, havoid, hstat⟩ := hp
    have hz := layered_count_big_descents_zero n p hperm
      (havoid _ h231) (havoid _ h312)
    omega
  rw [heq, Set.ncard_empty]

/-- The zero-statistic fibre of Case L consists of all avoiders. -/
private theorem layered_zero_fibre (n : ℕ) (patterns : List (List ℕ))
    (h231 : [2, 3, 1] ∈ patterns) (h312 : [3, 1, 2] ∈ patterns) :
    {p : List ℕ | p.Perm (List.range' 1 n) ∧
      (∀ r ∈ patterns, ¬ Occurs r p) ∧
      p.consecutivePairs.countP (fun q => decide (q.2 + 1 < q.1)) = 0} =
    {p : List ℕ | p.Perm (List.range' 1 n) ∧ ∀ r ∈ patterns, ¬ Occurs r p} := by
  ext p
  constructor
  · rintro ⟨hperm, havoid, _⟩
    exact ⟨hperm, havoid⟩
  · rintro ⟨hperm, havoid⟩
    exact ⟨hperm, havoid, layered_count_big_descents_zero n p hperm
      (havoid _ h231) (havoid _ h312)⟩

private theorem layered_classical_pattern_perm (r : List ℕ)
    (hr : r ∈ [[1, 3, 2], [2, 1, 3], [3, 2, 1], [1, 2, 3], [3, 1, 2], [2, 3, 1]]) :
    r.Perm [1, 2, 3] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Complemented Case C coefficients are summed over all possible skew scores.
All these permutations contribute to the zero big-descent fibre of Case L. -/
def caseLCoefficient (patterns : List (List ℕ)) (n k : ℕ) : ℕ :=
  if k = 0 then
    let cp := patterns.map (layeredComplement 3)
    ∑ j ∈ Finset.range (n + 1),
      caseCCoefficient (cp.contains [3, 2, 1]) (cp.contains [1, 2, 3])
        (cp.contains [3, 1, 2]) (cp.contains [2, 3, 1]) n j
  else 0

/-- Exact Case L frequencies for every classical forbidden list containing 231 and 312. -/
theorem caseL_frequency_eq_coefficient (n k : ℕ) (patterns : List (List ℕ))
    (hpatterns : ∀ p ∈ patterns,
      p ∈ [[1, 3, 2], [2, 1, 3], [3, 2, 1], [1, 2, 3], [3, 1, 2], [2, 3, 1]])
    (h231 : [2, 3, 1] ∈ patterns) (h312 : [3, 1, 2] ∈ patterns) :
    {p : List ℕ | p.Perm (List.range' 1 n) ∧
      (∀ r ∈ patterns, ¬ Occurs r p) ∧
      p.consecutivePairs.countP (fun q => decide (q.2 + 1 < q.1)) = k}.ncard =
      caseLCoefficient patterns n k := by
  classical
  by_cases hk : k = 0
  · subst k
    rw [layered_zero_fibre n patterns h231 h312]
    simp only [caseLCoefficient]
    let cp := patterns.map (layeredComplement 3)
    have hcp : ∀ r ∈ cp,
        r ∈ [[1, 3, 2], [2, 1, 3], [3, 2, 1], [1, 2, 3], [3, 1, 2], [2, 3, 1]] := by
      intro r hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have hc := hpatterns v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hc132 : [1, 3, 2] ∈ cp :=
      List.mem_map.mpr ⟨[3, 1, 2], h312, rfl⟩
    have hc213 : [2, 1, 3] ∈ cp :=
      List.mem_map.mpr ⟨[2, 3, 1], h231, rfl⟩
    have hmaps (p : List ℕ) (hp : p.Perm (List.range' 1 n)) :
        (∀ r ∈ patterns, ¬ Occurs r p) ↔
        (∀ r ∈ cp, ¬ Occurs r (layeredComplement n p)) := by
      constructor
      · intro hav r hr hocc
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        exact hav v hv ((layeredComplement_occurs_iff n v p
          (layered_classical_pattern_perm v (hpatterns v hv)) hp).mp hocc)
      · intro hav r hr hocc
        exact hav _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
          (layeredComplement_occurs n r p
            (layered_classical_pattern_perm r (hpatterns r hr)) hp hocc)
    have hcard : {p : List ℕ | p.Perm (List.range' 1 n) ∧
          ∀ r ∈ patterns, ¬ Occurs r p}.ncard =
        {p : List ℕ | p.Perm (List.range' 1 n) ∧ ∀ r ∈ cp, ¬ Occurs r p}.ncard := by
      refine Set.ncard_congr (fun p _ => layeredComplement n p) ?_ ?_ ?_
      · intro p hp
        exact ⟨layeredComplement_perm n p hp.1, (hmaps p hp.1).mp hp.2⟩
      · intro p q hp hq heq
        have heq' := congrArg (layeredComplement n) heq
        rw [layeredComplement_twice n p hp.1, layeredComplement_twice n q hq.1] at heq'
        exact heq'
      · intro q hq
        have hp := layeredComplement_perm n q hq.1
        have hr := layeredComplement_twice n q hq.1
        have hav := (hmaps (layeredComplement n q) hp).mpr (by simpa only [hr] using hq.2)
        exact ⟨layeredComplement n q, ⟨hp, hav⟩, hr⟩
    rw [hcard]
    let all := (List.range' 1 n).permutations.toFinset.filter
      (fun p => ∀ r ∈ cp, ¬ Occurs r p)
    have hall : (↑all : Set (List ℕ)) =
        {p : List ℕ | p.Perm (List.range' 1 n) ∧ ∀ r ∈ cp, ¬ Occurs r p} := by
      ext p
      simp [all, List.mem_permutations]
    rw [← hall, Set.ncard_coe_finset]
    have hbound : (↑all : Set (List ℕ)).MapsTo bigDescents (↑(Finset.range (n + 1)) : Set ℕ) := by
      intro p hp
      have hperm : p.Perm (List.range' 1 n) := by
        rw [hall] at hp
        exact hp.1
      have hlen : p.length = n := by simpa using hperm.length_eq
      have hs := List.countP_le_length (p := fun q : ℕ × ℕ => decide (q.2 + 1 < q.1))
        (l := p.consecutivePairs)
      have hl : p.consecutivePairs.length ≤ p.length := by simp [List.consecutivePairs]
      change bigDescents p ∈ Finset.range (n + 1)
      rw [Finset.mem_range]
      dsimp [bigDescents]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hbound]
    apply Finset.sum_congr rfl
    intro j _
    have hfilter : (↑(all.filter (fun p => bigDescents p = j)) : Set (List ℕ)) =
        {p : List ℕ | p.Perm (List.range' 1 n) ∧
          (∀ r ∈ cp, ¬ Occurs r p) ∧ bigDescents p = j} := by
      ext p
      change p ∈ all.filter _ ↔ _
      constructor
      · intro hp
        obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hp
        have ha' : p ∈ (↑all : Set (List ℕ)) := ha
        rw [hall] at ha'
        exact ⟨ha'.1, ha'.2, hs⟩
      · rintro ⟨hperm, hav, hs⟩
        have ha : p ∈ (↑all : Set (List ℕ)) := by
          rw [hall]
          exact ⟨hperm, hav⟩
        exact Finset.mem_filter.mpr ⟨ha, hs⟩
    rw [← Set.ncard_coe_finset, hfilter]
    exact caseC_frequency_eq_coefficient n j cp hcp hc132 hc213
  · rw [caseLCoefficient, ite_eq_right hk]
    exact layered_positive_fibre_ncard n k patterns h231 h312 (by omega)

end D5.S3.Combinatorics.BigDescents
