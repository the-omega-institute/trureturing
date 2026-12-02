/- GID: D5/S3/Combinatorics/BigDescents/WeightedCompositions
   generality: G
   mirror-B: none(waiver:covered-by-big-descent-distribution-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A coefficient recurrence with bounds on parts and adjacent-part weights. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

/-- A first part has no incoming edge. Subsequent parts have weight one
precisely when the adjacent sizes sum to at least three. -/
private def compositionEdge (prev : Option ℕ) (j : ℕ) : ℕ :=
  match prev with
  | none => 0
  | some i => if 3 ≤ i + j then 1 else 0

/-- Score of a suffix, including the edge from an optional previous part. -/
private def compositionScore (prev : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js => compositionEdge prev j + compositionScore (some j) js

private theorem compositionScore_pairs (prev : Option ℕ) (js : List ℕ) :
    compositionScore prev js =
      (match prev with | none => js | some i => i :: js).consecutivePairs.countP
        (fun (p : ℕ × ℕ) => decide (3 ≤ p.1 + p.2)) := by
  induction js generalizing prev with
  | nil => cases prev <;> simp [compositionScore, List.consecutivePairs]
  | cons j js ih =>
    cases prev with
    | none => simpa [compositionScore, compositionEdge] using ih (some j)
    | some i =>
      rw [compositionScore, ih]
      simp only [compositionEdge, List.consecutivePairs, List.tail_cons,
        List.zip_cons_cons, List.countP_cons, decide_eq_true_eq]
      omega

/-- Allowed next parts, given the remaining total, bound and score. -/
private def weightedChoices (bound n k : ℕ) (prev : Option ℕ) : Finset ℕ :=
  (Finset.Icc 1 (min bound n)).filter (fun j => compositionEdge prev j ≤ k)

/-- Exact coefficient recurrence, one bound per position. An unrestricted
position may use the original total as its bound. -/
private def weightedCoefficient : List ℕ → ℕ → ℕ → Option ℕ → ℕ
  | [], n, k, _ => if n = 0 ∧ k = 0 then 1 else 0
  | bound :: bounds, n, k, prev =>
      ∑ j ∈ weightedChoices bound n k prev,
        weightedCoefficient bounds (n - j) (k - compositionEdge prev j) (some j)

/-- Finite witness set, partitioned by the first part at each step. -/
private def weightedCompositions : List ℕ → ℕ → ℕ → Option ℕ → Finset (List ℕ)
  | [], n, k, _ => if n = 0 ∧ k = 0 then {[]} else ∅
  | bound :: bounds, n, k, prev =>
      (weightedChoices bound n k prev).biUnion (fun j =>
        (weightedCompositions bounds (n - j) (k - compositionEdge prev j) (some j)).image
          (List.cons j))

private theorem mem_weightedCompositions (bounds : List ℕ) (n k : ℕ)
    (prev : Option ℕ) (js : List ℕ) :
    js ∈ weightedCompositions bounds n k prev ↔
      List.Forall₂ (fun j bound => 0 < j ∧ j ≤ bound) js bounds ∧
      js.sum = n ∧ compositionScore prev js = k := by
  induction bounds generalizing n k prev js with
  | nil =>
    cases js <;> by_cases h : n = 0 ∧ k = 0 <;>
      simp [weightedCompositions, compositionScore, h]
    all_goals omega
  | cons bound bounds ih =>
    cases js with
    | nil => simp [weightedCompositions]
    | cons j js =>
      simp only [weightedCompositions, Finset.mem_biUnion, Finset.mem_image,
        List.cons.injEq, exists_eq_right_right, weightedChoices, Finset.mem_filter,
        Finset.mem_Icc, le_min_iff, List.forall₂_cons, List.sum_cons, compositionScore]
      constructor
      · rintro ⟨⟨⟨hx, hb, hn⟩, hk⟩, hy⟩
        obtain ⟨hbounds, hsum, hscore⟩ := (ih _ _ _ _).mp hy
        exact ⟨⟨⟨by omega, hb⟩, hbounds⟩, by omega, by omega⟩
      · rintro ⟨⟨⟨hj, hb⟩, hbounds⟩, hsum, hscore⟩
        refine ⟨⟨⟨by omega, hb, by omega⟩, by omega⟩, ?_⟩
        exact (ih _ _ _ _).mpr ⟨hbounds, by omega, by omega⟩

private theorem weightedCoefficient_eq_card (bounds : List ℕ) (n k : ℕ)
    (prev : Option ℕ) :
    weightedCoefficient bounds n k prev = (weightedCompositions bounds n k prev).card := by
  induction bounds generalizing n k prev with
  | nil => by_cases h : n = 0 ∧ k = 0 <;> simp [weightedCoefficient, weightedCompositions, h]
  | cons bound bounds ih =>
    rw [weightedCoefficient, weightedCompositions, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_image_of_injective _ List.cons_injective]
      exact ih _ _ _
    · intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro xs hi hj
      obtain ⟨ys, _, hys⟩ := Finset.mem_image.mp hi
      obtain ⟨zs, _, hzs⟩ := Finset.mem_image.mp hj
      exact hij (List.cons.inj (hys.trans hzs.symm)).1

/-- The optional bounds in case C. The index is zero-based. -/
private def caseCPartBound (n m : ℕ) (forbid123 forbid312 forbid231 : Bool) (i : ℕ) : ℕ :=
  if (forbid312 = true ∧ 0 < i) ∨ (forbid231 = true ∧ i + 1 < m) then 1
  else if forbid123 then 2 else n

private def caseCBounds (n m : ℕ) (forbid123 forbid312 forbid231 : Bool) : List ℕ :=
  List.ofFn (fun i : Fin m => caseCPartBound n m forbid123 forbid312 forbid231 i)

/-- The range of possible part counts, including zero for the empty composition. -/
private def caseCLengths (n : ℕ) (forbid321 : Bool) : Finset ℕ :=
  Finset.range ((if forbid321 then min n 2 else n) + 1)

/-- The full coefficient formula for case C, summing the fixed-length
recurrence over the permitted numbers of parts. -/
def caseCCoefficient (forbid321 forbid123 forbid312 forbid231 : Bool) (n k : ℕ) : ℕ :=
  ∑ m ∈ caseCLengths n forbid321,
    weightedCoefficient (caseCBounds n m forbid123 forbid312 forbid231) n k none

/-- The independently specified composition conditions for case C. -/
def caseCValid (forbid321 forbid123 forbid312 forbid231 : Bool) (n k : ℕ)
    (js : List ℕ) : Prop :=
  (∀ j ∈ js, 0 < j) ∧ js.sum = n ∧
  (forbid321 = true → js.length ≤ 2) ∧
  (forbid123 = true → ∀ j ∈ js, j ≤ 2) ∧
  (∀ i (hi : i < js.length), forbid312 = true → 0 < i → js[i] = 1) ∧
  (∀ i (hi : i < js.length), forbid231 = true → i + 1 < js.length → js[i] = 1) ∧
  js.consecutivePairs.countP (fun p => decide (3 ≤ p.1 + p.2)) = k

private theorem comp_length_le_sum (js : List ℕ) (h : ∀ j ∈ js, 0 < j) :
    js.length ≤ js.sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have hj := h j (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem comp_mem_le_sum (js : List ℕ) (j : ℕ) (h : j ∈ js) :
    j ≤ js.sum := by
  induction js with
  | nil => simp at h
  | cons a js ih =>
    simp only [List.mem_cons, List.sum_cons] at *
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

private theorem caseC_mem_lengths (n m : ℕ) (forbid321 : Bool) :
    m ∈ caseCLengths n forbid321 ↔ m ≤ n ∧ (forbid321 = true → m ≤ 2) := by
  cases forbid321 <;> simp [caseCLengths]

private theorem caseC_forall₂_iff (n m : ℕ) (forbid123 forbid312 forbid231 : Bool)
    (js : List ℕ) (hsum : js.sum = n) :
    List.Forall₂ (fun j bound => 0 < j ∧ j ≤ bound) js
      (caseCBounds n m forbid123 forbid312 forbid231) ↔
    js.length = m ∧ (∀ j ∈ js, 0 < j) ∧
    (forbid123 = true → ∀ j ∈ js, j ≤ 2) ∧
    (∀ i (hi : i < js.length), forbid312 = true → 0 < i → js[i] = 1) ∧
    (∀ i (hi : i < js.length), forbid231 = true → i + 1 < js.length → js[i] = 1) := by
  rw [List.forall₂_iff_get]
  simp only [caseCBounds, List.length_ofFn, List.get_ofFn]
  constructor
  · rintro ⟨hlen, h⟩
    subst m
    have hh (i : ℕ) (hi : i < js.length) :
        0 < js[i] ∧ js[i] ≤ caseCPartBound n js.length forbid123 forbid312 forbid231 i :=
      h i hi hi
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
      exact (hh i hi).1
    · intro h123 j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
      have hh' := (hh i hi).2
      unfold caseCPartBound at hh'
      split at hh'
      · omega
      · simpa [h123] using hh'
    · intro i hi h312 hnonfirst
      have hh' := hh i hi
      have hcond : (forbid312 = true ∧ 0 < i) ∨
          (forbid231 = true ∧ i + 1 < js.length) := Or.inl ⟨h312, hnonfirst⟩
      simp [caseCPartBound, hcond] at hh'
      omega
    · intro i hi h231 hnonlast
      have hh' := hh i hi
      have hcond : (forbid312 = true ∧ 0 < i) ∨
          (forbid231 = true ∧ i + 1 < js.length) := Or.inr ⟨h231, hnonlast⟩
      simp [caseCPartBound, hcond] at hh'
      omega
  · rintro ⟨hlen, hpos, h123, h312, h231⟩
    subst m
    refine ⟨rfl, ?_⟩
    intro i hi _
    have hm : js[i] ∈ js := List.getElem_mem hi
    refine ⟨hpos _ hm, ?_⟩
    change js[i] ≤ caseCPartBound n js.length forbid123 forbid312 forbid231 i
    unfold caseCPartBound
    split
    · rename_i h
      rcases h with ⟨hc, hi'⟩ | ⟨hd, hi'⟩
      · rw [h312 i hi hc hi']
      · rw [h231 i hi hd hi']
    · split
      · rename_i hc
        exact h123 hc _ hm
      · rw [← hsum]
        exact comp_mem_le_sum js _ hm

theorem caseCCoefficient_eq_ncard (forbid321 forbid123 forbid312 forbid231 : Bool)
    (n k : ℕ) :
    caseCCoefficient forbid321 forbid123 forbid312 forbid231 n k =
      {js : List ℕ | caseCValid forbid321 forbid123 forbid312 forbid231 n k js}.ncard := by
  let pieces (m : ℕ) :=
    weightedCompositions (caseCBounds n m forbid123 forbid312 forbid231) n k none
  let all := (caseCLengths n forbid321).biUnion pieces
  have hlen (m : ℕ) (js : List ℕ) (h : js ∈ pieces m) : js.length = m := by
    have h' := (mem_weightedCompositions _ _ _ _ _).mp h
    simpa [caseCBounds] using h'.1.length_eq
  have hd : (↑(caseCLengths n forbid321) : Set ℕ).PairwiseDisjoint pieces := by
    intro l _ m _ hne
    apply Finset.disjoint_left.mpr
    intro js hl hm
    exact hne ((hlen l js hl).symm.trans (hlen m js hm))
  have hcard : all.card = caseCCoefficient forbid321 forbid123 forbid312 forbid231 n k := by
    rw [Finset.card_biUnion hd, caseCCoefficient]
    apply Finset.sum_congr rfl
    intro m _
    exact (weightedCoefficient_eq_card _ _ _ _).symm
  have hset : (↑all : Set (List ℕ)) =
      {js : List ℕ | caseCValid forbid321 forbid123 forbid312 forbid231 n k js} := by
    ext js
    change js ∈ all ↔ _
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨m, hm, hj⟩
      obtain ⟨hb, hs, hw⟩ := (mem_weightedCompositions _ _ _ _ _).mp hj
      obtain ⟨hl, hp, h123, h312, h231⟩ :=
        (caseC_forall₂_iff n m forbid123 forbid312 forbid231 js hs).mp hb
      refine ⟨hp, hs, ?_, h123, h312, h231, ?_⟩
      · rw [hl]
        exact ((caseC_mem_lengths n m forbid321).mp hm).2
      · simpa [compositionScore_pairs] using hw
    · rintro ⟨hp, hs, h321, h123, h312, h231, hw⟩
      refine ⟨js.length, (caseC_mem_lengths _ _ _).mpr ⟨?_, h321⟩, ?_⟩
      · rw [← hs]
        exact comp_length_le_sum js hp
      · apply (mem_weightedCompositions _ _ _ _ _).mpr
        exact ⟨(caseC_forall₂_iff _ _ _ _ _ _ hs).mpr ⟨rfl, hp, h123, h312, h231⟩,
          hs, by simpa [compositionScore_pairs] using hw⟩
  rw [← hset, Set.ncard_coe_finset, hcard]

-- Boundary and unrestricted-size checks of the executable recurrence.

end D5.S3.Combinatorics.BigDescents
