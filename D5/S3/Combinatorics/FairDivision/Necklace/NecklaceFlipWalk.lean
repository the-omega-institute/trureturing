/- GID: D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A fair bisection of an even-colour necklace reaches its complement within the colour count plus one cut. -/

import D5.S3.Combinatorics.FairDivision.Necklace.FairCompletions
import D5.S3.Combinatorics.FairDivision.Necklace.OctahedralTucker
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Tauto

/-! Finite octahedral Tucker reduction of Conjecture 4.13 in
    Alon–Grabarz–Grytczuk–Więcławska, arXiv:2612.09956v1. -/

namespace D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk

open FairCompletions
open OctahedralTucker

noncomputable section

open scoped Classical

variable {n k : ℕ}

/-- A cut occurs at a change of sign between consecutive bead positions. -/
def cuts (A : Assignment n) : ℕ :=
  CutCompletion.cutCount (List.ofFn (sign A))

/-- Vertices of the paper's graph, with the two halves distinguished by their signs. -/
abbrev Bisection (colour : Fin n → Fin k) (r : ℕ) :=
  {A : Assignment n // Fair colour A ∧ cuts A ≤ r}

private def emptyPartial (n : ℕ) : Partial n := fun _ => none

private theorem extends_empty (A : Assignment n) : Extends (emptyPartial n) A := by
  intro i
  simp [emptyPartial]

/-- The actual flip graph: exchange a plus bead and a minus bead of the same colour. -/
def flipGraph (colour : Fin n → Fin k) (r : ℕ) : SimpleGraph (Bisection colour r) :=
  (FairCompletions.graph colour (emptyPartial n)).comap
    (fun A => ⟨A.val, A.property.1, extends_empty A.val⟩)

theorem flip_graph_adj_iff {colour : Fin n → Fin k} {r : ℕ}
    (A B : Bisection colour r) :
    (flipGraph colour r).Adj A B ↔
      ∃ i j, colour i = colour j ∧ i ∈ A.val ∧ j ∉ A.val ∧
        B.val = insert j (A.val.erase i) := by
  change Exchange colour (emptyPartial n) A.val B.val ↔ _
  simp [Exchange, emptyPartial]

private theorem run_count_neg (w : List Bool) :
    CutCompletion.runCount (w.map (! ·)) = CutCompletion.runCount w := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => cases a <;> rfl
    | cons b ys =>
      cases a <;> cases b <;>
        first
        | exact congrArg (fun t : ℕ => t + 0) ih
        | exact congrArg (fun t : ℕ => t + 1) ih

private theorem cut_count_neg (w : List Bool) :
    CutCompletion.cutCount (w.map (! ·)) = CutCompletion.cutCount w := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => cases a <;> rfl
    | cons b ys =>
      cases a <;> cases b <;>
        first
        | exact congrArg (fun t : ℕ => t + 0) ih
        | exact congrArg (fun t : ℕ => t + 1) ih

private theorem sign_compl (A : Assignment n) (i : Fin n) :
    sign Aᶜ i = !(sign A i) := by
  by_cases hi : i ∈ A <;> simp [sign, Finset.mem_compl, hi]

theorem cuts_compl (A : Assignment n) : cuts Aᶜ = cuts A := by
  unfold cuts
  have heq : List.ofFn (sign Aᶜ) = (List.ofFn (sign A)).map (! ·) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (sign_compl A))
  rw [heq, cut_count_neg]

theorem fair_compl {colour : Fin n → Fin k} {A : Assignment n}
    (h : Fair colour A) : Fair colour Aᶜ := by
  intro c
  have hp : plusIn colour c Aᶜ = fibre colour c \ plusIn colour c A := by
    ext i
    simp only [plusIn, Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, mem_fibre]
    tauto
  have hm : fibre colour c \ plusIn colour c Aᶜ = plusIn colour c A := by
    ext i
    simp only [plusIn, Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, mem_fibre]
    tauto
  rw [hm, hp]
  exact (h c).symm

/-- The bisection obtained by exchanging the two halves. -/
def complement {colour : Fin n → Fin k} {r : ℕ} (A : Bisection colour r) :
    Bisection colour r :=
  ⟨A.valᶜ, fair_compl A.property.1, (cuts_compl A.val).symm ▸ A.property.2⟩

@[simp] theorem complement_complement {colour : Fin n → Fin k} {r : ℕ}
    (A : Bisection colour r) : complement (complement A) = A :=
  Subtype.ext (compl_compl A.val)

private theorem flip_compl_adj {colour : Fin n → Fin k} {r : ℕ}
    {A B : Bisection colour r} (h : (flipGraph colour r).Adj A B) :
    (flipGraph colour r).Adj (complement A) (complement B) := by
  obtain ⟨i, j, hc, hi, hj, hB⟩ := (flip_graph_adj_iff A B).mp h
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  refine (flip_graph_adj_iff (complement A) (complement B)).mpr
    ⟨j, i, hc.symm, Finset.mem_compl.mpr hj, Finset.notMem_compl.mpr hi, ?_⟩
  change B.valᶜ = insert i (A.valᶜ.erase j)
  rw [hB]
  ext t
  by_cases hti : t = i
  · subst t
    simp [Finset.mem_compl, hij]
  · by_cases htj : t = j
    · subst t
      simp [Finset.mem_compl, Ne.symm hij]
    · simp [Finset.mem_compl, hti, htj]

def complementIso (colour : Fin n → Fin k) (r : ℕ) :
    flipGraph colour r ≃g flipGraph colour r where
  toEquiv :=
    { toFun := complement
      invFun := complement
      left_inv := complement_complement
      right_inv := complement_complement }
  map_rel_iff' := by
    intro A B
    change (flipGraph colour r).Adj (complement A) (complement B) ↔ _
    exact ⟨fun h => by simpa only [complement_complement] using flip_compl_adj h,
      flip_compl_adj⟩

private abbrev Component (colour : Fin n → Fin k) :=
  (flipGraph colour (k + 1)).ConnectedComponent

private def componentOf {colour : Fin n → Fin k} (A : Bisection colour (k + 1)) :
    Component colour := (flipGraph colour (k + 1)).connectedComponentMk A

private def componentComplement (colour : Fin n → Fin k) :
    Component colour ≃ Component colour :=
  (complementIso colour (k + 1)).connectedComponentEquiv

private theorem component_complement_mk {colour : Fin n → Fin k}
    (A : Bisection colour (k + 1)) :
    componentComplement colour (componentOf A) = componentOf (complement A) := rfl

private theorem component_complement_involutive (colour : Fin n → Fin k) :
    Function.Involutive (componentComplement colour) := by
  intro C
  refine SimpleGraph.ConnectedComponent.ind (fun A => ?_) C
  change componentComplement colour (componentComplement colour (componentOf A)) = componentOf A
  rw [component_complement_mk, component_complement_mk, complement_complement]

/-- Choose a sign on every finite pair of distinct complementary components by
    ordering the components through any enumeration of their finite type. -/
private theorem exists_component_sign (colour : Fin n → Fin k)
    (h : ¬ ∃ A : Bisection colour (k + 1),
      (flipGraph colour (k + 1)).Reachable A (complement A)) :
    ∃ e : Component colour → Bool,
      ∀ C, e (componentComplement colour C) = !(e C) := by
  let : Fintype (Component colour) := Fintype.ofFinite _
  let idx := Fintype.equivFin (Component colour)
  have hne (C : Component colour) : C ≠ componentComplement colour C := by
    refine SimpleGraph.ConnectedComponent.ind (fun A => ?_) C
    change componentOf A ≠ componentComplement colour (componentOf A)
    rw [component_complement_mk]
    intro heq
    exact h ⟨A, SimpleGraph.ConnectedComponent.eq.mp heq⟩
  refine ⟨fun C => decide (idx C < idx (componentComplement colour C)), ?_⟩
  intro C
  change decide (idx (componentComplement colour C) <
      idx (componentComplement colour (componentComplement colour C))) =
    !decide (idx C < idx (componentComplement colour C))
  rw [component_complement_involutive colour C]
  have hidx : idx C ≠ idx (componentComplement colour C) :=
    fun heq => hne C (idx.injective heq)
  rcases lt_or_gt_of_ne hidx with hlt | hgt
  · simp [hlt, not_lt_of_ge hlt.le]
  · simp [hgt, not_lt_of_ge hgt.le]

/-- Every fair completion embeds in the bounded flip graph when all completions
    are within the cut budget. -/
private def boundedCompletion {colour : Fin n → Fin k} {p : Partial n}
    (bound : ∀ A : Assignment n, Extends p A → cuts A ≤ k + 1)
    (A : Completion colour p) : Bisection colour (k + 1) :=
  ⟨A.val, A.property.1, bound A.val A.property.2⟩

private def completionHom {colour : Fin n → Fin k} {p : Partial n}
    (bound : ∀ A : Assignment n, Extends p A → cuts A ≤ k + 1) :
    FairCompletions.graph colour p →g flipGraph colour (k + 1) where
  toFun := boundedCompletion bound
  map_rel' := by
    intro A B hab
    obtain ⟨i, j, _, _, hc, hi, hj, heq⟩ :=
      (show Exchange colour p A.val B.val from hab)
    exact (flip_graph_adj_iff (boundedCompletion bound A) (boundedCompletion bound B)).mpr
      ⟨i, j, hc, hi, hj, heq⟩

private theorem bounded_reachable {colour : Fin n → Fin k} {p : Partial n}
    (bound : ∀ A : Assignment n, Extends p A → cuts A ≤ k + 1)
    (A B : Completion colour p) :
    (flipGraph colour (k + 1)).Reachable
      (boundedCompletion bound A) (boundedCompletion bound B) :=
  (FairCompletions.reachable A B).map (completionHom bound)

private theorem cuts_le_pred (A : Assignment n) : cuts A ≤ n - 1 := by
  have h := CutCompletion.cut_count_le_maximum
    ((completes_iff_extends (emptyPartial n) A).mpr (extends_empty A))
  simp only [List.length_ofFn] at h
  have hmax : 1 ≤ max 1 (CutCompletion.transformedRuns (List.ofFn (emptyPartial n))) :=
    le_max_left _ _
  unfold cuts
  omega

/-- For short necklaces the cut bound is automatic, including the empty necklace. -/
theorem small_necklace {colour : Fin n → Fin k}
    (evenFibre : ∀ c, Even (fibre colour c).card) (hn : n ≤ k + 2) :
    ∃ A : Bisection colour (k + 1),
      (flipGraph colour (k + 1)).Reachable A (complement A) := by
  have hno : NoOverfill colour (emptyPartial n) := by
    intro c s
    simp [fixed, emptyPartial]
  obtain ⟨A⟩ := (nonempty_completion_iff evenFibre).mpr hno
  let B : Completion colour (emptyPartial n) :=
    ⟨A.valᶜ, fair_compl A.property.1, extends_empty _⟩
  have bound (A : Assignment n) (_ : Extends (emptyPartial n) A) : cuts A ≤ k + 1 := by
    have h := cuts_le_pred A
    omega
  refine ⟨boundedCompletion bound A, ?_⟩
  have heq : boundedCompletion bound B = complement (boundedCompletion bound A) :=
    Subtype.ext rfl
  rw [← heq]
  exact bounded_reachable bound A B

/-- Convert Tucker's finite consistent signed sets to positional partial assignments. -/
def positional (x : Vertex n) : Partial n := fun i =>
  if (i, true) ∈ x.val then some true
  else if (i, false) ∈ x.val then some false
  else none

theorem positional_eq_some (x : Vertex n) (i : Fin n) (s : Bool) :
    positional x i = some s ↔ (i, s) ∈ x.val := by
  have hdisj (ht : (i, true) ∈ x.val) (hf : (i, false) ∈ x.val) : False := by
    have heq : (i, true) = (i, false) := x.property.1 ht hf rfl
    have hsign : true = false := congrArg Prod.snd heq
    cases hsign
  cases s
  · by_cases ht : (i, true) ∈ x.val
    · have hf : (i, false) ∉ x.val := fun hf => hdisj ht hf
      simp [positional, ht, hf]
    · by_cases hf : (i, false) ∈ x.val <;> simp [positional, ht, hf]
  · by_cases ht : (i, true) ∈ x.val
    · simp [positional, ht]
    · by_cases hf : (i, false) ∈ x.val <;> simp [positional, ht, hf]

def positionalWord (x : Vertex n) : CutCompletion.PartialWord :=
  List.ofFn (positional x)

private theorem positional_antipode (x : Vertex n) (i : Fin n) :
    positional (antipode x) i = (positional x i).map (! ·) := by
  have h (s : Bool) :
      positional (antipode x) i = some s ↔ positional x i = some (!s) := by
    rw [positional_eq_some, positional_eq_some]
    exact mem_flip_word
  have hmap (a b : Option Bool) (hs : ∀ s : Bool, a = some s ↔ b = some (!s)) :
      a = b.map (! ·) := by
    cases b with
    | none =>
      cases a with
      | none => rfl
      | some s =>
        have heq := (hs s).mp rfl
        cases heq
    | some s =>
      exact (hs (!s)).mpr (by simp)
  exact hmap _ _ h

private theorem positional_extends {x y : Vertex n} (hxy : x.val ⊆ y.val)
    (i : Fin n) (s : Bool) :
    positional x i = some s → positional y i = some s :=
  fun h => (positional_eq_some y i s).mpr (hxy ((positional_eq_some x i s).mp h))

private theorem word_extends {x y : Vertex n} (hxy : x.val ⊆ y.val) :
    CutCompletion.Extends (positionalWord x) (positionalWord y) := by
  apply (CutCompletion.extends_iff_length_and_lookup _ _).mpr
  refine ⟨by simp [positionalWord], ?_⟩
  intro i s hi
  by_cases hlt : i < n
  · have hx : positional x ⟨i, hlt⟩ = some s := by
      simpa [positionalWord, List.getElem?_ofFn, hlt] using hi
    simpa [positionalWord, List.getElem?_ofFn, hlt] using
      positional_extends hxy ⟨i, hlt⟩ s hx
  · simp [positionalWord, hlt] at hi

private theorem word_antipode (x : Vertex n) :
    positionalWord (antipode x) = (positionalWord x).map (Option.map (! ·)) := by
  unfold positionalWord
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (positional_antipode x))

private theorem parity_transform_neg (w : CutCompletion.PartialWord) :
    CutCompletion.parityTransform (w.map (Option.map (! ·))) =
      (CutCompletion.parityTransform w).map (Option.map (! ·)) := by
  apply List.ext_getElem?
  intro i
  simp only [CutCompletion.get_elem_opt_parity_transform, List.getElem?_map]
  cases h : w[i]? with
  | none => rfl
  | some e =>
    cases e with
    | none => rfl
    | some s =>
      cases hp : CutCompletion.positionParity false i <;> cases s <;> rfl

private theorem assigned_antipode (x : Vertex n) :
    CutCompletion.transformedAssigned (positionalWord (antipode x)) =
      (CutCompletion.transformedAssigned (positionalWord x)).map (! ·) := by
  unfold CutCompletion.transformedAssigned
  rw [word_antipode, parity_transform_neg]
  exact List.reduceOption_map

private theorem assigned_nonempty (x : Vertex n) :
    CutCompletion.transformedAssigned (positionalWord x) ≠ [] := by
  obtain ⟨⟨i, s⟩, hi⟩ := x.property.2
  have hmem : some s ∈ positionalWord x :=
    List.mem_ofFn.mpr ⟨i, (positional_eq_some x i s).mpr hi⟩
  have hs : s ∈ CutCompletion.assigned (positionalWord x) :=
    List.reduceOption_mem_iff.mpr hmem
  intro heq
  have hassigned : CutCompletion.assigned (positionalWord x) = [] :=
    (CutCompletion.transformed_assigned_eq_nil_iff (positionalWord x)).mp heq
  rw [hassigned] at hs
  exact List.not_mem_nil hs

private def runs (x : Vertex n) : ℕ :=
  CutCompletion.transformedRuns (positionalWord x)

private def firstSign (x : Vertex n) : Bool :=
  (CutCompletion.firstTransformedSign (positionalWord x)).getD false

private theorem runs_pos (x : Vertex n) : 0 < runs x := by
  obtain ⟨a, xs, h⟩ := List.exists_cons_of_ne_nil (assigned_nonempty x)
  have hsub : List.Sublist [a] (a :: xs) := List.singleton_sublist.mpr (by simp)
  have hr := CutCompletion.run_count_mono_sublist hsub
  change 1 ≤ CutCompletion.runCount (a :: xs) at hr
  have hr' : 0 < CutCompletion.runCount (a :: xs) := by omega
  simpa [runs, CutCompletion.transformedRuns, h] using hr'

private theorem runs_antipode (x : Vertex n) : runs (antipode x) = runs x := by
  unfold runs CutCompletion.transformedRuns
  rw [assigned_antipode, run_count_neg]

private theorem first_sign_antipode (x : Vertex n) : firstSign (antipode x) = !(firstSign x) := by
  unfold firstSign CutCompletion.firstTransformedSign
  rw [assigned_antipode]
  obtain ⟨a, xs, h⟩ := List.exists_cons_of_ne_nil (assigned_nonempty x)
  rw [h]
  rfl

private theorem first_sign_eq_of_runs_eq {x y : Vertex n} (hxy : x.val ⊆ y.val)
    (hr : runs x = runs y) : firstSign x = firstSign y :=
  congrArg (fun s : Option Bool => s.getD false)
    ((word_extends hxy).first_transformed_sign_eq_of_runs_eq hr)

/-- Some full extension exceeds the cut budget, irrespective of fairness. -/
private def OverBudget (k : ℕ) (x : Vertex n) : Prop :=
  ∃ A : Assignment n, Extends (positional x) A ∧ k + 1 < cuts A

private theorem over_budget_iff_runs_le (k : ℕ) (x : Vertex n) :
    OverBudget k x ↔ runs x ≤ n - k - 2 := by
  obtain ⟨upper, w, hw, hwmax⟩ :=
    CutCompletion.maximum_cut_nonempty_support (positionalWord x) (assigned_nonempty x)
  have hlen : (positionalWord x).length = n := by simp [positionalWord]
  have hpos := runs_pos x
  constructor
  · rintro ⟨A, hA, hcuts⟩
    have hb := upper _ ((completes_iff_extends (positional x) A).mpr hA)
    change cuts A ≤ (positionalWord x).length - runs x at hb
    rw [hlen] at hb
    omega
  · intro hr
    obtain ⟨A, hA, hword⟩ := (completes_iff_exists_assignment (positional x) w).mp hw
    refine ⟨A, hA, ?_⟩
    unfold cuts
    rw [hword, hwmax]
    change k + 1 < (positionalWord x).length - runs x
    rw [hlen]
    omega

private theorem bounded_of_runs_gt {x : Vertex n} (h : n - k - 2 < runs x)
    (A : Assignment n) (hA : Extends (positional x) A) : cuts A ≤ k + 1 := by
  apply Nat.le_of_not_gt
  intro hcuts
  exact (Nat.not_le_of_gt h) ((over_budget_iff_runs_le k x).mp ⟨A, hA, hcuts⟩)

private def overfull (colour : Fin n → Fin k) (x : Vertex n) (c : Fin k) (s : Bool) : Prop :=
  (fibre colour c).card / 2 < (fixed colour (positional x) c s).card

private theorem overfull_antipode (colour : Fin n → Fin k)
    (x : Vertex n) (c : Fin k) (s : Bool) :
    overfull colour (antipode x) c s ↔ overfull colour x c (!s) := by
  have hf : fixed colour (positional (antipode x)) c s =
      fixed colour (positional x) c (!s) := by
    ext i
    simp only [fixed, Finset.mem_filter, positional_eq_some]
    exact and_congr_right (fun _ => show (i, s) ∈ (antipode x).val ↔
      (i, !s) ∈ x.val from mem_flip_word)
  unfold overfull
  rw [hf]

private theorem overfull_mono {colour : Fin n → Fin k}
    {x y : Vertex n} (hxy : x.val ⊆ y.val) {c : Fin k} {s : Bool}
    (h : overfull colour x c s) : overfull colour y c s := by
  unfold overfull at h ⊢
  apply lt_of_lt_of_le h
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hc, positional_extends hxy i s hs⟩

private theorem not_overfull_opposite {colour : Fin n → Fin k}
    {x : Vertex n} {c : Fin k} {s : Bool}
    (h : overfull colour x c s) : ¬ overfull colour x c (!s) := by
  intro hneg
  have hd : Disjoint (fixed colour (positional x) c s)
      (fixed colour (positional x) c (!s)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have heq := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
    cases s <;> cases heq
  have hsub : fixed colour (positional x) c s ∪ fixed colour (positional x) c (!s) ⊆
      fibre colour c := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hcard
  unfold overfull at h hneg
  omega

private theorem overfull_sign_eq {colour : Fin n → Fin k}
    {x : Vertex n} {c : Fin k} {s t : Bool}
    (hs : overfull colour x c s) (ht : overfull colour x c t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact (not_overfull_opposite hs ht).elim
  · exact (not_overfull_opposite hs ht).elim
  · rfl

private def badColours (colour : Fin n → Fin k) (x : Vertex n) : Finset (Fin k) :=
  Finset.univ.filter fun c => ∃ s, overfull colour x c s

private theorem mem_bad_colours {colour : Fin n → Fin k} {x : Vertex n} {c : Fin k} :
    c ∈ badColours colour x ↔ ∃ s, overfull colour x c s := by
  simp [badColours]

private theorem bad_colours_antipode (colour : Fin n → Fin k) (x : Vertex n) :
    badColours colour (antipode x) = badColours colour x := by
  ext c
  rw [mem_bad_colours, mem_bad_colours]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨!s, (overfull_antipode colour x c s).mp hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨!s, (overfull_antipode colour x c (!s)).mpr (by simpa using hs)⟩

private theorem no_overfill_of_no_bad {colour : Fin n → Fin k} {x : Vertex n}
    (h : ¬ (badColours colour x).Nonempty) : NoOverfill colour (positional x) := by
  intro c s
  apply Nat.le_of_not_gt
  intro hs
  exact h ⟨c, mem_bad_colours.mpr ⟨s, hs⟩⟩

/-- The least overfilled colour, in the necklace's fixed colour order. -/
private def leastBad (colour : Fin n → Fin k) (x : Vertex n)
    (h : (badColours colour x).Nonempty) : Fin k :=
  (badColours colour x).min' h

private theorem least_bad_mem (colour : Fin n → Fin k) (x : Vertex n)
    (h : (badColours colour x).Nonempty) :
    leastBad colour x h ∈ badColours colour x :=
  Finset.min'_mem _ h

private theorem least_bad_antipode (colour : Fin n → Fin k) (x : Vertex n)
    (hx : (badColours colour x).Nonempty)
    (ha : (badColours colour (antipode x)).Nonempty) :
    leastBad colour (antipode x) ha = leastBad colour x hx := by
  have hmin {S T : Finset (Fin k)} (heq : S = T)
      (hs : S.Nonempty) (ht : T.Nonempty) : S.min' hs = T.min' ht := by
    subst T
    rfl
  exact hmin (bad_colours_antipode colour x) ha hx

private def overfillSign (colour : Fin n → Fin k) (x : Vertex n) (c : Fin k) : Bool :=
  decide (overfull colour x c true)

private theorem overfill_sign_overfull {colour : Fin n → Fin k}
    {x : Vertex n} {c : Fin k} (h : c ∈ badColours colour x) :
    overfull colour x c (overfillSign colour x c) := by
  by_cases ht : overfull colour x c true
  · simp [overfillSign, ht]
  · obtain ⟨s, hs⟩ := mem_bad_colours.mp h
    cases s with
    | false => simpa [overfillSign, ht] using hs
    | true => exact (ht hs).elim

private theorem overfill_sign_antipode {colour : Fin n → Fin k}
    {x : Vertex n} {c : Fin k} (h : c ∈ badColours colour x) :
    overfillSign colour (antipode x) c = !(overfillSign colour x c) := by
  have ha : c ∈ badColours colour (antipode x) := by
    rw [bad_colours_antipode]
    exact h
  have hs := overfill_sign_overfull h
  have ht := overfill_sign_overfull ha
  have ht' := (overfull_antipode colour x c _).mp ht
  have heq := overfull_sign_eq ht' hs
  simpa using congrArg Bool.not heq

private theorem overfill_sign_eq_of_comparable {colour : Fin n → Fin k}
    {x y : Vertex n} (hxy : x.val ⊆ y.val) {c : Fin k}
    (hx : c ∈ badColours colour x) (hy : c ∈ badColours colour y) :
    overfillSign colour x c = overfillSign colour y c :=
  overfull_sign_eq (overfull_mono hxy (overfill_sign_overfull hx)) (overfill_sign_overfull hy)

private theorem extends_positional_of_subset {x y : Vertex n} {A : Assignment n}
    (hxy : x.val ⊆ y.val) (hA : Extends (positional y) A) :
    Extends (positional x) A := by
  intro i
  exact ⟨fun hs => (hA i).1 (positional_extends hxy i true hs),
    fun hs => (hA i).2 (positional_extends hxy i false hs)⟩

private theorem extends_antipode {x : Vertex n} {A : Assignment n}
    (hA : Extends (positional x) A) : Extends (positional (antipode x)) Aᶜ := by
  intro i
  have hsign (s : Bool) (hs : positional (antipode x) i = some s) :
      positional x i = some (!s) := by
    apply (positional_eq_some x i (!s)).mpr
    exact (mem_flip_word (s := x.val) (a := (i, s))).mp
      ((positional_eq_some (antipode x) i s).mp hs)
  exact ⟨fun hs => Finset.mem_compl.mpr ((hA i).2 (hsign true hs)),
    fun hs => Finset.notMem_compl.mpr ((hA i).1 (hsign false hs))⟩

/-- A chosen fair completion for a word in the third label range. -/
private def chosenCompletion (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (x : Vertex n) (hbad : ¬ (badColours colour x).Nonempty) :
    Completion colour (positional x) :=
  Classical.choice ((nonempty_completion_iff evenFibre).mpr (no_overfill_of_no_bad hbad))

private def chosenVertex (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (x : Vertex n) (hr : n - k - 2 < runs x) (hbad : ¬ (badColours colour x).Nonempty) :
    Bisection colour (k + 1) :=
  boundedCompletion (bounded_of_runs_gt hr) (chosenCompletion colour evenFibre x hbad)

private theorem chosen_vertex_extends {colour : Fin n → Fin k}
    {evenFibre : ∀ c, Even (fibre colour c).card} {x : Vertex n}
    {hr : n - k - 2 < runs x} {hbad : ¬ (badColours colour x).Nonempty} :
    Extends (positional x) (chosenVertex colour evenFibre x hr hbad).val :=
  (chosenCompletion colour evenFibre x hbad).property.2

/-- Every fair bounded completion of the same word has the same component. -/
private theorem component_eq_of_extends {colour : Fin n → Fin k} {x : Vertex n}
    (hr : n - k - 2 < runs x)
    {A B : Bisection colour (k + 1)}
    (hA : Extends (positional x) A.val) (hB : Extends (positional x) B.val) :
    componentOf A = componentOf B := by
  let A' : Completion colour (positional x) := ⟨A.val, A.property.1, hA⟩
  let B' : Completion colour (positional x) := ⟨B.val, B.property.1, hB⟩
  have heqA : boundedCompletion (bounded_of_runs_gt hr) A' = A := Subtype.ext rfl
  have heqB : boundedCompletion (bounded_of_runs_gt hr) B' = B := Subtype.ext rfl
  have h := bounded_reachable (bounded_of_runs_gt hr) A' B'
  rw [heqA, heqB] at h
  exact SimpleGraph.ConnectedComponent.sound h

private theorem chosen_component_antipode (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (x : Vertex n)
    (hr : n - k - 2 < runs x) (hb : ¬ (badColours colour x).Nonempty)
    (hra : n - k - 2 < runs (antipode x)) (hba : ¬ (badColours colour (antipode x)).Nonempty) :
    componentOf (chosenVertex colour evenFibre (antipode x) hra hba) =
      componentComplement colour (componentOf (chosenVertex colour evenFibre x hr hb)) := by
  rw [component_complement_mk]
  exact component_eq_of_extends hra chosen_vertex_extends
    (extends_antipode chosen_vertex_extends)

private theorem chosen_component_eq_of_comparable (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    {x y : Vertex n} (hxy : x.val ⊆ y.val)
    (hrx : n - k - 2 < runs x) (hbx : ¬ (badColours colour x).Nonempty)
    (hry : n - k - 2 < runs y) (hby : ¬ (badColours colour y).Nonempty) :
    componentOf (chosenVertex colour evenFibre x hrx hbx) =
      componentOf (chosenVertex colour evenFibre y hry hby) :=
  component_eq_of_extends hrx chosen_vertex_extends
    (extends_positional_of_subset hxy chosen_vertex_extends)

/-- The raw zero-based label magnitude is one less than the signed integer
    magnitude in the reduction. The ranges are
    `0 … q-1`, `q … q+k-1`, and the singleton `q+k`. -/
private def rawLabel (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card) (e : Component colour → Bool)
    (x : Vertex n) : ℕ × Bool :=
  if hcut : OverBudget k x then
    (runs x - 1, firstSign x)
  else if hb : (badColours colour x).Nonempty then
    (n - k - 2 + (leastBad colour x hb).val, overfillSign colour x (leastBad colour x hb))
  else
    have hr : n - k - 2 < runs x :=
      lt_of_not_ge (fun h => hcut ((over_budget_iff_runs_le k x).mpr h))
    (n - k - 2 + k, e (componentOf (chosenVertex colour evenFibre x hr hb)))

private theorem raw_label_bound (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card) (e : Component colour → Bool)
    (hn : k + 2 < n) (x : Vertex n) : (rawLabel colour evenFibre e x).1 < n - 1 := by
  unfold rawLabel
  split
  · rename_i hr
    have hrle := (over_budget_iff_runs_le k x).mp hr
    have hp := runs_pos x
    omega
  · split
    · rename_i hb
      have hc := (leastBad colour x hb).isLt
      omega
    · change n - k - 2 + k < n - 1
      omega

private theorem raw_label_odd (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (e : Component colour → Bool) (he : ∀ C, e (componentComplement colour C) = !(e C))
    (x : Vertex n) :
    rawLabel colour evenFibre e (antipode x) =
      opposite (rawLabel colour evenFibre e x) := by
  have hr := runs_antipode x
  have hb := bad_colours_antipode colour x
  by_cases hrun : runs x ≤ n - k - 2
  · have hrun' : runs (antipode x) ≤ n - k - 2 := hr.symm ▸ hrun
    have hcut := (over_budget_iff_runs_le k x).mpr hrun
    have hcut' := (over_budget_iff_runs_le k (antipode x)).mpr hrun'
    simp only [rawLabel, dite_eq_left hcut, dite_eq_left hcut', opposite, hr,
      first_sign_antipode]
  · have hrun' : ¬ runs (antipode x) ≤ n - k - 2 := by simpa only [hr] using hrun
    have hcut : ¬ OverBudget k x := fun h => hrun ((over_budget_iff_runs_le k x).mp h)
    have hcut' : ¬ OverBudget k (antipode x) :=
      fun h => hrun' ((over_budget_iff_runs_le k (antipode x)).mp h)
    by_cases hbad : (badColours colour x).Nonempty
    · have hbad' : (badColours colour (antipode x)).Nonempty := by simpa only [hb] using hbad
      have hc := least_bad_antipode colour x hbad hbad'
      simp only [rawLabel, dite_eq_right hcut, dite_eq_right hcut', dite_eq_left hbad, dite_eq_left hbad',
        opposite, hc, overfill_sign_antipode (least_bad_mem colour x hbad)]
    · have hbad' : ¬ (badColours colour (antipode x)).Nonempty := by simpa only [hb] using hbad
      have hcomp := chosen_component_antipode colour evenFibre x
        (lt_of_not_ge hrun) hbad (lt_of_not_ge hrun') hbad'
      simp only [rawLabel, dite_eq_right hcut, dite_eq_right hcut', dite_eq_right hbad, dite_eq_right hbad',
        opposite, hcomp, he]

private theorem raw_label_no_complement (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (e : Component colour → Bool)
    {x y : Vertex n} (hxy : x.val ⊆ y.val) :
    rawLabel colour evenFibre e x ≠ opposite (rawLabel colour evenFibre e y) := by
  intro h
  have hm := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  have bool_ne_neg (b : Bool) : b ≠ !b := by cases b <;> decide
  change (rawLabel colour evenFibre e x).1 = (rawLabel colour evenFibre e y).1 at hm
  change (rawLabel colour evenFibre e x).2 = !(rawLabel colour evenFibre e y).2 at hs
  have hx := over_budget_iff_runs_le k x
  have hy := over_budget_iff_runs_le k y
  by_cases hrx : runs x ≤ n - k - 2
  · have hcutx := hx.mpr hrx
    by_cases hry : runs y ≤ n - k - 2
    · have hcuty := hy.mpr hry
      simp only [rawLabel, dite_eq_left hcutx, dite_eq_left hcuty] at hm hs
      have hpx := runs_pos x
      have hpy := runs_pos y
      have heq : runs x = runs y := by omega
      have hsign := first_sign_eq_of_runs_eq hxy heq
      rw [hsign] at hs
      exact bool_ne_neg _ hs
    · have hcuty : ¬ OverBudget k y := fun h => hry (hy.mp h)
      by_cases hby : (badColours colour y).Nonempty
      · simp only [rawLabel, dite_eq_left hcutx, dite_eq_right hcuty, dite_eq_left hby] at hm
        have hp := runs_pos x
        omega
      · simp only [rawLabel, dite_eq_left hcutx, dite_eq_right hcuty, dite_eq_right hby] at hm
        have hp := runs_pos x
        omega
  · by_cases hry : runs y ≤ n - k - 2
    · exact hrx (le_trans (word_extends hxy).transformed_runs_mono hry)
    · have hcutx : ¬ OverBudget k x := fun h => hrx (hx.mp h)
      have hcuty : ¬ OverBudget k y := fun h => hry (hy.mp h)
      by_cases hbx : (badColours colour x).Nonempty
      · by_cases hby : (badColours colour y).Nonempty
        · simp only [rawLabel, dite_eq_right hcutx, dite_eq_right hcuty,
            dite_eq_left hbx, dite_eq_left hby] at hm hs
          have hc : leastBad colour x hbx = leastBad colour y hby := by
            apply Fin.ext
            omega
          have hmemx := least_bad_mem colour x hbx
          have hmemy := least_bad_mem colour y hby
          rw [← hc] at hmemy hs
          have hsign := overfill_sign_eq_of_comparable hxy hmemx hmemy
          rw [hsign] at hs
          exact bool_ne_neg _ hs
        · simp only [rawLabel, dite_eq_right hcutx, dite_eq_right hcuty,
            dite_eq_left hbx, dite_eq_right hby] at hm
          have hc := (leastBad colour x hbx).isLt
          omega
      · by_cases hby : (badColours colour y).Nonempty
        · simp only [rawLabel, dite_eq_right hcutx, dite_eq_right hcuty,
            dite_eq_right hbx, dite_eq_left hby] at hm
          have hc := (leastBad colour y hby).isLt
          omega
        · simp only [rawLabel, dite_eq_right hcutx, dite_eq_right hcuty,
            dite_eq_right hbx, dite_eq_right hby] at hs
          have hcomp := chosen_component_eq_of_comparable colour evenFibre hxy
            (lt_of_not_ge hrx) hbx (lt_of_not_ge hry) hby
          rw [hcomp] at hs
          exact bool_ne_neg _ hs

private def tuckerLabel (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (e : Component colour → Bool) (hn : k + 2 < n) : Labelling n (n - 1) :=
  fun x => (⟨(rawLabel colour evenFibre e x).1, raw_label_bound colour evenFibre e hn x⟩,
    (rawLabel colour evenFibre e x).2)

private theorem tucker_label_odd (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (e : Component colour → Bool) (he : ∀ C, e (componentComplement colour C) = !(e C))
    (hn : k + 2 < n) : Odd (tuckerLabel colour evenFibre e hn) := by
  intro x
  have h := raw_label_odd colour evenFibre e he x
  apply Prod.ext
  · apply Fin.ext
    have hm := congrArg (fun p : ℕ × Bool => p.1) h
    simpa [tuckerLabel, opposite] using hm
  · have hs := congrArg (fun p : ℕ × Bool => p.2) h
    simpa [tuckerLabel, opposite] using hs

private theorem tucker_label_no_complement (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card)
    (e : Component colour → Bool) (hn : k + 2 < n) :
    NoComplement (tuckerLabel colour evenFibre e hn) := by
  intro x y hxy h
  apply raw_label_no_complement colour evenFibre e hxy
  apply Prod.ext
  · exact congrArg (fun a : Fin (n - 1) × Bool => a.1.val) h
  · have hs := congrArg (fun a : Fin (n - 1) × Bool => a.2) h
    simpa [opposite, tuckerLabel] using hs

/-- Conjecture 4.13. Every necklace in which each colour occurs an even number
    of times admits a walk in its fair flip graph with at most `k+1` cuts
    from some bisection to its complement. -/
theorem exists_fair_flip_walk (colour : Fin n → Fin k)
    (evenFibre : ∀ c, Even (fibre colour c).card) :
    ∃ A : Bisection colour (k + 1),
      Nonempty ((flipGraph colour (k + 1)).Walk A (complement A)) := by
  change ∃ A : Bisection colour (k + 1),
    (flipGraph colour (k + 1)).Reachable A (complement A)
  by_cases hn : n ≤ k + 2
  · exact small_necklace evenFibre hn
  · by_contra h
    have hn' : k + 2 < n := lt_of_not_ge hn
    obtain ⟨e, he⟩ := exists_component_sign colour h
    let L := tuckerLabel colour evenFibre e hn'
    have ho : Odd L := tucker_label_odd colour evenFibre e he hn'
    have hc : NoComplement L := tucker_label_no_complement colour evenFibre e hn'
    have hd : 0 < n := by omega
    obtain ⟨x, y, hxy, heq⟩ := OctahedralTucker.exists_complementary_pair hd L ho
    exact hc x y hxy heq

end

end NecklaceFlipWalk
