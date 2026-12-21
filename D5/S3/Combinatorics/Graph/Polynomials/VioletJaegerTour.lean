/- GID: D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite ribbon tours and their common prefix. -/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.PiLex

/-! # The tour of a ribbon incidence graph -/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour

open Equiv
open scoped BigOperators

/-- Each incidence has a violet dart (`false`) and an emerald dart (`true`). -/
abbrev Dart (I : Type*) := I × Bool

variable {I V E : Type*}

/-- The opposite dart at the same incidence. -/
def opposite (d : Dart I) : Dart I := (d.1, !d.2)

@[simp] theorem opposite_opposite (d : Dart I) : opposite (opposite d) = d := by
  cases d
  simp [opposite]

/-- A rotation preserves the vertex of each dart and is cyclic on each vertex star. -/
structure Ribbon (I V E : Type*) where
  violet : I → V
  emerald : I → E
  rotation : Perm (Dart I)
  tail_rotation : ∀ d, (if (rotation d).2 then Sum.inr (emerald (rotation d).1)
    else Sum.inl (violet (rotation d).1)) =
    (if d.2 then Sum.inr (emerald d.1) else Sum.inl (violet d.1))
  cyclic_star : ∀ d d', (if d.2 then Sum.inr (emerald d.1) else Sum.inl (violet d.1)) =
    (if d'.2 then Sum.inr (emerald d'.1) else Sum.inl (violet d'.1)) →
    rotation.SameCycle d d'

namespace Ribbon

variable (R : Ribbon I V E)

/-- The vertex at which the dart is read. -/
def tail (d : Dart I) : V ⊕ E :=
  if d.2 then Sum.inr (R.emerald d.1) else Sum.inl (R.violet d.1)

@[simp] theorem tail_rotate (d : Dart I) : R.tail (R.rotation d) = R.tail d :=
  R.tail_rotation d

/-- The graph on all vertices keeping just the given incidences. -/
def graph (T : Finset I) : SimpleGraph (V ⊕ E) :=
  SimpleGraph.fromEdgeSet ((fun e => s(Sum.inl (R.violet e), Sum.inr (R.emerald e))) ''
    (T : Set I))

variable [DecidableEq I]

/-- Reverse exactly the darts whose incidence is kept. -/
def reverse (T : Finset I) : Perm (Dart I) where
  toFun d := if d.1 ∈ T then opposite d else d
  invFun d := if d.1 ∈ T then opposite d else d
  left_inv d := by by_cases h : d.1 ∈ T <;> simp [h, opposite]
  right_inv d := by by_cases h : d.1 ∈ T <;> simp [h, opposite]

/-- When a dart is kept, cross its incidence before taking the next dart in the rotation. -/
def tour (T : Finset I) : Perm (Dart I) :=
  R.rotation * reverse T

theorem tour_apply (T : Finset I) (d : Dart I) :
    R.tour T d = R.rotation (if d.1 ∈ T then opposite d else d) := rfl

omit [DecidableEq I] in
private theorem opposite_ne (d : Dart I) : opposite d ≠ d := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [opposite]

/-- At a common dart, the successor is different exactly when the decisions differ. -/
theorem tour_apply_eq_iff {T U : Finset I} (d : Dart I) :
    R.tour T d = R.tour U d ↔ (d.1 ∈ T ↔ d.1 ∈ U) := by
  rw [tour_apply, tour_apply, R.rotation.injective.eq_iff]
  by_cases hT : d.1 ∈ T <;> by_cases hU : d.1 ∈ U <;>
    simp [hT, hU, opposite_ne, Ne.symm (opposite_ne d)]

/-- The dart read at time `n` from the initial dart. -/
def visit (T : Finset I) (base : Dart I) (n : ℕ) : Dart I :=
  (R.tour T ^ n) base

@[simp] theorem visit_zero (T : Finset I) (base : Dart I) :
    R.visit T base 0 = base := rfl

theorem visit_succ (T : Finset I) (base : Dart I) (n : ℕ) :
    R.visit T base (n + 1) = R.tour T (R.visit T base n) := by
  simp [visit, pow_succ']

private theorem visit_add (T : Finset I) (base : Dart I) (n k : ℕ) :
    R.visit T base (n + k) = R.visit T (R.visit T base n) k := by
  rw [Nat.add_comm n k]
  simp only [visit, pow_add, Perm.mul_apply]

/-- If the two runs differ, their earliest different successor is taken at a common dart.
The two decisions agree strictly before that dart. -/
theorem first_divergence {T U : Finset I} {base : Dart I}
    (h : ∃ n, R.visit T base n ≠ R.visit U base n) :
    ∃ n, (∀ k ≤ n, R.visit T base k = R.visit U base k) ∧
      (∀ k < n, ((R.visit T base k).1 ∈ T ↔ (R.visit T base k).1 ∈ U)) ∧
      ¬ ((R.visit T base n).1 ∈ T ↔ (R.visit T base n).1 ∈ U) := by
  have hpos : Nat.find h ≠ 0 := by
    intro he
    have hne := Nat.find_spec h
    rw [he] at hne
    exact hne rfl
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hp : ∀ k ≤ n, R.visit T base k = R.visit U base k := fun k hk =>
    not_not.mp (Nat.find_min h (hn ▸ Nat.lt_succ_of_le hk))
  refine ⟨n, hp, ?_, ?_⟩
  · intro k hk
    apply (R.tour_apply_eq_iff _).mp
    have hs := hp (k + 1) (Nat.succ_le_of_lt hk)
    simpa only [visit_succ, ← hp k hk.le] using hs
  · intro hd
    apply Nat.find_spec h
    rw [hn, visit_succ, visit_succ, ← hp n le_rfl]
    exact (R.tour_apply_eq_iff _).mpr hd

omit [DecidableEq I] in
private theorem graph_empty : R.graph ∅ = ⊥ := by
  simp [graph]

private theorem graph_insert (T : Finset I) (e : I) :
    R.graph (insert e T) =
      R.graph T ⊔ SimpleGraph.edge (Sum.inl (R.violet e)) (Sum.inr (R.emerald e)) := by
  rw [graph, Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
    SimpleGraph.fromEdgeSet_union, sup_comm]
  rfl

omit [DecidableEq I] in
private theorem adj_tails {T : Finset I} {d : Dart I} (hd : d.1 ∈ T) :
    (R.graph T).Adj (R.tail d) (R.tail (opposite d)) := by
  rcases d with ⟨e, b⟩
  have h : (R.graph T).Adj (Sum.inl (R.violet e)) (Sum.inr (R.emerald e)) :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨e, hd, rfl⟩, by simp⟩
  cases b
  · simpa [tail, opposite] using h
  · simpa [tail, opposite] using h.symm

private theorem reachable_visit (T : Finset I) (base : Dart I) (n : ℕ) :
    (R.graph T).Reachable (R.tail base) (R.tail (R.visit T base n)) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    rw [visit_succ, tour_apply, tail_rotate]
    split_ifs with hm
    · exact ih.trans (R.adj_tails hm).reachable
    · exact ih

private theorem reachable_of_sameCycle [Finite I] {T : Finset I} {d d' : Dart I}
    (h : (R.tour T).SameCycle d d') : (R.graph T).Reachable (R.tail d) (R.tail d') := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact hn ▸ R.reachable_visit T d n

private theorem tour_insert (T : Finset I) {e : I} (he : e ∉ T) :
    R.tour (insert e T) = R.tour T * Equiv.swap (e, false) (e, true) := by
  apply Equiv.ext
  intro d
  change R.tour (insert e T) d = R.tour T (Equiv.swap (e, false) (e, true) d)
  rcases d with ⟨f, b⟩
  by_cases hf : f = e
  · subst f
    cases b <;> simp [tour_apply, he, opposite]
  · have h₁ : (f, b) ≠ (e, false) := fun h => hf (congrArg Prod.fst h)
    have h₂ : (f, b) ≠ (e, true) := fun h => hf (congrArg Prod.fst h)
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    simp [tour_apply, hf]

/-- A new permutation follows the old forward path to a splice point until that point
is reached, provided the other splice point belongs to a different old cycle. -/
private theorem follows_to_swap {A : Type*} [DecidableEq A] {f : Perm A} {a b : A}
    (hab : ¬ f.SameCycle a b) (n : ℕ) (x : A)
    (hx : (f ^ n) x = a) : (f * Equiv.swap a b).SameCycle x a := by
  induction n generalizing x with
  | zero =>
    have hxa : x = a := by simpa using hx
    exact hxa.sameCycle _
  | succ n ih =>
    by_cases hxa : x = a
    · exact hxa.sameCycle _
    have hxb : x ≠ b := by
      intro hb
      rw [hb] at hx
      exact hab (show f.SameCycle b a from
        ⟨↑(n + 1 : ℕ), by rwa [zpow_natCast]⟩).symm
    have hstep : (f * Equiv.swap a b) x = f x := by
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    apply (Perm.sameCycle_apply_left (f := f * Equiv.swap a b) (x := x)).mp
    rw [hstep]
    apply ih
    simpa only [pow_succ, Perm.mul_apply] using hx

private theorem splice_cycles {A : Type*} [DecidableEq A] [Finite A]
    {f : Perm A} {a b : A} (hab : ¬ f.SameCycle a b) :
    (∀ x y, f.SameCycle x y → (f * Equiv.swap a b).SameCycle x y) ∧
      (f * Equiv.swap a b).SameCycle a b := by
  let g := f * Equiv.swap a b
  have hfa : f.SameCycle (f a) a := Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl f a)
  have hfb : f.SameCycle (f b) b := Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl f b)
  obtain ⟨n, hn⟩ := hfa.exists_nat_pow_eq
  obtain ⟨m, hm⟩ := hfb.exists_nat_pow_eq
  have ha : g.SameCycle (f a) a := follows_to_swap hab n (f a) hn
  have hb : g.SameCycle (f b) b := by
    simpa only [Equiv.swap_comm b a] using follows_to_swap (hab ∘ Perm.SameCycle.symm) m (f b) hm
  have hab' : g.SameCycle a b := by
    apply Perm.sameCycle_apply_left.mp
    simpa [g, Perm.mul_apply] using hb
  refine ⟨?_, hab'⟩
  have hstep (x : A) : g.SameCycle x (f x) := by
    by_cases hxa : x = a
    · subst x
      exact ha.symm
    by_cases hxb : x = b
    · subst x
      exact hb.symm
    have heq : g x = f x := by
      simp [g, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    rw [← heq, Perm.sameCycle_apply_right]
  intro x y hxy
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => exact Perm.SameCycle.refl g x
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (hstep _)

omit [DecidableEq I] in
private theorem sameCycle_of_walk {T : Finset I} {f : Perm (Dart I)}
    (hstar : ∀ d d', R.tail d = R.tail d' → f.SameCycle d d')
    (hcross : ∀ e ∈ T, f.SameCycle (e, false) (e, true))
    {u v : V ⊕ E} (w : (R.graph T).Walk u v) :
    ∀ d d', R.tail d = u → R.tail d' = v → f.SameCycle d d' := by
  induction w with
  | nil =>
    intro d d' hu hv
    exact hstar d d' (hu.trans hv.symm)
  | @cons u u' v hAdj _ ih =>
    intro d d' hu hv
    obtain ⟨⟨e, he, hEnds⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hAdj
    rcases Sym2.eq_iff.mp hEnds with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact (hstar d (e, false) (hu.trans hl.symm)).trans
        ((hcross e he).trans (ih (e, true) d' hr hv))
    · exact (hstar d (e, true) (hu.trans hr.symm)).trans
        ((hcross e he).symm.trans (ih (e, false) d' hl hv))

private theorem not_adj_of_not_mem {T : Finset I} {e : I}
    (hinj : Function.Injective (fun i => (R.violet i, R.emerald i))) (he : e ∉ T) :
    ¬ (R.graph T).Adj (Sum.inl (R.violet e)) (Sum.inr (R.emerald e)) := by
  intro hadj
  obtain ⟨⟨e', he', h⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
  have hp : (R.violet e', R.emerald e') = (R.violet e, R.emerald e) := by
    simpa [Sym2.eq_iff] using h
  exact he (hinj hp ▸ he')

private theorem erase_forest_cut {T : Finset I} {e : I}
    (hinj : Function.Injective (fun i => (R.violet i, R.emerald i)))
    (hforest : (R.graph T).IsAcyclic) (he : e ∈ T) :
    (R.graph (T.erase e)).IsAcyclic ∧
      ¬ (R.graph (T.erase e)).Reachable (Sum.inl (R.violet e)) (Sum.inr (R.emerald e)) := by
  have ha : (R.graph (insert e (T.erase e))).IsAcyclic := by
    rwa [Finset.insert_erase he]
  rw [R.graph_insert] at ha
  obtain ⟨hF, hreach⟩ := SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp ha
  refine ⟨hF, fun h => ?_⟩
  rcases hreach h with heq | hadj
  · cases heq
  · exact R.not_adj_of_not_mem hinj (Finset.notMem_erase e T) hadj

/-- The cycles of a forest tour are exactly the forest components on the dart tails. -/
theorem sameCycle_iff_reachable [Finite I] (T : Finset I)
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hforest : (R.graph T).IsAcyclic) (d d' : Dart I) :
    (R.tour T).SameCycle d d' ↔ (R.graph T).Reachable (R.tail d) (R.tail d') := by
  refine ⟨R.reachable_of_sameCycle, ?_⟩
  revert hforest d d'
  induction T using Finset.induction_on with
  | empty =>
    intro _ d d' h
    rw [R.graph_empty, SimpleGraph.reachable_bot] at h
    have hrot : R.tour ∅ = R.rotation := by apply Equiv.ext; intro x; simp [tour_apply]
    rw [hrot]
    exact R.cyclic_star d d' h
  | @insert e T he ih =>
    intro hforest d d' h
    have hEnds : (Sum.inl (R.violet e) : V ⊕ E) ≠ Sum.inr (R.emerald e) := by simp
    have hnAdj := R.not_adj_of_not_mem hinj he
    rw [R.graph_insert] at hforest
    obtain ⟨hT, hreach⟩ := SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp hforest
    have hdisj : ¬ (R.tour T).SameCycle (e, false) (e, true) := by
      intro hs
      rcases hreach (R.reachable_of_sameCycle hs) with hh | hh
      · exact hEnds hh
      · exact hnAdj hh
    obtain ⟨hkeep, hjoin⟩ := splice_cycles hdisj
    rw [R.tour_insert T he]
    obtain ⟨w⟩ := h
    apply R.sameCycle_of_walk (f := R.tour T * Equiv.swap (e, false) (e, true)) _ _ w d d' rfl rfl
    · intro x y hxy
      apply hkeep
      exact ih hT x y (hxy ▸ SimpleGraph.Reachable.rfl)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hjoin
      · apply hkeep
        exact ih hT (j, false) (j, true) (R.adj_tails hj).reachable

/-- A spanning tree has one tour cycle containing all darts of the ambient ribbon graph. -/
theorem tour_isCycleOn_univ_of_isTree [Finite I] (T : Finset I)
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (htree : (R.graph T).IsTree) : (R.tour T).IsCycleOn Set.univ := by
  refine ⟨(R.tour T).bijective.bijOn_univ, ?_⟩
  intro d _ d' _
  exact (R.sameCycle_iff_reachable T hinj htree.isAcyclic d d').mpr
    (htree.connected (R.tail d) (R.tail d'))

/-- An omitted incidence is read first at its violet end. -/
def IsVioletJaeger (T : Finset I) (base : Dart I) : Prop :=
  ∀ n, (R.visit T base n).1 ∉ T → (R.visit T base n).2 = true →
    ∃ k < n, R.visit T base k = opposite (R.visit T base n)

private theorem exists_visit [Finite I] {T : Finset I} (h : (R.tour T).IsCycleOn Set.univ)
    (base d : Dart I) : ∃ n, R.visit T base n = d :=
  (h.2 (x := base) (Set.mem_univ _) (y := d) (Set.mem_univ _)).exists_nat_pow_eq

/-- Distinct violet Jaeger tours first disagree at a violet dart. -/
theorem violet_first_divergence [Finite I] {T U : Finset I} {base : Dart I}
    (hT : (R.tour T).IsCycleOn Set.univ) (hTU : T ≠ U)
    (hJT : R.IsVioletJaeger T base) (hJU : R.IsVioletJaeger U base) :
    ∃ n, (∀ k ≤ n, R.visit T base k = R.visit U base k) ∧
      (∀ k < n, ((R.visit T base k).1 ∈ T ↔ (R.visit T base k).1 ∈ U)) ∧
      ¬ ((R.visit T base n).1 ∈ T ↔ (R.visit T base n).1 ∈ U) ∧
      (R.visit T base n).2 = false := by
  classical
  have hdiff : ∃ n, R.visit T base n ≠ R.visit U base n := by
    by_contra! heq
    apply hTU
    ext e
    obtain ⟨k, hk⟩ := R.exists_visit hT base (e, false)
    have he := heq (k + 1)
    rw [visit_succ, visit_succ, ← heq k] at he
    have hm := (R.tour_apply_eq_iff _).mp he
    rw [hk] at hm
    exact hm
  obtain ⟨n, hp, hprev, hnow⟩ := R.first_divergence hdiff
  refine ⟨n, hp, hprev, hnow, ?_⟩
  by_contra hc
  have hv : (R.visit T base n).2 = true := Bool.eq_true_of_not_eq_false hc
  by_cases hm : (R.visit T base n).1 ∈ T
  · have hu : (R.visit U base n).1 ∉ U :=
      fun hu => hnow (iff_of_true hm (hp n le_rfl ▸ hu))
    obtain ⟨k, hk, hOpp⟩ := hJU n hu (hp n le_rfl ▸ hv)
    have hInc : (R.visit T base k).1 = (R.visit T base n).1 := by
      rw [hp k hk.le, hOpp, ← hp n le_rfl]
      rfl
    exact hnow (hInc ▸ hprev k hk)
  · obtain ⟨k, hk, hOpp⟩ := hJT n hm hv
    have hInc : (R.visit T base k).1 = (R.visit T base n).1 := by
      rw [hOpp]
      rfl
    exact hnow (hInc ▸ hprev k hk)

/-- The label at a time is the emerald endpoint of the current incidence, at either color. -/
def label (T : Finset I) (base : Dart I) (n : ℕ) : E :=
  R.emerald (R.visit T base n).1

/-- Each emerald endpoint is encountered in a tour that visits all darts. -/
theorem exists_label [Finite I] {T : Finset I} (h : (R.tour T).IsCycleOn Set.univ)
    (hsurj : Function.Surjective R.emerald) (base : Dart I) (g : E) :
    ∃ n, R.label T base n = g := by
  obtain ⟨e, rfl⟩ := hsurj g
  obtain ⟨n, hn⟩ := R.exists_visit h base (e, true)
  exact ⟨n, by simp [label, hn]⟩

/-- First occurrences embed the emerald labels into the natural-number tour times. -/
noncomputable def firstLabelOrder (T : Finset I) (base : Dart I)
    (h : ∀ g, ∃ n, R.label T base n = g) : E ↪ ℕ := by
  classical
  refine ⟨fun g => Nat.find (h g), ?_⟩
  intro g g' he
  change Nat.find (h g) = Nat.find (h g') at he
  have hg' := Nat.find_spec (h g')
  rw [← he] at hg'
  exact (Nat.find_spec (h g)).symm.trans hg'

/-- Agreement through time `n` gives the same initial segment of first-label orders.
The label at time `n` belongs to that segment. -/
theorem firstLabelOrder_prefix {T U : Finset I} {base : Dart I} {n : ℕ}
    (hT : ∀ g, ∃ k, R.label T base k = g) (hU : ∀ g, ∃ k, R.label U base k = g)
    (hp : ∀ k ≤ n, R.visit T base k = R.visit U base k) :
    (∀ g, R.firstLabelOrder T base hT g ≤ n ↔ R.firstLabelOrder U base hU g ≤ n) ∧
    (∀ g, R.firstLabelOrder T base hT g ≤ n →
      R.firstLabelOrder T base hT g = R.firstLabelOrder U base hU g) ∧
    R.firstLabelOrder T base hT (R.label T base n) ≤ n := by
  classical
  change (∀ g, Nat.find (hT g) ≤ n ↔ Nat.find (hU g) ≤ n) ∧
    (∀ g, Nat.find (hT g) ≤ n → Nat.find (hT g) = Nat.find (hU g)) ∧
    Nat.find (hT (R.label T base n)) ≤ n
  have hlabel (k : ℕ) (hk : k ≤ n) : R.label T base k = R.label U base k :=
    congrArg (fun d : Dart I => R.emerald d.1) (hp k hk)
  have ht (g : E) (hg : Nat.find (hT g) ≤ n) : Nat.find (hU g) ≤ Nat.find (hT g) :=
    Nat.find_min' _ ((hlabel _ hg).symm.trans (Nat.find_spec (hT g)))
  have hu (g : E) (hg : Nat.find (hU g) ≤ n) : Nat.find (hT g) ≤ Nat.find (hU g) :=
    Nat.find_min' _ ((hlabel _ hg).trans (Nat.find_spec (hU g)))
  exact ⟨fun g => ⟨fun h => (ht g h).trans h, fun h => (hu g h).trans h⟩,
    fun g h => le_antisymm (hu g ((ht g h).trans h)) (ht g h), Nat.find_min' _ rfl⟩

private theorem emerald_surjective_of_connected {T : Finset I}
    (h : (R.graph T).Connected) (base : Dart I) : Function.Surjective R.emerald := by
  letI : Nontrivial (V ⊕ E) :=
    ⟨⟨Sum.inl (R.violet base.1), Sum.inr (R.emerald base.1), by simp⟩⟩
  intro g
  obtain ⟨_, hadj⟩ := h.preconnected.exists_adj_of_nontrivial (Sum.inr g)
  obtain ⟨⟨e, _, hend⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
  rcases Sym2.eq_iff.mp hend with h | h
  · cases h.1
  · exact ⟨e, Sum.inr.inj h.2⟩

/-- Every label has a first occurrence in a spanning-tree tour from an ambient dart. -/
theorem exists_label_of_isTree [Finite I] (T : Finset I)
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hT : (R.graph T).IsTree) (base : Dart I) (g : E) : ∃ n, R.label T base n = g :=
  R.exists_label (R.tour_isCycleOn_univ_of_isTree T hinj hT)
    (R.emerald_surjective_of_connected hT.connected base) base g

/-- Keep the ambient incidences other than those skipped before the given time. -/
def remaining (A T : Finset I) (base : Dart I) (n : ℕ) : Finset I :=
  A.filter fun e => e ∈ T ∨ ¬ ∃ k : Fin n, (R.visit T base k).1 = e

/-- The retained tree survives every deletion in its tour prefix. -/
theorem subset_remaining {A T : Finset I} (h : T ⊆ A) (base : Dart I) (n : ℕ) :
    T ⊆ R.remaining A T base n :=
  fun _ he => Finset.mem_filter.mpr ⟨h he, Or.inl he⟩

/-- Two tours with common readings and decisions before a time make the same deletions. -/
theorem remaining_eq (A : Finset I) {T U : Finset I} {base : Dart I} {n : ℕ}
    (hp : ∀ k < n, R.visit T base k = R.visit U base k)
    (hd : ∀ k < n, ((R.visit T base k).1 ∈ T ↔ (R.visit T base k).1 ∈ U)) :
    R.remaining A T base n = R.remaining A U base n := by
  classical
  ext e
  simp only [remaining, Finset.mem_filter]
  have hSeen : (∃ k : Fin n, (R.visit T base k).1 = e) ↔
      ∃ k : Fin n, (R.visit U base k).1 = e := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k, by rwa [← hp k k.isLt]⟩
    · exact ⟨k, by rwa [hp k k.isLt]⟩
  rw [← hSeen]
  by_cases h : ∃ k : Fin n, (R.visit T base k).1 = e
  · have ⟨k, hk⟩ := h
    have hm := hd k k.isLt
    rw [hk] at hm
    simp [h, hm]
  · simp [h]

/-- Erasing the divergent kept incidence leaves the whole prefix on its violet side,
and the next dart on its emerald side. The two sides are disconnected in the erased tree. -/
theorem first_divergence_cut_sides {T U : Finset I} {base : Dart I} {n : ℕ}
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hforest : (R.graph T).IsAcyclic)
    (hprev : ∀ k < n, ((R.visit T base k).1 ∈ T ↔ (R.visit T base k).1 ∈ U))
    (hkeep : (R.visit T base n).1 ∈ T) (hskip : (R.visit T base n).1 ∉ U)
    (hviolet : (R.visit T base n).2 = false) :
    let e := (R.visit T base n).1
    let F := R.graph (T.erase e)
    (∀ k ≤ n, F.Reachable (R.tail (R.visit T base k)) (Sum.inl (R.violet e))) ∧
    ¬ F.Reachable (Sum.inl (R.violet e)) (Sum.inr (R.emerald e)) ∧
    R.tail (R.visit T base (n + 1)) = Sum.inr (R.emerald e) := by
  dsimp only
  let e := (R.visit T base n).1
  have htd : R.tail (R.visit T base n) = Sum.inl (R.violet e) := by simp [tail, hviolet, e]
  have hnond (k : ℕ) (hk : k < n) : (R.visit T base k).1 ≠ e := by
    intro he
    have hm := hprev k hk
    rw [he] at hm
    exact hskip (hm.mp hkeep)
  have hprefix (k : ℕ) (hk : k ≤ n) : R.visit (T.erase e) base k = R.visit T base k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [visit_succ, visit_succ, ih (Nat.le_of_succ_le hk)]
      apply (R.tour_apply_eq_iff _).mpr
      simp [Finset.mem_erase, hnond k (Nat.lt_of_succ_le hk)]
  have hFor (k : ℕ) (hk : k ≤ n) :
      (R.graph (T.erase e)).Reachable (R.tail base) (R.tail (R.visit T base k)) := by
    simpa only [hprefix k hk] using R.reachable_visit (T.erase e) base k
  refine ⟨fun k hk => (hFor k hk).symm.trans (htd ▸ hFor n le_rfl), ?_, ?_⟩
  · exact (R.erase_forest_cut hinj hforest hkeep).2
  · rw [visit_succ, tour_apply, tail_rotate, if_pos hkeep]
    simp [tail, opposite, hviolet, e]

/-- After splicing disjoint cycles at `a` and `b`, every dart of the old `b` cycle
can be reached from `f b` along a segment staying in that old cycle. -/
private theorem splice_cycle_segment {A : Type*} [DecidableEq A] [Finite A]
    {f : Perm A} {a b d : A} (hab : ¬ f.SameCycle a b) (hbd : f.SameCycle b d) :
    ∃ m : ℕ, ((f * Equiv.swap a b) ^ m) (f b) = d ∧
      ∀ k ≤ m, f.SameCycle b (((f * Equiv.swap a b) ^ k) (f b)) := by
  classical
  have hex := (Perm.sameCycle_apply_left.mpr hbd).exists_nat_pow_eq
  let m := Nat.find hex
  have hd : (f ^ m) (f b) = d := Nat.find_spec hex
  have hcycle (k : ℕ) : f.SameCycle b ((f ^ k) (f b)) := by
    simpa only [Perm.sameCycle_pow_right, Perm.sameCycle_apply_right] using
      (Perm.SameCycle.refl f b)
  have hna (k : ℕ) : (f ^ k) (f b) ≠ a := by
    intro he
    exact hab (he ▸ (hcycle k)).symm
  have hnb (k : ℕ) (hk : k < m) : (f ^ k) (f b) ≠ b := by
    intro he
    have hreturn : (f ^ (k + 1)) (f b) = f b := by
      rw [pow_succ', Perm.mul_apply, he]
    have hshort : (f ^ (m - (k + 1))) (f b) = d := by
      rw [← hreturn, ← Perm.mul_apply, ← pow_add, show m - (k + 1) + (k + 1) = m by omega]
      exact hd
    exact Nat.find_min hex (show m - (k + 1) < m by omega) hshort
  have heq (k : ℕ) (hk : k ≤ m) :
      ((f * Equiv.swap a b) ^ k) (f b) = (f ^ k) (f b) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pow_succ', Perm.mul_apply]
      rw [ih (by omega), Equiv.swap_apply_of_ne_of_ne (hna k) (hnb k (by omega))]
  refine ⟨m, (heq m le_rfl).trans hd, fun k hk => ?_⟩
  rw [heq k hk]
  exact hcycle k

/-- Crossing a retained forest incidence visits every dart of the entered component
of the erased forest along a segment entirely within that component. -/
theorem visit_cut_segment [Finite I] {T : Finset I} (base : Dart I) (n : ℕ)
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hforest : (R.graph T).IsAcyclic) (hkeep : (R.visit T base n).1 ∈ T)
    (d : Dart I)
    (hd : (R.graph (T.erase (R.visit T base n).1)).Reachable
      (R.tail (opposite (R.visit T base n))) (R.tail d)) :
    ∃ m : ℕ, R.visit T base (n + 1 + m) = d ∧
      ∀ k ≤ m, (R.graph (T.erase (R.visit T base n).1)).Reachable
        (R.tail (opposite (R.visit T base n))) (R.tail (R.visit T base (n + 1 + k))) := by
  let a := R.visit T base n
  let b := opposite a
  let f := R.tour (T.erase a.1)
  have ⟨hF, hcut⟩ := R.erase_forest_cut hinj hforest hkeep
  have hsplice : R.tour T = f * Equiv.swap a b := by
    have ha (x : Dart I) (hx : x.1 ∈ T) :
        R.tour T = R.tour (T.erase x.1) * Equiv.swap x (opposite x) := by
      rcases x with ⟨e, c⟩
      have ht := R.tour_insert (T.erase e) (Finset.notMem_erase e T)
      rw [Finset.insert_erase hx] at ht
      cases c
      · simpa [opposite] using ht
      · simpa [opposite, Equiv.swap_comm (e, false) (e, true)] using ht
    exact ha a hkeep
  have hab : ¬ f.SameCycle a b := by
    intro h
    have hr : (R.graph (T.erase a.1)).Reachable (R.tail a) (R.tail (opposite a)) :=
      (R.sameCycle_iff_reachable _ hinj hF a b).mp h
    have hc : ¬ (R.graph (T.erase a.1)).Reachable
        (Sum.inl (R.violet a.1)) (Sum.inr (R.emerald a.1)) := hcut
    generalize ha : a = x at hr hc
    rcases x with ⟨e, c⟩
    cases c
    · exact hc (by simpa [tail, opposite] using hr)
    · exact hc (by simpa [tail, opposite] using hr.symm)
  have hbd : f.SameCycle b d := (R.sameCycle_iff_reachable _ hinj hF b d).mpr hd
  obtain ⟨m, hm, hseg⟩ := splice_cycle_segment hab hbd
  have hnext : R.visit T base (n + 1) = f b := by
    rw [visit_succ, hsplice, Perm.mul_apply]
    change f (Equiv.swap a b a) = f b
    rw [Equiv.swap_apply_left]
  have htime (k : ℕ) : R.visit T base (n + 1 + k) = ((f * Equiv.swap a b) ^ k) (f b) := by
    rw [R.visit_add, hnext, visit, hsplice]
  refine ⟨m, (htime m).trans hm, fun k hk => ?_⟩
  rw [htime k]
  exact (R.sameCycle_iff_reachable _ hinj hF _ _).mp (hseg k hk)

/-- At a retained violet dart of a violet Jaeger forest, all other incidences crossing
from outside the entered emerald component to an emerald vertex in it have already
been deleted. In particular this holds at the first differing decision of two tours. -/
theorem crossing_deleted_before_violet_visit [Finite I] {A T : Finset I} {base : Dart I} {n : ℕ}
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hforest : (R.graph T).IsAcyclic) (hJT : R.IsVioletJaeger T base)
    (hkeep : (R.visit T base n).1 ∈ T) (hviolet : (R.visit T base n).2 = false) :
    let s := (R.visit T base n).1
    let F := R.graph (T.erase s)
    ∀ e, e ≠ s → F.Reachable (Sum.inr (R.emerald s)) (Sum.inr (R.emerald e)) →
      ¬ F.Reachable (Sum.inr (R.emerald s)) (Sum.inl (R.violet e)) →
      e ∉ R.remaining A T base n := by
  dsimp only
  intro e hne hin hout
  let s := (R.visit T base n).1
  have htail : R.tail (opposite (R.visit T base n)) = Sum.inr (R.emerald s) := by
    simp [tail, opposite, hviolet, s]
  have hnot : e ∉ T := by
    intro he
    have ha : (R.graph (T.erase s)).Adj (R.tail (e, true)) (R.tail (opposite (e, true))) :=
      R.adj_tails (Finset.mem_erase.mpr ⟨hne, he⟩)
    exact hout (hin.trans (by simpa [tail, opposite] using ha.reachable))
  have hd : (R.graph (T.erase s)).Reachable
      (R.tail (opposite (R.visit T base n))) (R.tail (e, true)) := by
    rw [htail]
    simpa [tail] using hin
  obtain ⟨m, hm, hseg⟩ := R.visit_cut_segment base n hinj hforest hkeep (e, true) hd
  obtain ⟨j, hj, hjd⟩ := hJT (n + 1 + m) (by rwa [hm]) (by rw [hm])
  have hjd' : R.visit T base j = (e, false) := by simpa [hm, opposite] using hjd
  have hjlt : j < n := by
    by_contra! hjn
    have hjne : j ≠ n := by
      intro heq
      exact hne (congrArg Prod.fst (heq ▸ hjd').symm)
    let k := j - (n + 1)
    have hjk : n + 1 + k = j := by dsimp [k]; omega
    have hkm : k ≤ m := by omega
    have hr := hseg k hkm
    rw [htail, hjk, hjd'] at hr
    exact hout (by simpa [tail] using hr)
  intro he
  rcases (Finset.mem_filter.mp he).2 with ht | hskip
  · exact hnot ht
  · exact hskip ⟨⟨j, hjlt⟩, congrArg Prod.fst hjd'⟩

private theorem reachable_erase_or {T : Finset I} {t : I} (ht : t ∈ T)
    {u : V ⊕ E} (h : (R.graph T).Reachable u (Sum.inl (R.violet t))) :
    (R.graph (T.erase t)).Reachable u (Sum.inl (R.violet t)) ∨
      (R.graph (T.erase t)).Reachable u (Sum.inr (R.emerald t)) := by
  rw [← Finset.insert_erase ht, R.graph_insert] at h
  have walkToCut {x y : V ⊕ E} (w :
      (R.graph (T.erase t) ⊔ SimpleGraph.edge (Sum.inl (R.violet t))
        (Sum.inr (R.emerald t))).Walk x y) :
      (R.graph (T.erase t)).Reachable x y ∨
        (R.graph (T.erase t)).Reachable x (Sum.inl (R.violet t)) ∨
        (R.graph (T.erase t)).Reachable x (Sum.inr (R.emerald t)) := by
    induction w with
    | nil => exact Or.inl SimpleGraph.Reachable.rfl
    | cons hadj _ ih =>
      rcases hadj with hadj | hadj
      · rcases ih with h | h | h
        · exact Or.inl (hadj.reachable.trans h)
        · exact Or.inr (Or.inl (hadj.reachable.trans h))
        · exact Or.inr (Or.inr (hadj.reachable.trans h))
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hadj).1 with h | h
        · exact Or.inr (Or.inl (h.1 ▸ SimpleGraph.Reachable.rfl))
        · exact Or.inr (Or.inr (h.1 ▸ SimpleGraph.Reachable.rfl))
  obtain ⟨w⟩ := h
  rcases walkToCut w with h | h
  · exact Or.inl h
  · exact h

/-- The number of retained incidences at the specified emerald vertex. -/
noncomputable def emeraldDegree (T : Finset I) (g : E) : ℕ := by
  classical
  exact (T.filter fun e => R.emerald e = g).card

omit [DecidableEq I] in
/-- The emerald fibers count each retained incidence once. -/
theorem sum_emeraldDegree [Fintype E] (T : Finset I) :
    ∑ g : E, R.emeraldDegree T g = T.card := by
  classical
  exact (Finset.card_eq_sum_card_fiberwise (f := R.emerald) (s := T)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm

omit [DecidableEq I] in
/-- With distinct endpoint pairs, the total emerald degree counts the edges of the spanning tree. -/
theorem sum_emeraldDegree_of_isTree [Fintype V] [Fintype E] {T : Finset I}
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hT : (R.graph T).IsTree) :
    ∑ g : E, R.emeraldDegree T g = Fintype.card V + Fintype.card E - 1 := by
  classical
  let edge : I → Sym2 (V ⊕ E) := fun e => s(Sum.inl (R.violet e), Sum.inr (R.emerald e))
  have hedge : (R.graph T).edgeFinset = T.image edge := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, graph, SimpleGraph.edgeSet_fromEdgeSet, Finset.mem_image]
    change e ∈ edge '' (T : Set I) \ Sym2.diagSet ↔ ∃ i ∈ T, edge i = e
    constructor
    · exact fun h => h.1
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, by simp [edge]⟩
  have hedge_inj : Function.Injective edge := by
    intro i j hij
    apply hinj
    simpa [edge, Sym2.eq_iff] using hij
  have hcard := hT.card_edgeFinset
  rw [hedge, Finset.card_image_of_injective _ hedge_inj, Fintype.card_sum] at hcard
  rw [R.sum_emeraldDegree T]
  omega

omit [DecidableEq I] in
/-- The degree-minus-one emerald coordinates of every spanning tree sum to `|V| - 1`. -/
theorem sum_emeraldDegree_sub_one_of_isTree [Fintype V] [Fintype E] {T : Finset I}
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hT : (R.graph T).IsTree) :
    ∑ g : E, ((R.emeraldDegree T g : ℤ) - 1) = (Fintype.card V : ℤ) - 1 := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, R.sum_emeraldDegree_of_isTree hinj hT]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  haveI := hT.connected.nonempty
  have hpos : 0 < Fintype.card (V ⊕ E) := Fintype.card_pos
  rw [Fintype.card_sum] at hpos
  omega

private theorem exchange_at_emerald {T : Finset I} {s : I}
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hT : (R.graph T).IsTree) (hs : s ∉ T) :
    ∃ t ∈ T, R.emerald t = R.emerald s ∧
      (R.graph (T.erase t)).Reachable (Sum.inl (R.violet t)) (Sum.inl (R.violet s)) ∧
      (R.graph (insert s (T.erase t))).IsTree ∧
      ∀ g, R.emeraldDegree (insert s (T.erase t)) g = R.emeraldDegree T g := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.preconnected.exists_isPath
    (Sum.inr (R.emerald s)) (Sum.inl (R.violet s))
  cases p with
  | cons hadj w =>
    obtain ⟨⟨t, ht, hend⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
    rcases Sym2.eq_iff.mp hend with h | ⟨hv, he⟩
    · cases h.1
    have hE := Sum.inr.inj he
    subst hv
    have hpath := (SimpleGraph.Walk.cons_isPath_iff hadj w).mp hp
    have hside : (R.graph (T.erase t)).Reachable (Sum.inl (R.violet t)) (Sum.inl (R.violet s)) := by
      refine ⟨w.transfer _ fun e he => ?_⟩
      have heT := w.edges_subset_edgeSet he
      rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at heT
      obtain ⟨i, hi, rfl⟩ := heT.1
      have hne : i ≠ t := by
        rintro rfl
        exact hpath.2 (hE ▸ w.snd_mem_support_of_mem_edges he)
      exact (SimpleGraph.mem_edgeSet (G := R.graph (T.erase t))).mpr
        (R.adj_tails (d := (i, false)) (Finset.mem_erase.mpr ⟨hne, hi⟩))
    obtain ⟨hF, hcut⟩ := R.erase_forest_cut hinj hT.isAcyclic ht
    have hdiff : ¬ (R.graph (T.erase t)).Reachable
        (Sum.inl (R.violet s)) (Sum.inr (R.emerald s)) := by
      rw [← hE]
      exact fun h => hcut (hside.trans h)
    have hnew : (R.graph (insert s (T.erase t))).IsTree := by
      rw [R.graph_insert]
      refine ⟨{ preconnected := ?_, nonempty := hT.connected.nonempty },
        hF.sup_edge_of_not_reachable hdiff⟩
      have hlink : (R.graph (T.erase t) ⊔ SimpleGraph.edge (Sum.inl (R.violet s))
          (Sum.inr (R.emerald s))).Reachable (Sum.inr (R.emerald t)) (Sum.inl (R.violet t)) := by
        have ha := (R.adj_tails (T := insert s (T.erase t)) (d := (s, true))
          (Finset.mem_insert_self s _)).reachable
        rw [R.graph_insert] at ha
        rw [hE]
        exact ha.trans (hside.symm.mono le_sup_left)
      have hreach (u : V ⊕ E) :
          (R.graph (T.erase t) ⊔ SimpleGraph.edge (Sum.inl (R.violet s))
            (Sum.inr (R.emerald s))).Reachable u (Sum.inl (R.violet t)) := by
        rcases R.reachable_erase_or ht (hT.connected u (Sum.inl (R.violet t))) with h | h
        · exact h.mono le_sup_left
        · exact (h.mono le_sup_left).trans hlink
      exact fun u v => (hreach u).trans (hreach v).symm
    refine ⟨t, ht, hE, hside, hnew, fun g => ?_⟩
    have hst : s ∉ T.erase t := fun h => hs (Finset.mem_erase.mp h).2
    have hsf : s ∉ (T.erase t).filter (fun i => R.emerald i = g) :=
      fun h => hst (Finset.mem_filter.mp h).1
    have htf : t ∉ (T.erase t).filter (fun i => R.emerald i = g) :=
      fun h => Finset.notMem_erase t T (Finset.mem_filter.mp h).1
    calc
      R.emeraldDegree (insert s (T.erase t)) g =
          R.emeraldDegree (insert t (T.erase t)) g := by
        simp only [emeraldDegree, Finset.filter_insert, hE]
        split_ifs
        · rw [Finset.card_insert_of_notMem hsf, Finset.card_insert_of_notMem htf]
        · rfl
      _ = R.emeraldDegree T g := by rw [Finset.insert_erase ht]

/-- Prefer skipping at a violet dart and keeping at an emerald dart. -/
private noncomputable def decisionWord (T : Finset I) (base : Dart I) : Lex (ℕ → ℕ) := by
  classical
  exact toLex fun n =>
    if ((R.visit T base n).1 ∈ T ↔ (R.visit T base n).2 = true) then 0 else 1

/-- Each realizable emerald degree vector has a violet Jaeger representative for any base dart. -/
theorem exists_violetJaeger_of_isTree [Finite I] {T : Finset I} (base : Dart I)
    (hinj : Function.Injective (fun e => (R.violet e, R.emerald e)))
    (hT : (R.graph T).IsTree) :
    ∃ U, (R.graph U).IsTree ∧ (∀ g, R.emeraldDegree U g = R.emeraldDegree T g) ∧
      R.IsVioletJaeger U base := by
  classical
  let := Fintype.ofFinite I
  let S : Set (Finset I) := {U | (R.graph U).IsTree ∧
    ∀ g, R.emeraldDegree U g = R.emeraldDegree T g}
  obtain ⟨U, ⟨hU, hdegree⟩, hmin⟩ :=
    Set.exists_min_image S (fun U => R.decisionWord U base) S.toFinite ⟨T, hT, fun _ => rfl⟩
  refine ⟨U, hU, hdegree, ?_⟩
  intro N hskip hc
  by_contra! hbad
  let s := (R.visit U base N).1
  change s ∉ U at hskip
  have hNs : R.visit U base N = (s, true) := Prod.ext rfl hc
  obtain ⟨t, ht, hE, hside, hnew, hcount⟩ := R.exchange_at_emerald hinj hU hskip
  let W := insert s (U.erase t)
  have hsat : s ≠ t := fun h => hskip (h.symm ▸ ht)
  have hOpp : ∀ j < N, R.visit U base j ≠ (s, false) := by
    simpa [hNs, opposite] using hbad
  have hex : ∃ i, (R.visit U base i).1 = s ∨ (R.visit U base i).1 = t := ⟨N, Or.inl rfl⟩
  let n := Nat.find hex
  have hn : n ≤ N := Nat.find_min' hex (Or.inl rfl)
  have hfirst : (R.visit U base n).1 = s ∨ (R.visit U base n).1 = t := Nat.find_spec hex
  have hprev (j : ℕ) (hj : j < n) : (R.visit U base j).1 ≠ s ∧ (R.visit U base j).1 ≠ t :=
    not_or.mp (Nat.find_min hex hj)
  have hagree (j : ℕ) (hj : j ≤ n) : R.visit U base j = R.visit W base j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [visit_succ, visit_succ, ← ih (by omega)]
      exact (R.tour_apply_eq_iff _).mpr (by simp [W, (hprev j (by omega)).1, (hprev j (by omega)).2])
  have hword : R.decisionWord W base < R.decisionWord U base := by
    refine ⟨n, fun j hj => ?_, ?_⟩
    · simp [decisionWord, ← hagree j hj.le, W, (hprev j hj).1, (hprev j hj).2]
    · rcases hfirst with hs | htr
      · have hnv : R.visit U base n = (s, true) := by
          refine Prod.ext (x := R.visit U base n) (y := (s, true)) hs ?_
          by_contra hfalse
          have heq : R.visit U base n = (s, false) := Prod.ext hs (Bool.eq_false_of_not_eq_true hfalse)
          have hnlt : n < N := lt_of_le_of_ne hn (fun h => by simp [h, hNs] at heq)
          exact hOpp n hnlt heq
        simp [decisionWord, ← hagree n le_rfl, hnv, W, hskip]
      · have hnv : R.visit U base n = (t, false) := by
          refine Prod.ext (x := R.visit U base n) (y := (t, false)) htr ?_
          by_contra htrue
          have heq : R.visit U base n = (t, true) := Prod.ext htr (Bool.eq_true_of_not_eq_false htrue)
          have hkeep : (R.visit U base n).1 ∈ U := htr ▸ ht
          have hd : (R.graph (U.erase (R.visit U base n).1)).Reachable
              (R.tail (opposite (R.visit U base n))) (R.tail (s, false)) := by
            simpa [heq, tail, opposite] using hside
          obtain ⟨m, hm, hseg⟩ := R.visit_cut_segment base n hinj hU.isAcyclic hkeep (s, false) hd
          -- Until the violet dart of `s`, the tour stays on the violet side of the cut.
          have hNm : N ≤ n + 1 + m := by
            by_contra! h
            exact hOpp _ h hm
          have hnlt : n < N := lt_of_le_of_ne hn (fun h => hsat (by simpa [h, hNs] using htr))
          have hoff : n + 1 + (N - (n + 1)) = N := by omega
          have hr := hseg (N - (n + 1)) (by omega)
          rw [hoff, hNs, heq] at hr
          exact (R.erase_forest_cut hinj hU.isAcyclic ht).2
            (by simpa [tail, opposite, hE] using hr)
        simp [decisionWord, ← hagree n le_rfl, hnv, W, ht, hsat.symm]
  exact (not_lt_of_ge (hmin W ⟨hnew, fun g => (hcount g).trans (hdegree g)⟩)) hword

end Ribbon
end D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour
