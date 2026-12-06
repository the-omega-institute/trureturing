/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/FastWitness
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage.entry_covered
   digest: Degree-preserving injective assignments decide the existence of a local edge-moving involution. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.ConnectedCensus
import Mathlib.Data.List.Sections

namespace AndresRezan.ConnectedCensus
open SimpleGraph

/-- Injective selections, taking one value from each successive list. -/
def injectiveChoices {α : Type} [DecidableEq α] : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => (injectiveChoices xss).flatMap fun tail =>
      (xs.filter fun x => !tail.contains x).map fun x => x :: tail

theorem mem_injectiveChoices {α : Type} [DecidableEq α] {xs : List (List α)} {ys : List α}
    (h : List.Forall₂ (· ∈ ·) ys xs) (hd : ys.Nodup) :
    ys ∈ injectiveChoices xs := by
  induction h with
  | nil => simp [injectiveChoices]
  | @cons a as l ls hmem hrest ih =>
    rw [List.nodup_cons] at hd
    apply List.mem_flatMap.mpr
    refine ⟨_, ih hd.2, ?_⟩
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hmem, by simpa using hd.1⟩, rfl⟩

def degreeChoices {n m : ℕ} (a : Labels n) (b : Labels m) : List (List (Fin m)) :=
  (List.finRange n).map fun u =>
    (List.finRange m).filter fun v => decide ((graphOf a).degree u = (graphOf b).degree v)

def evalChoice {n m : ℕ} [NeZero m] (l : List (Fin m)) (u : Fin n) : Fin m :=
  l[u.val]?.getD 0

private theorem map_forall₂ {α β : Type} (xs : List α) (f : α → β) (g : α → List β)
    (h : ∀ a, f a ∈ g a) : List.Forall₂ (· ∈ ·) (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x) ih

theorem iso_mem_choices {n m : ℕ} [NeZero m] {a : Labels n} {b : Labels m}
    (i : graphOf a ≃g graphOf b) :
    ∃ l ∈ injectiveChoices (degreeChoices a b), ∀ u, evalChoice l u = i u := by
  refine ⟨(List.finRange n).map i, mem_injectiveChoices ?_ ?_, ?_⟩
  · unfold degreeChoices
    apply map_forall₂
    intro u
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (i.degree_eq u).symm⟩
  · exact (List.nodup_finRange n).map i.toEquiv.injective
  · intro u
    simp [evalChoice, u.isLt]

def witnessFun {n : ℕ} (l : Labels n) (p : Fin n → Fin n) : Prop :=
  Function.Involutive p ∧
    ∀ u v, (graphOf l).Adj u v →
      (graphOf l).Adj (p u) (p v) ∧
      ¬ ((p u = u ∧ p v = v) ∨ (p u = v ∧ p v = u))

instance {n : ℕ} (l : Labels n) (p : Fin n → Fin n) : Decidable (witnessFun l p) := by
  unfold witnessFun Function.Involutive
  infer_instance

def localFast {n : ℕ} (l : Labels n) : Bool :=
  match n with
  | 0 => true
  | _ + 1 =>
    if edgeCount l % 2 = 1 then false else
      (injectiveChoices (degreeChoices l l)).any fun xs => decide (witnessFun l (evalChoice xs))

theorem localFast_iff {n : ℕ} (l : Labels n) : localFast l = true ↔ HasEdgeFree (graphOf l) := by
  cases n with
  | zero =>
    simp only [localFast, true_iff]
    let i : graphOf l ≃g graphOf l := SimpleGraph.Iso.refl
    exact ⟨i, (edgeFree_iff_endpoints i).mpr ⟨fun u => u.elim0, fun {u} => u.elim0⟩⟩
  | succ n =>
    simp only [localFast]
    split
    next ho =>
      constructor
      · simp
      · intro h
        have he := even_card_edgeSet_of_hasEdgeFree h
        rw [← edgeCount_eq, Nat.even_iff] at he
        omega
    next he =>
      rw [List.any_eq_true]
      constructor
      · rintro ⟨xs, _, hx⟩
        obtain ⟨inv, h⟩ := of_decide_eq_true hx
        let p := Equiv.ofBijective (evalChoice xs) ⟨inv.injective, inv.surjective⟩
        let i : graphOf l ≃g graphOf l := ⟨p, by
          intro u v
          constructor
          · intro ha
            simpa only [inv u, inv v] using (h (evalChoice xs u) (evalChoice xs v) ha).1
          · intro ha
            exact (h u v ha).1⟩
        exact ⟨i, (edgeFree_iff_endpoints i).mpr ⟨inv, fun {u v} ha ↦ (h u v ha).2⟩⟩
      · rintro ⟨i, hi⟩
        obtain ⟨xs, hx, heq⟩ := iso_mem_choices i
        obtain ⟨inv, h⟩ := (edgeFree_iff_endpoints i).mp hi
        refine ⟨xs, hx, decide_eq_true ?_⟩
        refine ⟨fun u => ?_, fun u v ha => ?_⟩
        · simp only [heq, inv u]
        · simp only [heq]
          exact ⟨i.map_adj_iff.mpr ha, h ha⟩

def usableFast {n : ℕ} (d : ℕ) (l : Labels n) : Bool :=
  decide ((graphOf l).Connected ∧ (∀ u, ∃ v, (graphOf l).Adj u v) ∧ edgeCount l ≤ d) &&
    (decide (2 * edgeCount l ≤ d) || localFast l)

theorem usableFast_iff {n : ℕ} (d : ℕ) (l : Labels n) :
    usableFast d l = true ↔ (graphOf l).Connected ∧ (∀ u, ∃ v, (graphOf l).Adj u v) ∧
      edgeCount l ≤ d ∧ (2 * edgeCount l ≤ d ∨ HasEdgeFree (graphOf l)) := by
  simp only [usableFast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, localFast_iff, and_assoc]

end AndresRezan.ConnectedCensus
