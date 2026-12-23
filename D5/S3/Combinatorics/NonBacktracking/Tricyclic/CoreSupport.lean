/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Stochastic]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_kemeny; instance=D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_reaches
   digest: Each tabulated core transition is doubly stochastic and irreducible. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Core
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Eval

/-! In each core, a finite distance certificate supplies positive transitions to every target. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators
open Matrix

/-- The branch vertices have consecutive labels in every listed row. -/
abbrev Branch (c : Core) := {v : Fin 4 // v.val < (endpoints c).size - 2}

/-- Each listed edge has two canonically ordered endpoints in the branch range. -/
theorem ends_bounds (c : Core) (e : Edge c) :
    (ends c e).1.val < (endpoints c).size - 2 ∧
      (ends c e).2.val < (endpoints c).size - 2 ∧ (ends c e).1 ≤ (ends c e).2 := by
  revert e
  fin_cases c <;> decide +kernel

def leftBranch (c : Core) (e : Edge c) : Branch c := ⟨_, (ends_bounds c e).1⟩

def rightBranch (c : Core) (e : Edge c) : Branch c := ⟨_, (ends_bounds c e).2.1⟩

/-- Every listed core has between three and six unoriented edges. -/
theorem endpoints_size_bounds (c : Core) :
    3 ≤ (endpoints c).size ∧ (endpoints c).size ≤ 6 := by
  fin_cases c <;> decide +kernel

/-- Each branch of a listed core has at least three outgoing darts. -/
theorem branch_min_degree (c : Core) (v : Branch c) :
    3 ≤ degree c v.val := by
  revert v
  fin_cases c <;> decide +kernel

/-- Positive branch degree supplies a dart leaving the branch. -/
theorem branch_tail_exists (c : Core) (v : Branch c) : ∃ a : Dart c, tail c a = v.val := by
  have hpos : 0 < degree c v.val := (by decide : 0 < 3).trans_le (branch_min_degree c v)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

def hubRotateBranches : Equiv.Perm (Branch hub) :=
  (Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩).trans (Equiv.swap ⟨0, by decide⟩ ⟨3, by decide⟩)

def hubRotateEdges : Equiv.Perm (Edge hub) :=
  ((Equiv.swap (0 : Fin 6) 4).trans (Equiv.swap 0 5)).trans
    ((Equiv.swap 1 2).trans (Equiv.swap 1 3))

def hubRotateFlip (e : Edge hub) : Bool := e.val == 1 || e.val == 3

/-- Cyclic relabeling of the hub arms preserves both endpoints, with specified flips. -/
theorem hub_rotation_endpoints (e : Edge hub) :
    (hubRotateBranches (leftBranch hub e) =
      if hubRotateFlip e then rightBranch hub (hubRotateEdges e) else leftBranch hub (hubRotateEdges e)) ∧
    (hubRotateBranches (rightBranch hub e) =
      if hubRotateFlip e then leftBranch hub (hubRotateEdges e) else rightBranch hub (hubRotateEdges e)) := by
  change Fin 6 at e
  fin_cases e <;> decide +kernel

/-- Reversal exchanges orientations of one edge, including for loops. -/
theorem reverse_spec (c : Core) (a : Dart c) :
    reverse c (reverse c a) = a ∧ reverse c a ≠ a ∧
      dartEdge c (reverse c a) = dartEdge c a ∧ head c (reverse c a) = tail c a := by
  revert a
  fin_cases c <;> decide +kernel

/-- The core transition over the real numbers, for use in the expanded chain. -/
noncomputable def transitionReal (c : Core) : Matrix (Dart c) (Dart c) ℝ :=
  (transition c).map (Rat.castHom ℝ)

set_option maxRecDepth 10000 in
private theorem stochastic_data (c : Core) :
    (∀ a b, 0 ≤ transition c a b) ∧
      (∀ a, ∑ b, transition c a b = 1) ∧ (∀ b, ∑ a, transition c a b = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold transition
    split
    · have hd : 1 ≤ degree c (head c a) := Finset.card_pos.mpr
        ⟨reverse c a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hd))
    · exact le_rfl
  · fin_cases c <;> decide +kernel
  · fin_cases c <;> decide +kernel

theorem transitionReal_stochastic (c : Core) :
    transitionReal c ∈ rowStochastic ℝ (Dart c) ∧
      transitionReal c ∈ colStochastic ℝ (Dart c) := by
  obtain ⟨hp, hr, hc⟩ := stochastic_data c
  have hnonneg (a b : Dart c) : 0 ≤ transitionReal c a b := by
    change 0 ≤ ((transition c a b : ℚ) : ℝ)
    exact_mod_cast hp a b
  refine ⟨mem_rowStochastic_iff_sum.mpr ⟨hnonneg, ?_⟩,
    mem_colStochastic_iff_sum.mpr ⟨hnonneg, ?_⟩⟩
  · intro a
    change (∑ b, ((transition c a b : ℚ) : ℝ)) = 1
    exact_mod_cast hr a
  · intro b
    change (∑ a, ((transition c a b : ℚ) : ℝ)) = 1
    exact_mod_cast hc b

private def targetDistances (c : Core) (b : Dart c) : Array ℕ := Id.run do
  let n := 2 * (endpoints c).size
  let darts := List.finRange n
  let mut distances := Array.ofFn (n := n) fun a => if a = b then 0 else n
  for _ in [:n] do
    let previous := distances
    distances := Array.ofFn (n := n) fun a =>
      darts.foldl (fun best k =>
        if 0 < transition c a k then min best (previous[k.val]! + 1) else best)
        previous[a.val]!
  return distances

private def distanceTable : Array (Array (Array ℕ)) :=
  eval% (Array.ofFn fun (c : Core) => Array.ofFn (targetDistances c))

private def distance (c : Core) (a b : Dart c) : ℕ :=
  ((distanceTable[c.val]!)[b.val]!)[a.val]!

private def nextDart (c : Core) (a b : Dart c) : Dart c :=
  ((List.finRange (2 * (endpoints c).size)).find? fun k =>
    0 < transition c a k ∧ distance c k b < distance c a b).getD a

set_option maxRecDepth 10000 in
private theorem distance_step (c : Core) (a b : Dart c) (h : a ≠ b) :
    0 < transition c a (nextDart c a b) ∧ distance c (nextDart c a b) b < distance c a b := by
  revert a b
  fin_cases c <;> decide +kernel

theorem transitionReal_reaches (c : Core) (a b : Dart c) :
    Relation.ReflTransGen (fun i j => 0 < transitionReal c i j) a b := by
  have go (n : ℕ) : ∀ i, distance c i b = n →
      Relation.ReflTransGen (fun j k => 0 < transitionReal c j k) i b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      by_cases h : i = b
      · subst i
        exact .refl
      · let k := nextDart c i b
        obtain ⟨hpos, hlt⟩ := distance_step c i b h
        apply Relation.ReflTransGen.head _ (ih _ (hlt.trans_eq hi) k rfl)
        change 0 < ((transition c i k : ℚ) : ℝ)
        exact_mod_cast hpos
  exact go _ a rfl

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
