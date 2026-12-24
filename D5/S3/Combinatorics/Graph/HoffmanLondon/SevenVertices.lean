/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Rooted homomorphism counts for a path and a three-arm tree. -/

module

public import D5.S3.Combinatorics.Graph.HoffmanLondon.HomCounts
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-! Rooted homomorphisms into a target graph extend independently along each arm. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HoffmanLondon

open SimpleGraph
open scoped BigOperators

universe u

variable {V : Type u}

/-- Chains of `n` edges in `H` starting at `v`. -/
def Arm (H : SimpleGraph V) : ℕ → V → Type u
  | 0, _ => PUnit
  | n + 1, v => Σ w : H.neighborSet v, Arm H n w

instance [Finite V] (H : SimpleGraph V) (n : ℕ) (v : V) : Finite (Arm H n v) := by
  induction n generalizing v with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ n ih =>
    have (w : H.neighborSet v) : Finite (Arm H n w) := ih w
    exact inferInstanceAs (Finite (Σ w : H.neighborSet v, Arm H n w))

/-- Extend a chain by choosing the image of its first edge. -/
theorem arm_succ [Finite V] (H : SimpleGraph V) (n : ℕ) (v : V)
    [Fintype (H.neighborSet v)] :
    Nat.card (Arm H (n + 1) v) = ∑ w : H.neighborSet v, Nat.card (Arm H n w) := by
  change Nat.card (Σ w : H.neighborSet v, Arm H n w) = _
  exact Nat.card_sigma

/-- The six-vertex path with a new leaf at its third vertex. -/
def attachedLeaf : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val + 1 = v.val ∧ u.val < 5) ∨ (v.val + 1 = u.val ∧ v.val < 5) ∨
      (u.val = 2 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 2)
  symm.symm := by
    intro u v h
    rcases h with h | h | h | h <;> simp_all [and_comm]
  loopless.irrefl := by
    intro u h
    omega

instance attachedLeafDecidable : DecidableRel attachedLeaf.Adj := fun u v =>
  inferInstanceAs (Decidable
    ((u.val + 1 = v.val ∧ u.val < 5) ∨ (v.val + 1 = u.val ∧ v.val < 5) ∨
      (u.val = 2 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 2)))

/-- The seven-vertex witness is a tree. -/
theorem attachedLeaf_isTree : attachedLeaf.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · apply attachedLeaf.connected_iff_exists_forall_reachable.mpr
    refine ⟨2, fun v => ?_⟩
    have h21 : attachedLeaf.Adj 2 1 := by decide
    have h10 : attachedLeaf.Adj 1 0 := by decide
    have h23 : attachedLeaf.Adj 2 3 := by decide
    have h34 : attachedLeaf.Adj 3 4 := by decide
    have h45 : attachedLeaf.Adj 4 5 := by decide
    have h26 : attachedLeaf.Adj 2 6 := by decide
    fin_cases v
    · exact h21.reachable.trans h10.reachable
    · exact h21.reachable
    · exact Reachable.rfl
    · exact h23.reachable
    · exact h23.reachable.trans h34.reachable
    · exact h23.reachable.trans (h34.reachable.trans h45.reachable)
    · exact h26.reachable
  · rw [Nat.card_eq_fintype_card, Nat.card_fin]
    decide

private theorem path_adj_seven {i j : Fin 7} :
    (pathGraph 7).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨
      (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨
      (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 5) := by
  revert i j
  decide

private def pathArms (H : SimpleGraph V) : (pathGraph 7 →g H) ≃ (Σ v, Arm H 6 v) where
  toFun f := ⟨f 0, ⟨f 1, f.map_adj (by decide : (pathGraph 7).Adj 0 1)⟩,
        ⟨f 2, f.map_adj (by decide : (pathGraph 7).Adj 1 2)⟩,
        ⟨f 3, f.map_adj (by decide : (pathGraph 7).Adj 2 3)⟩,
        ⟨f 4, f.map_adj (by decide : (pathGraph 7).Adj 3 4)⟩,
        ⟨f 5, f.map_adj (by decide : (pathGraph 7).Adj 4 5)⟩,
        ⟨f 6, f.map_adj (by decide : (pathGraph 7).Adj 5 6)⟩,
        PUnit.unit⟩
  invFun := fun ⟨v, ⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩, ⟨x4, h4⟩, ⟨x5, h5⟩, ⟨x6, h6⟩, ⟨⟩⟩ =>
    { toFun i := ![v, x1, x2, x3, x4, x5, x6] i
      map_rel' := by
        intro i j h
        rcases path_adj_seven.mp h with h | h | h | h | h | h | h | h | h | h | h | h
        all_goals rcases h with ⟨rfl, rfl⟩
        exacts [h1, h2, h3, h4, h5, h6,
          h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm] }
  left_inv f := by
    apply RelHom.ext
    intro i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨v, ⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩, ⟨x4, h4⟩, ⟨x5, h5⟩, ⟨x6, h6⟩, ⟨⟩⟩
    rfl

private theorem attached_adj_seven {i j : Fin 7} :
    (attachedLeaf).Adj i j ↔
      (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨
      (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨
      (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 2) := by
  revert i j
  decide

private def attachedArms (H : SimpleGraph V) : (attachedLeaf →g H) ≃ (Σ v, Arm H 2 v × Arm H 3 v × Arm H 1 v) where
  toFun f := ⟨f 2, ⟨⟨f 1, f.map_adj (by decide : (attachedLeaf).Adj 2 1)⟩,
        ⟨f 0, f.map_adj (by decide : (attachedLeaf).Adj 1 0)⟩,
        PUnit.unit⟩,
      ⟨⟨f 3, f.map_adj (by decide : (attachedLeaf).Adj 2 3)⟩,
        ⟨f 4, f.map_adj (by decide : (attachedLeaf).Adj 3 4)⟩,
        ⟨f 5, f.map_adj (by decide : (attachedLeaf).Adj 4 5)⟩,
        PUnit.unit⟩,
      ⟨⟨f 6, f.map_adj (by decide : (attachedLeaf).Adj 2 6)⟩,
        PUnit.unit⟩⟩
  invFun := fun ⟨v, ⟨⟨x1, h1⟩, ⟨x0, h0⟩, ⟨⟩⟩,
      ⟨⟨x3, h3⟩, ⟨x4, h4⟩, ⟨x5, h5⟩, ⟨⟩⟩,
      ⟨⟨x6, h6⟩, ⟨⟩⟩⟩ =>
    { toFun i := ![x0, x1, v, x3, x4, x5, x6] i
      map_rel' := by
        intro i j h
        rcases attached_adj_seven.mp h with h | h | h | h | h | h | h | h | h | h | h | h
        all_goals rcases h with ⟨rfl, rfl⟩
        exacts [h1, h0, h3, h4, h5, h6,
          h1.symm, h0.symm, h3.symm, h4.symm, h5.symm, h6.symm] }
  left_inv f := by
    apply RelHom.ext
    intro i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨v, ⟨⟨x1, h1⟩, ⟨x0, h0⟩, ⟨⟩⟩,
      ⟨⟨x3, h3⟩, ⟨x4, h4⟩, ⟨x5, h5⟩, ⟨⟩⟩,
      ⟨⟨x6, h6⟩, ⟨⟩⟩⟩
    rfl


/-- Choose the root image and then extend along the six-edge arm. -/
theorem path_seven_count [Fintype V] (H : SimpleGraph V) :
    homCount (pathGraph 7) H = ∑ v : V, Nat.card (Arm H 6 v) := by
  unfold homCount
  rw [Nat.card_congr (pathArms H)]
  exact Nat.card_sigma (β := fun v => Arm H 6 v)

/-- The three arms supply independent choices at every root image. -/
theorem attached_leaf_count [Fintype V] (H : SimpleGraph V) :
    homCount attachedLeaf H =
      ∑ v : V, Nat.card (Arm H 2 v) * (Nat.card (Arm H 3 v) * Nat.card (Arm H 1 v)) := by
  unfold homCount
  rw [Nat.card_congr (attachedArms H),
    Nat.card_sigma (β := fun v => Arm H 2 v × Arm H 3 v × Arm H 1 v)]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Nat.card_prod]

end D5.S3.Combinatorics.Graph.HoffmanLondon
