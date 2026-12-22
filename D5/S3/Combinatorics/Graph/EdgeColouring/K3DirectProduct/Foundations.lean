/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform offset factors for the direct product of K3 with a cyclic column set.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace K3DirectProduct

open SimpleGraph Finset

variable {n : ℕ} [NeZero n]

/-- The direct product of the complete graph on three rows with the complete graph on
an `n`-element cyclic column set. -/
def directProduct (n : ℕ) : SimpleGraph (Fin 3 × ZMod n) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm.symm x y h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl x h := h.1 rfl

instance directProduct_decidable (n : ℕ) : DecidableRel (directProduct n).Adj := by
  exact fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 ≠ y.2))

/-- A neighbor can be chosen independently from the two other rows and the other columns. -/
theorem directProduct_degree (x : Fin 3 × ZMod n) :
    (directProduct n).degree x = 2 * (n - 1) := by
  have neighbors : (directProduct n).neighborFinset x =
      (univ.erase x.1) ×ˢ (univ.erase x.2) := by
    ext y
    rw [mem_neighborFinset]
    simp [directProduct, ne_comm]
  rw [← card_neighborFinset_eq_degree, neighbors]
  simp [Finset.card_erase_of_mem (Finset.mem_univ _)]

/-- The column difference of an edge, oriented by the increasing order of its rows.
The value on equal rows is irrelevant and is fixed to zero. -/
def edgeOffset (x y : Fin 3 × ZMod n) : ZMod n :=
  if x.1 = 0 ∧ y.1 = 1 then y.2 - x.2
  else if x.1 = 1 ∧ y.1 = 0 then x.2 - y.2
  else if x.1 = 1 ∧ y.1 = 2 then y.2 - x.2
  else if x.1 = 2 ∧ y.1 = 1 then x.2 - y.2
  else if x.1 = 0 ∧ y.1 = 2 then y.2 - x.2
  else if x.1 = 2 ∧ y.1 = 0 then x.2 - y.2
  else 0

theorem edgeOffset_symm (x y : Fin 3 × ZMod n) : edgeOffset x y = edgeOffset y x := by
  rcases x with ⟨x, a⟩
  rcases y with ⟨y, b⟩
  fin_cases x <;> fin_cases y <;>
    simp [edgeOffset, sub_eq_add_neg, add_comm]

theorem edgeOffset_ne_zero {x y : Fin 3 × ZMod n}
    (h : (directProduct n).Adj x y) : edgeOffset x y ≠ 0 := by
  rcases x with ⟨x, a⟩
  rcases y with ⟨y, b⟩
  rcases h with ⟨hrow, hcol⟩
  fin_cases x <;> fin_cases y
  all_goals try { exact (hrow rfl).elim }
  all_goals
    have hab : a ≠ b := by simpa using hcol
    simp [edgeOffset, sub_ne_zero, hab, hab.symm]

/-- The `d`-factor consists of the direct-product edges whose canonical offset is `d`. -/
def factorGraph (d : ZMod n) : SimpleGraph (Fin 3 × ZMod n) where
  Adj x y := (directProduct n).Adj x y ∧ edgeOffset x y = d
  symm.symm x y h := by
    exact ⟨h.1.symm, by rw [edgeOffset_symm]; exact h.2⟩
  loopless.irrefl x h := h.1.1 rfl

instance factorGraph_decidable (d : ZMod n) : DecidableRel (factorGraph d).Adj := by
  intro x y
  change Decidable ((directProduct n).Adj x y ∧ edgeOffset x y = d)
  infer_instance

@[simp] theorem factorGraph_adj (d : ZMod n) (x y : Fin 3 × ZMod n) :
    (factorGraph d).Adj x y ↔ (directProduct n).Adj x y ∧ edgeOffset x y = d := Iff.rfl

theorem factorGraph_subgraph (d : ZMod n) : factorGraph d ≤ directProduct n :=
  fun _ _ h => h.1

/-- Every direct-product edge belongs to exactly one nonzero offset factor. -/
theorem directProduct_edge_factorization {x y : Fin 3 × ZMod n}
    (h : (directProduct n).Adj x y) :
    ∃! d : ZMod n, d ≠ 0 ∧ (factorGraph d).Adj x y := by
  refine ⟨edgeOffset x y, ⟨edgeOffset_ne_zero h, ⟨h, rfl⟩⟩, ?_⟩
  intro d hd
  exact hd.2.2.symm

end K3DirectProduct
