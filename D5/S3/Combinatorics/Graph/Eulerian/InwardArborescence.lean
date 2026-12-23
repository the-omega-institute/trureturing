/- GID: D5/S3/Combinatorics/Graph/Eulerian/InwardArborescence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eulerian/InwardArborescence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A principal out-Laplacian cofactor counts spanning in-arborescences. -/

import D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

-- The single-root construction is adapted from the repository's Gilman Q3.4
-- implementation at 58621a0f56c3 (PR #38723, BipartiteArborescence.lean).
/-!
# The single-root directed matrix-tree formula

The principal cofactor of a column-sum-zero out-Laplacian counts spanning trees
whose arcs lead to the chosen root. With the transposed matrix convention, a
tree edge is stored with its parent first and child second.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Eulerian.InwardArborescence

open Matrix BigOperators
open scoped Matrix

def underlying {α : Type*} (F : Finset (α × α)) : SimpleGraph α :=
  SimpleGraph.fromRel (fun i j => (i, j) ∈ F)

/-- Edges are stored as (parent, child); the original arc goes from child to parent.
Connectedness and acyclicity refer to the undirected spanning graph. -/
def Rooted {α : Type*} (r : α) (F : Finset (α × α)) : Prop :=
  (∀ edge ∈ F, edge.1 ≠ edge.2) ∧ (underlying F).IsAcyclic ∧
  (∀ v, (underlying F).Reachable v r) ∧
  (∀ i j, (i, j) ∈ F → (underlying F).dist r i < (underlying F).dist r j)

def InArborescence {α : Type*} (E : α → α → Prop) (r : α) :=
  {F : Finset (α × α) // Rooted r F ∧ ∀ edge ∈ F, E edge.2 edge.1}

noncomputable instance {α : Type*} [Fintype α] (E : α → α → Prop) (r : α) :
    Fintype (InArborescence E r) := by
  classical
  unfold InArborescence
  infer_instance

/-- The reduced column out-Laplacian counts spanning in-arborescences. -/
theorem inward_card_fin {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E] (r : Fin N)
    (L : Matrix (Fin N) (Fin N) ℚ) (hcol : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j = if E j i then -1 else 0) :
    (L.submatrix (fun i : {v : Fin N // v ≠ r} => i.val)
      (fun i : {v : Fin N // v ≠ r} => i.val)).det =
      (Fintype.card (InArborescence E r) : ℚ) := by
  classical
  let U : Finset (Fin N) := {r}
  have hU : U.card = 1 := by simp [U]
  let u : Fin (N - 1) ≃o ↥(Uᶜ) := Uᶜ.orderIsoOfFin (by simp [Finset.card_compl, hU])
  let e : Fin (N - 1) ≃ {v : Fin N // v ≠ r} :=
    u.toEquiv.trans (Equiv.subtypeEquivRight (by simp [U]))
  let IsForest (F : Finset (Fin N × Fin N)) : Prop :=
    (∀ edge ∈ F, edge.1 ≠ edge.2) ∧
    (underlying F).IsAcyclic ∧
    (∀ v, ∃! u, u ∈ U ∧ (underlying F).Reachable v u) ∧
    (∀ v, ∃! w, w ∈ U ∧ (underlying F).Reachable v w) ∧
    (∀ i j, (i, j) ∈ F → ∀ u ∈ U, (underlying F).Reachable u i →
      (underlying F).dist u i < (underlying F).dist u j)
  let Forest := {F : Finset (Fin N × Fin N) // IsForest F}
  have hforest (F : Finset (Fin N × Fin N)) : IsForest F ↔ Rooted r F := by
    constructor
    · rintro ⟨hn, ha, hr, _, hd⟩
      have hreach (v : Fin N) : (underlying F).Reachable v r := by
        obtain ⟨u, ⟨hu, hreach⟩, _⟩ := hr v
        have heq : u = r := by simpa [U] using hu
        exact heq ▸ hreach
      exact ⟨hn, ha, hreach, fun i j hij => hd i j hij r (by simp [U]) (hreach i).symm⟩
    · rintro ⟨hn, ha, hr, hd⟩
      have hreach (v : Fin N) : ∃! u, u ∈ U ∧ (underlying F).Reachable v u := by
        exact ⟨r, ⟨by simp [U], hr v⟩, fun u hu => by simpa [U] using hu.1⟩
      refine ⟨hn, ha, hreach, hreach, ?_⟩
      intro i j hij u hu _
      have heq : u = r := by simpa [U] using hu
      subst u
      exact hd i j hij
  have hnegcol (j : Fin N) : ∑ i, (-L) i j = 0 := by
    simp [hcol]
  have hN : 0 < N := r.pos
  have hparity : N + 1 + (∑ i ∈ U, i.val) + ∑ i ∈ U, i.val = (N - 1) + 2 * (1 + r.val) := by
    simp [U]
    omega
  have hsign (p : Equiv.Perm (Fin 1)) :
      ((((-1 : ℤ) ^ (N + 1 + (∑ i ∈ U, i.val) + ∑ i ∈ U, i.val)) *
        (Equiv.Perm.sign p : ℤ) : ℤ) : ℚ) = (-1 : ℚ) ^ (N - 1) := by
    have hp : p = 1 := Subsingleton.elim _ _
    rw [hp, hparity]
    norm_num [pow_add, pow_mul]
  obtain ⟨matching, _, hdet⟩ :=
    D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree.directed_all_minors_matrix_tree
      (-L) U U hU hU (by decide) hnegcol
  change ((-L).submatrix (fun i => (e i).val) (fun i => (e i).val)).det =
    ∑ F : Forest, _ at hdet
  let A : Matrix {v : Fin N // v ≠ r} {v : Fin N // v ≠ r} ℚ :=
    L.submatrix Subtype.val Subtype.val
  have hleft : ((-L).submatrix (fun i => (e i).val) (fun i => (e i).val)).det =
      (-1 : ℚ) ^ (N - 1) * A.det := by
    change (-(A.submatrix e e)).det = _
    rw [Matrix.det_neg, Fintype.card_fin, det_submatrix_equiv_self]
  rw [hleft] at hdet
  simp only [hsign, ← Finset.mul_sum] at hdet
  have hsum := mul_left_cancel₀ (pow_ne_zero (N - 1) (by norm_num : (-1 : ℚ) ≠ 0)) hdet
  change A.det = _
  rw [hsum]
  let Good (F : Forest) := ∀ edge ∈ F.val, E edge.2 edge.1
  have hweight (F : Forest) : (∏ edge ∈ F.val, (-L) edge.1 edge.2) =
      if Good F then 1 else 0 := by
    by_cases H : Good F
    · rw [ite_eq_left H]
      apply Finset.prod_eq_one
      intro edge hedge
      have hn := F.property.1 edge hedge
      simp [hoff _ _ hn, H edge hedge]
    · rw [ite_eq_right H]
      change ¬ (∀ edge ∈ F.val, E edge.2 edge.1) at H
      push Not at H
      obtain ⟨edge, hedge, hbad⟩ := H
      have hn := F.property.1 edge hedge
      exact Finset.prod_eq_zero hedge (by simp [hoff _ _ hn, hbad])
  simp_rw [hweight]
  rw [← Finset.sum_filter]
  let et : {F : Forest // Good F} ≃ InArborescence E r :=
    { toFun := fun F => ⟨F.val.val, (hforest _).mp F.val.property, F.property⟩
      invFun := fun F => ⟨⟨F.val, (hforest _).mpr F.property.1⟩, F.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (Finset.univ.filter Good).card = Fintype.card {F : Forest // Good F} :=
    Fintype.card_of_subtype _ (fun _ => by simp) |>.symm
  simp [hcard, Fintype.card_congr et]

end D5.S3.Combinatorics.Graph.Eulerian.InwardArborescence
