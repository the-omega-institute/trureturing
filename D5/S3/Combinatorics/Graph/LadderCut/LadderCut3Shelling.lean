/- GID: D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The pure three-cut complexes of circular and Möbius ladders admit shellings. -/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderRows
import D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Order

/-!
# Shelling the circular and Möbius ladder three-cut complexes

The facets are the complements of triples inducing disconnected subgraphs,
as in Agarwal, Basak, Dubey and Ghosh, *The k-cut complexes of circular and
Möbius ladders*, arXiv:2612.16996v1. Question 9.3 asks for shellability.
This module treats the case k = 3 for the circular and Möbius seams at every
n ≥ 5. See <https://arxiv.org/html/2612.16996v1#S9.Thmtheorem3> and
<https://github.com/the-omega-institute/trureturing/issues/43649>.

The vertex order runs along one physical row and back along the other.
The neighborhood of the first vertex forms the exceptional last triple.
Its seam neighbor is promoted within the block of the second vertex.
-/

set_option autoImplicit false

noncomputable section

namespace PreAbstractSimplicialComplex

/-- A nonempty finite pure shelling of rank r enumerates all facets, each with r vertices.
For every earlier facet, the intersection with the current facet is contained in a ridge
shared with some facet preceding the current one. -/
def IsPureShellableOfRank {V : Type*} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (r : ℕ) : Prop :=
  ∃ (length : ℕ) (facets : Fin length ≃ {F : Finset V // Maximal (· ∈ K.faces) F}),
    0 < length ∧ (∀ i, (facets i).val.card = r) ∧
      ∀ ⦃i j : Fin length⦄, i < j →
        ∃ l < j, ∃ w ∈ (facets j).val \ (facets i).val,
          (facets j).val \ (facets l).val = {w}

end PreAbstractSimplicialComplex

namespace BipartiteLadder

/-- The nonempty faces of the paper's three-cut complex. -/
def cut3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : PreAbstractSimplicialComplex V where
  faces := {F | F.Nonempty ∧ ∃ T : Finset V,
    T.card = 3 ∧ ¬ (G.induce (↑T : Set V)).Connected ∧ F ⊆ Tᶜ}
  isRelLowerSet_faces := by
    rintro F ⟨hF, T, hT, hDisconnected, hSub⟩
    exact ⟨hF, fun _ hSubset hNonempty => ⟨hNonempty, T, hT, hDisconnected, hSubset.trans hSub⟩⟩

/-- The paper's three-cut complex on the physical rows, with the seam
preserving rows for `false` and swapping them for `true`. -/
def sourceCut3 (n : ℕ) (hn : 5 ≤ n) (twisted : Bool) : PreAbstractSimplicialComplex (Vertex n) :=
  letI : NeZero n := ⟨by omega⟩
  cut3 (rowGraph n twisted (by omega))

end BipartiteLadder

/-! ## Adjacency and the vertex order -/

namespace LadderRowFacts

open BipartiteLadder

variable {n : ℕ} [NeZero n]

private abbrev rows (hn : 5 ≤ n) (twisted : Bool) : SimpleGraph (Vertex n) :=
  rowGraph n twisted (by omega)

private def rung (v : Vertex n) : Vertex n := (v.1, !v.2)

/-- The row used by the forward edge out of column `i`. -/
private def railRow (twisted : Bool) (i : Fin n) (b : Bool) : Bool :=
  if i.val + 1 = n ∧ twisted = true then !b else b

private def railNext (twisted : Bool) (v : Vertex n) : Vertex n :=
  (next v.1, railRow twisted v.1 v.2)

private def railPrev (twisted : Bool) (v : Vertex n) : Vertex n :=
  (prev v.1, railRow twisted (prev v.1) v.2)

omit [NeZero n] in
private theorem railRow_involution (twisted : Bool) (i : Fin n) (b : Bool) :
    railRow twisted i (railRow twisted i b) = b := by
  by_cases h : i.val + 1 = n ∧ twisted = true <;> simp [railRow, h]

private theorem railPrev_railNext (twisted : Bool) (v : Vertex n) :
    railPrev twisted (railNext twisted v) = v := by
  have h : prev (next v.1) = v.1 := by simp [prev, next]
  refine Prod.ext h ?_
  change railRow twisted (prev (next v.1)) (railRow twisted v.1 v.2) = v.2
  rw [h, railRow_involution]

private theorem railNext_railPrev (twisted : Bool) (v : Vertex n) :
    railNext twisted (railPrev twisted v) = v := by
  refine Prod.ext (next_prev v.1) ?_
  exact railRow_involution twisted (prev v.1) v.2

/-- The adjacency of `rowGraph` in its physical indexing. -/
private theorem adj_iff (hn : 5 ≤ n) (twisted : Bool) {u v : Vertex n} :
    (rows hn twisted).Adj u v ↔
      v = rung u ∨ v = railNext twisted u ∨ v = railPrev twisted u := by
  have hback : u = railNext twisted v ↔ v = railPrev twisted u := by
    constructor
    · intro h
      rw [h, railPrev_railNext]
    · intro h
      rw [h, railNext_railPrev]
  rw [← hback]
  rcases u with ⟨i, b⟩
  rcases v with ⟨j, c⟩
  change ((j = i ∧ c = !b) ∨ (j = next i ∧ c = railRow twisted i b) ∨
    (i = next j ∧ b = railRow twisted j c)) ↔ _
  simp only [rung, railNext, Prod.mk.injEq]

private theorem adj_rung (hn : 5 ≤ n) (twisted : Bool) (v : Vertex n) :
    (rows hn twisted).Adj v (rung v) :=
  (adj_iff hn twisted).mpr (Or.inl rfl)

private theorem adj_railNext (hn : 5 ≤ n) (twisted : Bool) (v : Vertex n) :
    (rows hn twisted).Adj v (railNext twisted v) :=
  (adj_iff hn twisted).mpr (Or.inr (Or.inl rfl))

private theorem adj_railPrev (hn : 5 ≤ n) (twisted : Bool) (v : Vertex n) :
    (rows hn twisted).Adj v (railPrev twisted v) :=
  (adj_iff hn twisted).mpr (Or.inr (Or.inr rfl))

private theorem neighborFinset_eq (hn : 5 ≤ n) (twisted : Bool) (v : Vertex n)
    [Fintype ((rows hn twisted).neighborSet v)] :
    (rows hn twisted).neighborFinset v = {rung v, railNext twisted v, railPrev twisted v} := by
  apply Finset.ext
  intro w
  simpa only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] using
    (adj_iff hn twisted (u := v) (v := w))

private theorem degree_eq_three (hn : 5 ≤ n) (twisted : Bool) (v : Vertex n)
    [Fintype ((rows hn twisted).neighborSet v)] : (rows hn twisted).degree v = 3 := by
  have h₂ : 2 ≤ n := by omega
  have h₃ : 3 ≤ n := by omega
  have hr : rung v ∉ ({railNext twisted v, railPrev twisted v} : Finset (Vertex n)) := by
    simp [rung, railNext, railPrev, (next_ne h₂ v.1).symm, (prev_ne h₂ v.1).symm]
  have hf : railNext twisted v ∉ ({railPrev twisted v} : Finset (Vertex n)) := by
    simp [railNext, railPrev, (prev_ne_next h₃ v.1).symm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq,
    Finset.card_insert_of_notMem hr, Finset.card_insert_of_notMem hf, Finset.card_singleton]

private theorem columns_of_adj (hn : 5 ≤ n) (twisted : Bool) {u v : Vertex n}
    (h : (rows hn twisted).Adj u v) : v.1 = u.1 ∨ v.1 = next u.1 ∨ v.1 = prev u.1 := by
  rcases (adj_iff hn twisted).mp h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Equal or consecutive columns in the cyclic column order. -/
private def columnsClose (i j : Fin n) : Prop :=
  j.val = i.val ∨ j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
    (j.val = 0 ∧ i.val + 1 = n) ∨ (i.val = 0 ∧ j.val + 1 = n)

private theorem columnsClose_of_adj (hn : 5 ≤ n) (twisted : Bool) {u v : Vertex n}
    (h : (rows hn twisted).Adj u v) : columnsClose u.1 v.1 := by
  rcases columns_of_adj hn twisted h with hcol | hcol | hcol
  · rw [hcol]
    exact Or.inl rfl
  · rw [hcol]
    rcases next_index u.1 with hstep | hwrap
    · exact Or.inr (Or.inl hstep)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hwrap)))
  · rw [hcol]
    rcases prev_index u.1 with hstep | hwrap
    · exact Or.inr (Or.inr (Or.inl hstep.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hwrap)))

private theorem rails_columns_not_close (hn : 5 ≤ n) (i : Fin n) :
    ¬ columnsClose (prev i) (next i) := by
  intro h
  have hi := i.isLt
  have hp := (prev i).isLt
  have hf := (next i).isLt
  simp only [columnsClose] at h
  rcases prev_index i with hprev | ⟨hi₀, hprev⟩ <;>
    rcases next_index i with hnext | ⟨hf₀, hnext⟩ <;> omega

private theorem neighbors_same_column_eq (hn : 5 ≤ n) (twisted : Bool) {u x y : Vertex n}
    (hx : (rows hn twisted).Adj u x) (hy : (rows hn twisted).Adj u y)
    (hcol : x.1 = y.1) : x = y := by
  have h₂ : 2 ≤ n := by omega
  have h₃ : 3 ≤ n := by omega
  have hp := prev_ne h₂ u.1
  have hf := next_ne h₂ u.1
  have hpf := prev_ne_next h₃ u.1
  rcases (adj_iff hn twisted).mp hx with rfl | rfl | rfl <;>
    rcases (adj_iff hn twisted).mp hy with rfl | rfl | rfl
  all_goals
    first
    | rfl
    | exfalso
      simp only [rung, railNext, railPrev, hp, hp.symm, hf, hf.symm, hpf, hpf.symm] at hcol

omit [NeZero n] in
private theorem rung_ne (v : Vertex n) : rung v ≠ v := by
  rcases v with ⟨i, b⟩
  cases b <;> simp [rung]

private theorem neighbors_not_adj (hn : 5 ≤ n) (twisted : Bool) {u x y : Vertex n}
    (hx : (rows hn twisted).Adj u x) (hy : (rows hn twisted).Adj u y) :
    ¬ (rows hn twisted).Adj x y := by
  intro hxy
  by_cases hxr : x = rung u
  · subst x
    exact rung_ne u (neighbors_same_column_eq hn twisted hxy.symm hy.symm rfl)
  by_cases hyr : y = rung u
  · subst y
    exact rung_ne u (neighbors_same_column_eq hn twisted hxy hx.symm rfl)
  rcases ((adj_iff hn twisted).mp hx).resolve_left hxr with rfl | rfl <;>
    rcases ((adj_iff hn twisted).mp hy).resolve_left hyr with rfl | rfl
  · exact (rows hn twisted).loopless.irrefl _ hxy
  · exact rails_columns_not_close hn u.1 (columnsClose_of_adj hn twisted hxy.symm)
  · exact rails_columns_not_close hn u.1 (columnsClose_of_adj hn twisted hxy)
  · exact (rows hn twisted).loopless.irrefl _ hxy

/-- The center is uniquely determined even by inclusion of its neighborhood. -/
private theorem eq_of_neighborSet_subset (hn : 5 ≤ n) (twisted : Bool) {u v : Vertex n}
    (h : (rows hn twisted).neighborSet u ⊆ (rows hn twisted).neighborSet v) : u = v := by
  have transfer {w : Vertex n} (hw : (rows hn twisted).Adj u w) :
      (rows hn twisted).Adj v w := h (show w ∈ (rows hn twisted).neighborSet u from hw)
  have hr := transfer (adj_rung hn twisted u)
  have hc : v.1 = u.1 := by
    rcases columns_of_adj hn twisted hr.symm with hc | hc | hc
    · exact hc
    · have hclose : columnsClose (prev u.1) v.1 :=
        columnsClose_of_adj hn twisted (transfer (adj_railPrev hn twisted u)).symm
      rw [hc] at hclose
      exact (rails_columns_not_close hn u.1 hclose).elim
    · have hclose : columnsClose v.1 (next u.1) :=
        columnsClose_of_adj hn twisted (transfer (adj_railNext hn twisted u))
      rw [hc] at hclose
      exact (rails_columns_not_close hn u.1 hclose).elim
  exact neighbors_same_column_eq hn twisted (adj_rung hn twisted u).symm hr.symm hc.symm

/-- Row `false` in increasing column order, then row `true` in decreasing column order. -/
private def snakeRank (v : Vertex n) : ℕ :=
  if v.2 then 2 * n - 1 - v.1.val else v.1.val

omit [NeZero n] in
private theorem snakeRank_lt (v : Vertex n) : snakeRank v < 2 * n := by
  rcases v with ⟨i, b⟩
  have hi := i.isLt
  cases b
  · change i.val < 2 * n
    omega
  · change 2 * n - 1 - i.val < 2 * n
    omega

omit [NeZero n] in
omit [NeZero n] in
private theorem snakeRank_injective : Function.Injective (snakeRank (n := n)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c
  · exact Prod.ext (Fin.ext h) rfl
  · change i.val = 2 * n - 1 - j.val at h
    omega
  · change 2 * n - 1 - i.val = j.val at h
    omega
  · change 2 * n - 1 - i.val = 2 * n - 1 - j.val at h
    have hcol : i.val = j.val := by omega
    exact Prod.ext (Fin.ext hcol) rfl

/-- A linear order for local use with `letI := snakeOrder (n := n)`. -/
@[instance_reducible] private def snakeOrder : LinearOrder (Vertex n) :=
  LinearOrder.lift' snakeRank snakeRank_injective

private def snakeVertex (k : Fin (2 * n)) : Vertex n :=
  if h : k.val < n then (⟨k.val, h⟩, false)
  else (⟨2 * n - 1 - k.val, by
    have hk := k.isLt
    omega⟩, true)

omit [NeZero n] in
private theorem snakeRank_snakeVertex (k : Fin (2 * n)) : snakeRank (snakeVertex k) = k.val := by
  have hk := k.isLt
  by_cases h : k.val < n
  · simp [snakeVertex, h, snakeRank]
  · simp [snakeVertex, h, snakeRank]
    omega

private theorem railNext_eq_of_consecutive (twisted : Bool) (b : Bool) {i j : Fin n}
    (hij : j.val = i.val + 1) : railNext twisted (i, b) = (j, b) := by
  have hj := j.isLt
  have hwrap : i.val + 1 ≠ n := by omega
  refine Prod.ext (Fin.ext ?_) ?_
  · change (next i).val = j.val
    rcases next_index i with hstep | ⟨_, hend⟩
    · exact hstep.trans hij.symm
    · exact (hwrap hend).elim
  · change railRow twisted i b = b
    simp [railRow, hwrap]

private theorem adj_rail_step (hn : 5 ≤ n) (twisted : Bool) (b : Bool) {i j : Fin n}
    (hij : j.val = i.val + 1) : (rows hn twisted).Adj (i, b) (j, b) :=
  (adj_iff hn twisted).mpr (Or.inr (Or.inl (railNext_eq_of_consecutive twisted b hij).symm))

private theorem adj_of_snakeRank_succ (hn : 5 ≤ n) (twisted : Bool) {u v : Vertex n}
    (h : snakeRank u + 1 = snakeRank v) : (rows hn twisted).Adj u v := by
  rcases u with ⟨i, b⟩
  rcases v with ⟨j, c⟩
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c
  · exact adj_rail_step hn twisted false h.symm
  · change i.val + 1 = 2 * n - 1 - j.val at h
    have he : j = i := Fin.ext (by omega)
    subst j
    exact adj_rung hn twisted (i, false)
  · change 2 * n - 1 - i.val + 1 = j.val at h
    omega
  · change 2 * n - 1 - i.val + 1 = 2 * n - 1 - j.val at h
    exact (adj_rail_step hn twisted true (show i.val = j.val + 1 by omega)).symm

private def a0 (hn : 5 ≤ n) : Vertex n := (⟨0, by omega⟩, false)
private def a1 (hn : 5 ≤ n) : Vertex n := (⟨1, by omega⟩, false)
private def a2 (hn : 5 ≤ n) : Vertex n := (⟨2, by omega⟩, false)
private def b0 (hn : 5 ≤ n) : Vertex n := rung (a0 hn)
private def b1 (hn : 5 ≤ n) : Vertex n := rung (a1 hn)

omit [NeZero n] in
@[simp] private theorem snakeRank_a0 (hn : 5 ≤ n) : snakeRank (a0 hn) = 0 := rfl
omit [NeZero n] in
@[simp] private theorem snakeRank_a1 (hn : 5 ≤ n) : snakeRank (a1 hn) = 1 := rfl
omit [NeZero n] in
@[simp] private theorem snakeRank_a2 (hn : 5 ≤ n) : snakeRank (a2 hn) = 2 := rfl

private theorem exists_predecessor_neighbor (hn : 5 ≤ n) (twisted : Bool) {v : Vertex n}
    (hv : v ≠ a0 hn) :
    ∃ u : Vertex n, snakeRank u + 1 = snakeRank v ∧ (rows hn twisted).Adj u v := by
  have hpos : 0 < snakeRank v := by
    refine Nat.pos_of_ne_zero fun h => hv (snakeRank_injective ?_)
    exact h.trans (snakeRank_a0 hn).symm
  have hlt := snakeRank_lt v
  let k : Fin (2 * n) := ⟨snakeRank v - 1, by omega⟩
  have hstep : snakeRank (snakeVertex k) + 1 = snakeRank v := by
    rw [snakeRank_snakeVertex]
    change snakeRank v - 1 + 1 = snakeRank v
    omega
  exact ⟨snakeVertex k, hstep, adj_of_snakeRank_succ hn twisted hstep⟩

/-- The seam neighbor of `a0`. -/
private def q (hn : 5 ≤ n) (twisted : Bool) : Vertex n := railPrev twisted (a0 hn)

private theorem q_column (hn : 5 ≤ n) (twisted : Bool) : (q hn twisted).1.val + 1 = n := by
  rcases prev_index (a0 hn).1 with h | ⟨_, h⟩
  · change (prev (a0 hn).1).val + 1 = 0 at h
    omega
  · exact h

private theorem q_eq (hn : 5 ≤ n) (twisted : Bool) :
    q hn twisted = (⟨n - 1, by omega⟩, twisted) := by
  have hcol := q_column hn twisted
  refine Prod.ext (Fin.ext ?_) ?_
  · change (q hn twisted).1.val = n - 1
    omega
  · change railRow twisted (prev (a0 hn).1) false = twisted
    change (prev (a0 hn).1).val + 1 = n at hcol
    cases twisted <;> simp [railRow, hcol]

private theorem railNext_a0 (hn : 5 ≤ n) (twisted : Bool) :
    railNext twisted (a0 hn) = a1 hn :=
  railNext_eq_of_consecutive twisted false (i := (a0 hn).1) (j := (a1 hn).1) rfl

private theorem a0_neighborFinset (hn : 5 ≤ n) (twisted : Bool)
    [Fintype ((rows hn twisted).neighborSet (a0 hn))] :
    (rows hn twisted).neighborFinset (a0 hn) = {a1 hn, b0 hn, q hn twisted} := by
  rw [neighborFinset_eq, railNext_a0]
  change ({b0 hn, a1 hn, q hn twisted} : Finset (Vertex n)) = {a1 hn, b0 hn, q hn twisted}
  exact Finset.insert_comm _ _ _

private theorem a1_lt_q (hn : 5 ≤ n) (twisted : Bool) :
    snakeRank (a1 hn) < snakeRank (q hn twisted) := by
  cases twisted <;> simp [q_eq, snakeRank, a1] <;> omega

private theorem later_adj_a1_iff (hn : 5 ≤ n) (twisted : Bool) {v : Vertex n} :
    (snakeRank (a1 hn) < snakeRank v ∧ (rows hn twisted).Adj (a1 hn) v) ↔
      v = a2 hn ∨ v = b1 hn := by
  have hnext : railNext twisted (a1 hn) = a2 hn :=
    railNext_eq_of_consecutive twisted false (i := (a1 hn).1) (j := (a2 hn).1) rfl
  have hprev : railPrev twisted (a1 hn) = a0 hn := by
    rw [← railNext_a0 hn twisted, railPrev_railNext]
  rw [adj_iff hn twisted, hnext, hprev]
  change (snakeRank (a1 hn) < snakeRank v ∧ (v = b1 hn ∨ v = a2 hn ∨ v = a0 hn)) ↔ _
  constructor
  · rintro ⟨hlt, rfl | rfl | rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
    · simp at hlt
  · rintro (rfl | rfl)
    · exact ⟨by simp, Or.inr (Or.inl rfl)⟩
    · refine ⟨?_, Or.inl rfl⟩
      change 1 < 2 * n - 1 - 1
      omega

private theorem q_not_adj_later_neighbors (hn : 5 ≤ n) (twisted : Bool) {v : Vertex n}
    (hlt : snakeRank (a1 hn) < snakeRank v) (hv : (rows hn twisted).Adj (a1 hn) v) :
    ¬ (rows hn twisted).Adj (q hn twisted) v := by
  have hq := q_column hn twisted
  have hcol : 1 ≤ v.1.val ∧ v.1.val ≤ 2 := by
    rcases (later_adj_a1_iff hn twisted).mp ⟨hlt, hv⟩ with rfl | rfl
    · change 1 ≤ 2 ∧ 2 ≤ 2
      omega
    · change 1 ≤ 1 ∧ 1 ≤ 2
      omega
  intro h
  have hc := columnsClose_of_adj hn twisted h
  simp only [columnsClose] at hc
  omega

end LadderRowFacts

namespace BipartiteLadder

open LadderCut3Order LadderRowFacts

section Complex

variable {V : Type*}

/-- Facets are maximal nonempty faces ordered by inclusion. -/
private abbrev Facet (K : PreAbstractSimplicialComplex V) :=
  {F : Finset V // Maximal (fun s => s ∈ K.faces) F}

/-- The paper's generating complements are precisely the facets whenever the
ambient vertex set has more than three vertices. -/
private theorem maximal_cut3_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hV : 3 < Fintype.card V) (F : Finset V) :
    Maximal (fun s => s ∈ (cut3 G).faces) F ↔
      ∃ T : Finset V, T.card = 3 ∧ ¬ (G.induce (↑T : Set V)).Connected ∧ F = Tᶜ := by
  have cardComplement {T : Finset V} (hT : T.card = 3) :
      (Tᶜ).card = Fintype.card V - 3 := by rw [Finset.card_compl, hT]
  have complementFace {T : Finset V} (hT : T.card = 3)
      (hDisconnected : ¬ (G.induce (↑T : Set V)).Connected) : Tᶜ ∈ (cut3 G).faces := by
    refine ⟨Finset.card_pos.mp ?_, T, hT, hDisconnected, Finset.Subset.rfl⟩
    rw [cardComplement hT]
    omega
  constructor
  · intro hF
    obtain ⟨_, T, hT, hDisconnected, hSub⟩ := hF.1
    have hBack : Tᶜ ⊆ F := hF.2 (complementFace hT hDisconnected) hSub
    exact ⟨T, hT, hDisconnected, Finset.Subset.antisymm hSub hBack⟩
  · rintro ⟨T, hT, hDisconnected, rfl⟩
    refine ⟨complementFace hT hDisconnected, ?_⟩
    intro S hS hSub
    obtain ⟨_, U, hU, _, hSU⟩ := hS
    have hCard : S.card ≤ (Tᶜ).card := calc
      S.card ≤ (Uᶜ).card := Finset.card_le_card hSU
      _ = (Tᶜ).card := (cardComplement hU).trans (cardComplement hT).symm
    have hEq : Tᶜ = S := Finset.eq_of_subset_of_card_le hSub hCard
    exact le_of_eq hEq.symm

private def complementFacetEquiv [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 3 < Fintype.card V) : DisconnectedTriple G ≃ Facet (cut3 G) where
  toFun T := ⟨T.valᶜ, (maximal_cut3_iff G hV _).mpr ⟨T.val, T.property.1, T.property.2, rfl⟩⟩
  invFun F := ⟨F.valᶜ, by
    obtain ⟨T, hT, hDisconnected, hEq⟩ := (maximal_cut3_iff G hV F.val).mp F.property
    have hComplement : F.valᶜ = T := by rw [hEq, compl_compl]
    rw [hComplement]
    exact ⟨hT, hDisconnected⟩⟩
  left_inv T := Subtype.ext (compl_compl T.val)
  right_inv F := Subtype.ext (compl_compl F.val)

end Complex

section Ladder

variable {n : ℕ}

private def exceptional [NeZero n] (hn : 5 ≤ n) (twisted : Bool) : Finset (Vertex n) :=
  {a1 hn, b0 hn, q hn twisted}

private theorem rowLocalFacts [NeZero n] (hn : 5 ≤ n) (twisted : Bool) :
    @LocalFacts (Vertex n) (snakeOrder (n := n)) (rows hn twisted)
      (a0 hn) (a1 hn) (q hn twisted) (exceptional hn twisted) := by
  let : Fintype ((rows hn twisted).neighborSet (a0 hn)) := Fintype.ofFinite _
  have hE : exceptional hn twisted = (rows hn twisted).neighborFinset (a0 hn) :=
    (a0_neighborFinset hn twisted).symm
  have hMem (x : Vertex n) : x ∈ exceptional hn twisted ↔ (rows hn twisted).Adj (a0 hn) x := by
    simp only [hE, SimpleGraph.mem_neighborFinset]
  have hRank : snakeRank (a1 hn) < snakeRank (q hn twisted) := a1_lt_q hn twisted
  let : LinearOrder (Vertex n) := snakeOrder (n := n)
  refine
    { exceptional_card := ?_
      exceptional_neighbors := hMem
      exceptional_independent := ?_
      exceptional_least := ?_
      promoted_mem := by simp [exceptional]
      promoted_ne_block := fun h => hRank.ne (congrArg (snakeRank (n := n)) h.symm)
      promoted_misses := ?_
      neighbors_cover := ?_
      earlier_neighbor := ?_
      unique_full_neighbor := ?_ }
  · rw [hE, SimpleGraph.card_neighborFinset_eq_degree]
    exact degree_eq_three hn twisted (a0 hn)
  · intro x y hx hy
    exact neighbors_not_adj hn twisted ((hMem x).mp hx) ((hMem y).mp hy)
  · refine ⟨?_, ?_⟩
    · change a1 hn ∈ exceptional hn twisted
      simp [exceptional]
    · intro x hx
      change x ∈ exceptional hn twisted at hx
      change snakeRank (a1 hn) ≤ snakeRank x
      simp only [exceptional, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact le_rfl
      · change 1 ≤ 2 * n - 1
        omega
      · exact hRank.le
  · intro x hx hAdj
    change snakeRank (a1 hn) < snakeRank x at hx
    exact q_not_adj_later_neighbors hn twisted hx hAdj
  · intro u
    let : Fintype ((rows hn twisted).neighborSet u) := Fintype.ofFinite _
    refine ⟨(rows hn twisted).neighborFinset u, ?_, ?_⟩
    · rw [SimpleGraph.card_neighborFinset_eq_degree, degree_eq_three hn twisted u]
    · intro x hx
      simpa only [SimpleGraph.mem_neighborFinset] using hx
  · intro u hu
    obtain ⟨x, hStep, hAdj⟩ := exists_predecessor_neighbor hn twisted hu
    refine ⟨x, ?_, hAdj.symm⟩
    change snakeRank x < snakeRank u
    omega
  · intro u hu
    symm
    apply eq_of_neighborSet_subset hn twisted
    intro x hx
    exact hu x ((hMem x).mpr hx)

private theorem card_vertex (n : ℕ) : Fintype.card (Vertex n) = 2 * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm n 2]

/-- Every facet has the cardinality of a complement of three vertices. -/
private theorem sourceCut3_facet_card (n : ℕ) (hn : 5 ≤ n) (twisted : Bool)
    (F : Facet (sourceCut3 n hn twisted)) : F.val.card = 2 * n - 3 := by
  let : NeZero n := ⟨by omega⟩
  have hV : 3 < Fintype.card (Vertex n) := by rw [card_vertex]; omega
  obtain ⟨T, hT, _, hEq⟩ := (maximal_cut3_iff (rows hn twisted) hV F.val).mp F.property
  rw [hEq, Finset.card_compl, hT, card_vertex]

/-- Question 9.3 for k = 3 and either seam. Every facet has 2n - 3 vertices. -/
theorem sourceCut3_shellable (n : ℕ) (hn : 5 ≤ n) (twisted : Bool) :
    (sourceCut3 n hn twisted).IsPureShellableOfRank (2 * n - 3) := by
  let : NeZero n := ⟨by omega⟩
  let : DecidableEq (Vertex n) := inferInstance
  let : LinearOrder (Vertex n) := snakeOrder (n := n)
  have hV : 3 < Fintype.card (Vertex n) := by rw [card_vertex]; omega
  obtain ⟨length, triples, hLength, hRidge⟩ :=
    exists_ordered_disconnected_triples (rowLocalFacts hn twisted)
  refine ⟨length, triples.trans (complementFacetEquiv (rows hn twisted) hV),
    hLength, fun i => sourceCut3_facet_card n hn twisted _, ?_⟩
  intro i j hij
  obtain ⟨l, hlj, w, hw, hDifference⟩ := hRidge hij
  -- Transfer the ridge through the complement bijection by membership.
  refine ⟨l, hlj, w, ?_, ?_⟩
  · change w ∈ (triples j).valᶜ \ (triples i).valᶜ
    simpa only [Finset.mem_sdiff, Finset.mem_compl] using hw
  · change (triples j).valᶜ \ (triples l).valᶜ = {w}
    ext z
    simpa only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton] using
      Finset.ext_iff.mp hDifference z

end Ladder

end BipartiteLadder

end
