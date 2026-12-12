/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact projection of cyclic ladder components to surviving columns. -/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderRows

/-! Contracting the surviving rung in each occupied column preserves the
components of a circular or Möbius ladder after vertex deletion. -/

set_option autoImplicit false

namespace BipartiteLadder

variable {n : ℕ} [NeZero n]

/-- The surviving vertices in physical rail coordinates. -/
abbrev RowSurvivor (d : Finset (Vertex n)) := {v : Vertex n // v ∉ d}

/-- A column is occupied when it has at least one surviving vertex. -/
def columnOccupied (d : Finset (Vertex n)) (i : Fin n) : Prop :=
  ∃ b : Bool, (i, b) ∉ d

/-- The occupied columns after deletion. -/
abbrev OccupiedColumn (d : Finset (Vertex n)) := {i : Fin n // columnOccupied d i}

/-- Project a surviving vertex onto its occupied column. -/
def survivorColumn {d : Finset (Vertex n)} (v : RowSurvivor d) : OccupiedColumn d :=
  ⟨v.val.1, ⟨v.val.2, v.property⟩⟩

private theorem survivorColumn_surjective (d : Finset (Vertex n)) :
    Function.Surjective (survivorColumn (d := d)) := by
  rintro ⟨i, b, hb⟩
  exact ⟨⟨(i, b), hb⟩, rfl⟩

/-- The graph between surviving vertices of the physical ladder. -/
abbrev rowSurvivorGraph (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :
    SimpleGraph (RowSurvivor d) :=
  (rowGraph n twisted hn).induce {v | v ∉ d}

/-- Two distinct occupied columns are adjacent when a rail edge survives
between them. -/
def survivorColumnGraph (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :
    SimpleGraph (OccupiedColumn d) :=
  (rowSurvivorGraph twisted hn d).map survivorColumn

private theorem row_reachable_of_same_column (twisted : Bool) (hn : 2 ≤ n)
    {d : Finset (Vertex n)} (u v : RowSurvivor d) (h : survivorColumn u = survivorColumn v) :
    (rowSurvivorGraph twisted hn d).Reachable u v := by
  rcases u with ⟨⟨i, b⟩, hb⟩
  rcases v with ⟨⟨j, c⟩, hc⟩
  have hij : i = j := congrArg Subtype.val h
  subst j
  by_cases hbc : b = c
  · subst c
    exact .rfl
  · have hc' : c = !b := by cases b <;> cases c <;> simp_all
    exact SimpleGraph.Adj.reachable (G := rowSurvivorGraph twisted hn d) (Or.inl ⟨rfl, hc'⟩)

/-- Projection preserves and reflects reachability for every deletion set. -/
theorem row_reachable_iff_column_reachable (twisted : Bool) (hn : 2 ≤ n)
    {d : Finset (Vertex n)} (u v : RowSurvivor d) :
    (rowSurvivorGraph twisted hn d).Reachable u v ↔
      (survivorColumnGraph twisted hn d).Reachable (survivorColumn u) (survivorColumn v) := by
  let R := rowSurvivorGraph twisted hn d
  let C := survivorColumnGraph twisted hn d
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .rfl
    | @cons a b c hab _ ih =>
      by_cases h : survivorColumn a = survivorColumn b
      · simpa only [h] using ih
      · exact (SimpleGraph.map_adj_apply' (G := R) hab h).reachable.trans ih
  · have lift {i j : OccupiedColumn d} (w : C.Walk i j) :
        ∀ a b : RowSurvivor d, survivorColumn a = i → survivorColumn b = j →
          R.Reachable a b := by
      induction w with
      | nil =>
        intro a b ha hb
        exact row_reachable_of_same_column twisted hn a b (ha.trans hb.symm)
      | cons hij _ ih =>
        intro a b ha hb
        obtain ⟨_, x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj' survivorColumn R _ _).mp hij
        exact (row_reachable_of_same_column twisted hn a x (ha.trans hx.symm)).trans
          (hxy.reachable.trans (ih y b hy hb))
    rintro ⟨w⟩
    exact lift w u v rfl rfl

/-- Each ladder component maps to exactly one component of the graph of
occupied columns, and every column component is attained. -/
noncomputable def rowComponentEquivColumn (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) :
    (rowSurvivorGraph twisted hn d).ConnectedComponent ≃
      (survivorColumnGraph twisted hn d).ConnectedComponent := by
  let R := rowSurvivorGraph twisted hn d
  let C := survivorColumnGraph twisted hn d
  let p : R.ConnectedComponent → C.ConnectedComponent :=
    Quot.map survivorColumn (fun a b h => (row_reachable_iff_column_reachable twisted hn a b).mp h)
  apply Equiv.ofBijective p
  constructor
  · intro a b
    induction a, b using SimpleGraph.ConnectedComponent.ind₂ with
    | h u v =>
      intro h
      apply SimpleGraph.ConnectedComponent.sound
      exact (row_reachable_iff_column_reachable twisted hn u v).mpr
        (SimpleGraph.ConnectedComponent.exact h)
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h i =>
      obtain ⟨v, hv⟩ := survivorColumn_surjective d i
      exact ⟨R.connectedComponentMk v, congrArg C.connectedComponentMk hv⟩

/-- The component equivalence sends a vertex component to the component of
its occupied column. -/
@[simp] theorem rowComponentEquivColumn_mk (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : RowSurvivor d) :
    rowComponentEquivColumn twisted hn d ((rowSurvivorGraph twisted hn d).connectedComponentMk v) =
      (survivorColumnGraph twisted hn d).connectedComponentMk (survivorColumn v) :=
  rfl

/-- Connectivity, including nonemptiness, is equivalent in the two graphs. -/
theorem row_connected_iff_column_connected (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) :
    (rowSurvivorGraph twisted hn d).Connected ↔ (survivorColumnGraph twisted hn d).Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨hp, ⟨v⟩⟩
    refine ⟨?_, ⟨survivorColumn v⟩⟩
    intro i j
    obtain ⟨a, rfl⟩ := survivorColumn_surjective d i
    obtain ⟨b, rfl⟩ := survivorColumn_surjective d j
    exact (row_reachable_iff_column_reachable twisted hn a b).mp (hp a b)
  · rintro ⟨hp, ⟨i⟩⟩
    obtain ⟨v, _⟩ := survivorColumn_surjective d i
    exact ⟨fun a b => (row_reachable_iff_column_reachable twisted hn a b).mpr
      (hp (survivorColumn a) (survivorColumn b)), ⟨v⟩⟩

end BipartiteLadder
