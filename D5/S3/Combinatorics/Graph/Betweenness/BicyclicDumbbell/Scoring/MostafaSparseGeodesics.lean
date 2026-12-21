/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaSparseGeodesics
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove sparse geodesic tables agree with native shortest-walk counts. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.MostafaFastGeodesics

open SimpleGraph Finset
open scoped BigOperators

namespace MostafaSparseGeodesics

variable {V : Type*} [Fintype V] [LinearOrder V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

set_option linter.unusedSectionVars false

private abbrev Index (V : Type*) [Fintype V] := Fin (Fintype.card V)

def vertexVector (V : Type*) [Fintype V] [LinearOrder V] : Vector V (Fintype.card V) :=
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  ⟨vs.toArray, by simp [vs]⟩

private theorem vertexAt_index (v : V) :
    (vertexVector V).get (MostafaFastGeodesics.vertexIndex v) = v := by
  change ((Finset.univ : Finset V).sort (· ≤ ·)).toArray[
    (((Finset.univ : Finset V).sort (· ≤ ·)).idxOf v)]'(by
      rw [List.size_toArray]
      exact List.idxOf_lt_length_of_mem (by simp)) = v
  rw [List.getElem_toArray]
  apply List.getElem_idxOf

private theorem index_vertexAt (i : Index V) :
    MostafaFastGeodesics.vertexIndex ((vertexVector V).get i) = i := by
  apply Fin.ext
  change ((Finset.univ : Finset V).sort (· ≤ ·)).idxOf
    (((Finset.univ : Finset V).sort (· ≤ ·)).toArray[i.val]) = i.val
  rw [List.getElem_toArray]
  apply (Finset.sort_nodup _ _).idxOf_getElem

private def vertexEquiv : Index V ≃ V where
  toFun := (vertexVector V).get
  invFun := MostafaFastGeodesics.vertexIndex
  left_inv := index_vertexAt
  right_inv := vertexAt_index

/-- For each destination, store the indices of its adjacent predecessors. -/
private def predecessorsFor (vs : Vector V (Fintype.card V)) :
    Vector (List (Index V)) (Fintype.card V) :=
  let indices := List.finRange (Fintype.card V)
  Vector.ofFn fun j => indices.filter fun k => decide (G.Adj (vs.get k) (vs.get j))

def indexedPredecessors : Vector (List (Fin (Fintype.card V))) (Fintype.card V) :=
  predecessorsFor G (vertexVector V)

theorem indexedPredecessors_get (j : Fin (Fintype.card V)) :
    (indexedPredecessors G).get j = (List.finRange (Fintype.card V)).filter
      (fun k => decide (G.Adj ((vertexVector V).get k) ((vertexVector V).get j))) := by
  simp only [indexedPredecessors, predecessorsFor, Vector.get_ofFn]

private abbrev Row (n : ℕ) := Vector ℕ n

private def nextRow {n : ℕ} (adjacent : Vector (List (Fin n)) n) (row : Row n) : Row n :=
  Vector.ofFn fun j => ((adjacent.get j).map row.get).sum

private def rows {n : ℕ} (adjacent : Vector (List (Fin n)) n) (i : Fin n) :
    List (Row n) :=
  let start := Vector.ofFn fun j : Fin n => if i = j then 1 else 0
  (List.replicate n ()).scanl (fun row _ => nextRow adjacent row) start

private def count {n : ℕ} (ls : List (Row n)) (j : Fin n) (d : ℕ) : ℕ :=
  match ls[d]? with
  | none => 0
  | some row => row.get j

private def firstHit {n : ℕ} (ls : List (Row n)) (j : Fin n) : Option (ℕ × ℕ) :=
  ((List.range n).find? fun d => decide (0 < count ls j d)).map
    fun d => (d, count ls j d)

def geodesicTableFrom {n : ℕ} (adjacent : Vector (List (Fin n)) n) :
    Vector (Vector (Option (ℕ × ℕ)) n) n :=
  Vector.ofFn fun i =>
    let ls := rows adjacent i
    Vector.ofFn fun j => firstHit ls j

/-- The table uses the same vertex order as the dense evaluator. -/
def geodesicTable : MostafaFastGeodesics.Table V (Option (ℕ × ℕ)) :=
  geodesicTableFrom (indexedPredecessors G)

private theorem sum_predecessors (j : Index V) (f : Index V → ℕ) :
    (((indexedPredecessors G).get j).map f).sum =
      ∑ k : Index V, if G.Adj ((vertexVector V).get k) ((vertexVector V).get j) then f k else 0 := by
  let p := fun k : Index V => G.Adj ((vertexVector V).get k) ((vertexVector V).get j)
  have hu : (List.finRange (Fintype.card V)).toFinset = Finset.univ := by
    ext k
    simp
  rw [indexedPredecessors_get]
  change (((List.finRange (Fintype.card V)).filter (fun k => decide (p k))).map f).sum = _
  rw [← List.sum_toFinset f ((List.nodup_finRange _).filter _),
    List.toFinset_filter, hu]
  simpa only [decide_eq_true_eq] using
    (Finset.sum_filter (s := (univ : Finset (Index V))) p f)

private theorem nextRow_apply (row : Row (Fintype.card V)) (i : Index V)
    (d : ℕ) (h : ∀ k, row.get k = (G.adjMatrix ℕ ^ d) ((vertexVector V).get i) ((vertexVector V).get k))
    (j : Index V) :
    (nextRow (indexedPredecessors G) row).get j =
      (G.adjMatrix ℕ ^ (d+1)) ((vertexVector V).get i) ((vertexVector V).get j) := by
  simp only [nextRow, Vector.get_ofFn, sum_predecessors G, h, pow_succ, Matrix.mul_apply]
  rw [← (vertexEquiv (V := V)).sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  simp only [vertexEquiv, Equiv.coe_fn_mk, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

private theorem rows_apply (i j : Index V) (d : ℕ)
    (hd : d < (rows (indexedPredecessors G) i).length) :
    ((rows (indexedPredecessors G) i)[d]).get j =
      (G.adjMatrix ℕ ^ d) ((vertexVector V).get i) ((vertexVector V).get j) := by
  have hle : d ≤ Fintype.card V := by simp [rows] at hd; omega
  unfold rows at hd ⊢
  dsimp only at hd ⊢
  simp only [List.getElem_scanl, List.take_replicate, min_eq_left hle]
  clear hd hle
  induction d generalizing j with
  | zero =>
    have hh : i = j ↔ (vertexVector V).get i = (vertexVector V).get j :=
      (vertexEquiv (V := V)).injective.eq_iff.symm
    simp [Matrix.one_apply, hh]
  | succ d ih =>
    simp only [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact nextRow_apply G _ i d ih j

private theorem count_eq (i j : Index V) (d : ℕ) (hd : d < Fintype.card V) :
    count (rows (indexedPredecessors G) i) j d =
      (G.finsetWalkLength d ((vertexVector V).get i) ((vertexVector V).get j)).card := by
  have hl : d < (rows (indexedPredecessors G) i).length := by simp [rows]; omega
  simp only [count, getElem?_pos (rows (indexedPredecessors G) i) d hl, rows_apply G i j d hl,
    MostafaFastGeodesics.adjMatrix_count G]

private theorem firstHit_eq (i j : Index V) :
    firstHit (rows (indexedPredecessors G) i) j =
      (MostafaBoundedGeodesics.firstWalkLength G ((vertexVector V).get i) ((vertexVector V).get j)).map
        (fun d => (d, (G.finsetWalkLength d ((vertexVector V).get i) ((vertexVector V).get j)).card)) := by
  have hf : ((List.range (Fintype.card V)).find? fun d =>
      decide (0 < count (rows (indexedPredecessors G) i) j d)) =
      MostafaBoundedGeodesics.firstWalkLength G ((vertexVector V).get i) ((vertexVector V).get j) := by
    unfold MostafaBoundedGeodesics.firstWalkLength
    exact List.find?_congr fun d hd => by rw [count_eq G i j d (List.mem_range.mp hd)]
  unfold firstHit
  rw [hf]
  cases h : MostafaBoundedGeodesics.firstWalkLength G ((vertexVector V).get i) ((vertexVector V).get j) with
  | none => rfl
  | some d =>
    have hm : d ∈ List.range (Fintype.card V) := List.mem_of_find?_eq_some h
    simp [count_eq G i j d (List.mem_range.mp hm)]

theorem lookup_geodesicTable (s t : V) :
    MostafaFastGeodesics.lookup (geodesicTable G) s t =
      MostafaFastGeodesics.lookup (MostafaFastGeodesics.geodesicTable G) s t := by
  rw [MostafaFastGeodesics.lookup_geodesicTable]
  have h := firstHit_eq G (MostafaFastGeodesics.vertexIndex s)
    (MostafaFastGeodesics.vertexIndex t)
  rw [vertexAt_index, vertexAt_index] at h
  simpa only [MostafaFastGeodesics.lookup, geodesicTable, geodesicTableFrom, Vector.get_ofFn] using h

theorem geodesicTable_eq : geodesicTable G = MostafaFastGeodesics.geodesicTable G := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  change ((geodesicTable G).get ⟨i, hi⟩).get ⟨j, hj⟩ =
    ((MostafaFastGeodesics.geodesicTable G).get ⟨i, hi⟩).get ⟨j, hj⟩
  have h := lookup_geodesicTable G ((vertexVector V).get ⟨i, hi⟩) ((vertexVector V).get ⟨j, hj⟩)
  simpa only [MostafaFastGeodesics.lookup, index_vertexAt] using h

theorem geodesicTableFrom_eq
    (adjacent : Vector (List (Fin (Fintype.card V))) (Fintype.card V))
    (h : ∀ j, adjacent.get j = (indexedPredecessors G).get j) :
    geodesicTableFrom adjacent = MostafaFastGeodesics.geodesicTable G := by
  have he : adjacent = indexedPredecessors G := Vector.ext (fun i hi => h ⟨i, hi⟩)
  rw [he]
  exact geodesicTable_eq G

def sparseScore (x : V) : ℚ :=
  (MostafaFastGeodesics.scoreVectorFrom (geodesicTable G)).get
    (MostafaFastGeodesics.vertexIndex x)

theorem sparseScore_eq_fastScore (x : V) : sparseScore G x = MostafaFastGeodesics.fastScore G x := by
  unfold sparseScore MostafaFastGeodesics.fastScore MostafaFastGeodesics.scoreVector
  rw [geodesicTable_eq]

theorem sparseScore_eq_betweenness (x : V) :
    sparseScore G x = MostafaSpearmanGraph.betweenness G x :=
  (sparseScore_eq_fastScore G x).trans (MostafaFastGeodesics.fastScore_eq_betweenness G x)


end MostafaSparseGeodesics
