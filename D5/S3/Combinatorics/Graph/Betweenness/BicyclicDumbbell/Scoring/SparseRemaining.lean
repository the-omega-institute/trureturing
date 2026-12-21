/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/SparseRemaining
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transfer finite score checks through sparse geodesic tables. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaRemaining
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.MostafaSparseGeodesics
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.ResidualCount3
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.ResidualCount5

open SimpleGraph Finset MostafaPerfectReversal MostafaSubdivision MostafaFastGeodesics

namespace MostafaLeaf

def checkWithTable {k : ℕ} (c : Code k (k+1))
    (a : Table c.Vertex (Option (ℕ × ℕ))) : Bool :=
  if cheapGuard c ∧ shapeGuard c then
    letI := codeOrder c
    let scores := scoreVectorFrom a
    let b := fun v => scores.get (vertexIndex v)
    let n := Fintype.card c.Vertex
    let d := fun v => c.graph.degree v
    !(decide (∀ s t : c.Vertex, (lookup a s t).isSome = true) &&
      decide (Residual n (univ.filter (fun v => d v = 1)).card
        (univ.filter (fun v => 3 ≤ d v)).card
        (univ.filter (fun v => 4 ≤ d v)).card
        (univ.filter (fun v => d v = 2 ∧ b v = 0)).card)) ||
    decide (4 * discordant d b < (n - 6) * concordant d b)
  else true

theorem checkWithTable_dense {k : ℕ} (c : Code k (k+1)) :
    checkWithTable c (letI := codeOrder c; MostafaFastGeodesics.geodesicTable c.graph) =
      fastCheckCode c := rfl

def sparseCheckCode {k : ℕ} (c : Code k (k+1)) : Bool :=
  checkWithTable c (letI := codeOrder c; MostafaSparseGeodesics.geodesicTable c.graph)

theorem sparseCheckCode_eq {k : ℕ} (c : Code k (k+1)) :
    sparseCheckCode c = fastCheckCode c := by
  let := codeOrder c
  exact (congrArg (checkWithTable c) (MostafaSparseGeodesics.geodesicTable_eq c.graph)).trans
    (checkWithTable_dense c)

theorem fastCheckCode_of_staged {k : ℕ} (c : Code k (k+1))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (table : Table c.Vertex (Option (ℕ × ℕ)))
    (ha : letI := codeOrder c; adj = MostafaSparseGeodesics.indexedPredecessors c.graph)
    (ht : MostafaSparseGeodesics.geodesicTableFrom adj = table)
    (hc : checkWithTable c table = true) : fastCheckCode c = true := by
  rw [← checkWithTable_dense]
  let := codeOrder c
  have hd := MostafaSparseGeodesics.geodesicTableFrom_eq c.graph adj
    (fun j => congrArg (fun v => v.get j) ha)
  rwa [← hd, ht]

def remainingCodes (k : ℕ) : List (Code k (k+1)) :=
  if k = 3 then (residualCoreCover k).tail else residualCoreCover k

def sparseRemainingCoreCheck : Bool :=
  ((remainingCodes 3).all sparseCheckCode &&
   (remainingCodes 4).all sparseCheckCode &&
   (remainingCodes 5).all sparseCheckCode &&
   (remainingCodes 6).all sparseCheckCode)

theorem all_sparse_eq {k : ℕ} (xs : List (Code k (k+1))) :
    xs.all sparseCheckCode = xs.all fastCheckCode :=
  congrArg xs.all (funext sparseCheckCode_eq)

theorem sparseRemainingCoreCheck_eq : sparseRemainingCoreCheck = remainingCoreCheck := by
  simp only [sparseRemainingCoreCheck, all_sparse_eq]
  rfl

theorem sparseRemainingCoreCheck_iff :
    sparseRemainingCoreCheck = true ↔ ∀ k (c : Code k (k+1)), Candidate c →
      4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  rw [sparseRemainingCoreCheck_eq, remainingCoreCheck_iff]

open private serial serial_injective from D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.SampleTransfer

def residualSlice (k start count : ℕ) : List (Code k (k+1)) :=
  ((remainingCodes k).drop start).take count

def residualShard (k start count : ℕ) : Prop :=
  (residualSlice k start count).all fastCheckCode = true

theorem residualShard_of_serial {k start count : ℕ} {xs : List (Code k (k+1))}
    (he : (residualSlice k start count).map serial = xs.map serial)
    (hc : xs.all fastCheckCode = true) : residualShard k start count := by
  unfold residualShard
  rw [(List.map_injective_iff.mpr serial_injective he)]
  exact hc

theorem residualShard_append {k start m n : ℕ}
    (hm : residualShard k start m) (hn : residualShard k (start+m) n) :
    residualShard k start (m+n) := by
  let xs := (remainingCodes k).drop start
  have he : xs.take (m+n) = xs.take m ++ (xs.drop m).take n := by
    calc
      _ = ((xs.take (m+n)).take m) ++ ((xs.take (m+n)).drop m) :=
        (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_add_right m n), ← List.take_drop]
  change (xs.take (m+n)).all fastCheckCode = true
  rw [he, List.all_append, List.drop_drop]
  simpa only [Bool.and_eq_true, residualShard, residualSlice, xs] using And.intro hm hn

theorem residualAll_of_shard {k n : ℕ} (hl : (remainingCodes k).length ≤ n)
    (h : residualShard k 0 n) : (remainingCodes k).all fastCheckCode = true := by
  simpa only [residualShard, residualSlice, List.drop_zero, List.take_of_length_le hl] using h

theorem remainingCoreCheck_of_shards {a b c d : ℕ}
    (h3 : (remainingCodes 3).length ≤ a) (h4 : (remainingCodes 4).length ≤ b)
    (h5 : (remainingCodes 5).length ≤ c) (h6 : (remainingCodes 6).length ≤ d)
    (s3 : residualShard 3 0 a) (s4 : residualShard 4 0 b)
    (s5 : residualShard 5 0 c) (s6 : residualShard 6 0 d) :
    remainingCoreCheck = true := by
  rw [← sparseRemainingCoreCheck_eq]
  simp only [sparseRemainingCoreCheck, all_sparse_eq,
      residualAll_of_shard h3 s3, residualAll_of_shard h4 s4,
      residualAll_of_shard h5 s5, residualAll_of_shard h6 s6, Bool.and_self]

theorem remainingCodes_three_length : (remainingCodes 3).length = 363 := by
  simp [remainingCodes, residualCount3]

theorem remainingCodes_five_length : (remainingCodes 5).length = 503 := by
  simpa [remainingCodes] using residualCount5

end MostafaLeaf
