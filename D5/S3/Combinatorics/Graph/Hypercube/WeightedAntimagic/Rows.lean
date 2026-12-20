/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Rows
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Checker.solves_of_reordered_full; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk000.checked
   digest: The checked row table supplies legal surjective labelings and a sound modular separation test. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.IndexedCube

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal

private def rows0 : List (List Nat) := [
  [10, 5, 6, 4, 12, 2, 11, 1, 3, 9, 8, 7],
  [2, 9, 8, 6, 3, 12, 1, 10, 7, 5, 4, 11],
  [10, 4, 2, 5, 7, 12, 11, 9, 6, 8, 1, 3],
  [4, 11, 10, 5, 6, 9, 1, 7, 12, 8, 2, 3],
  [4, 10, 6, 12, 1, 8, 11, 5, 3, 9, 7, 2],
  [4, 1, 9, 10, 3, 7, 5, 2, 6, 8, 11, 12],
  [5, 9, 1, 7, 12, 8, 11, 3, 6, 4, 2, 10],
  [9, 1, 8, 2, 11, 10, 4, 12, 7, 3, 6, 5],
  [7, 11, 10, 12, 5, 1, 9, 8, 4, 2, 6, 3],
  [1, 10, 5, 2, 3, 12, 7, 6, 8, 4, 11, 9],
  [4, 12, 9, 7, 3, 2, 11, 6, 5, 10, 1, 8],
  [8, 3, 9, 10, 5, 2, 1, 11, 7, 12, 6, 4]
]
private def rows1 : List (List Nat) := [
  [11, 10, 8, 7, 9, 1, 12, 6, 5, 2, 4, 3],
  [10, 11, 5, 2, 1, 9, 6, 8, 4, 12, 7, 3],
  [8, 12, 1, 2, 9, 4, 6, 10, 11, 3, 5, 7],
  [6, 11, 7, 10, 9, 1, 12, 5, 8, 3, 2, 4],
  [2, 1, 11, 3, 5, 7, 10, 9, 12, 6, 4, 8],
  [4, 12, 7, 11, 9, 1, 8, 5, 2, 10, 3, 6],
  [3, 7, 6, 12, 9, 1, 10, 8, 2, 4, 5, 11],
  [10, 12, 1, 9, 11, 3, 4, 6, 7, 8, 5, 2],
  [2, 11, 8, 6, 12, 7, 5, 1, 10, 4, 3, 9],
  [5, 1, 10, 12, 7, 6, 4, 9, 3, 11, 8, 2],
  [3, 11, 6, 7, 9, 2, 5, 4, 8, 1, 10, 12],
  [6, 5, 3, 9, 10, 1, 8, 12, 2, 7, 4, 11]
]
private def rows2 : List (List Nat) := [
  [9, 3, 6, 12, 11, 7, 1, 4, 2, 10, 8, 5],
  [11, 9, 5, 6, 1, 3, 4, 12, 7, 10, 8, 2],
  [8, 6, 2, 9, 7, 4, 12, 10, 1, 3, 11, 5],
  [5, 3, 11, 12, 10, 7, 1, 4, 6, 2, 9, 8],
  [6, 3, 9, 4, 12, 10, 8, 5, 7, 1, 11, 2],
  [7, 12, 11, 10, 6, 9, 3, 8, 4, 1, 2, 5],
  [10, 9, 12, 6, 5, 2, 4, 7, 8, 11, 1, 3],
  [7, 6, 12, 8, 11, 3, 10, 4, 5, 9, 2, 1],
  [11, 7, 9, 3, 4, 6, 8, 12, 1, 10, 5, 2],
  [11, 8, 7, 10, 12, 4, 1, 6, 2, 9, 5, 3],
  [8, 12, 6, 4, 1, 5, 7, 10, 3, 2, 9, 11],
  [11, 12, 3, 9, 4, 6, 10, 2, 8, 5, 1, 7]
]
private def rows3 : List (List Nat) := [
  [11, 3, 2, 1, 5, 7, 12, 6, 9, 10, 8, 4],
  [5, 6, 11, 12, 4, 7, 9, 3, 2, 8, 1, 10],
  [12, 1, 11, 2, 4, 9, 10, 5, 3, 7, 8, 6],
  [10, 3, 5, 12, 6, 8, 11, 2, 7, 4, 1, 9],
  [5, 4, 12, 9, 3, 11, 7, 1, 2, 6, 10, 8],
  [2, 12, 7, 9, 4, 5, 11, 1, 8, 3, 10, 6],
  [7, 4, 9, 12, 3, 10, 6, 8, 11, 2, 5, 1],
  [11, 12, 10, 8, 3, 7, 9, 5, 2, 4, 6, 1],
  [11, 2, 10, 5, 12, 4, 8, 6, 3, 1, 7, 9],
  [3, 9, 6, 11, 8, 2, 5, 1, 4, 10, 7, 12],
  [10, 3, 9, 2, 7, 4, 5, 11, 1, 6, 12, 8],
  [3, 4, 6, 1, 9, 12, 7, 11, 10, 5, 2, 8]
]
private def rows4 : List (List Nat) := [
  [6, 10, 8, 11, 9, 7, 1, 3, 4, 5, 12, 2],
  [5, 9, 1, 12, 6, 11, 7, 8, 4, 2, 3, 10],
  [6, 3, 8, 12, 10, 9, 11, 2, 4, 7, 5, 1],
  [5, 6, 9, 7, 12, 11, 2, 8, 1, 3, 4, 10],
  [3, 4, 5, 2, 6, 11, 1, 9, 8, 12, 7, 10],
  [5, 2, 3, 6, 10, 12, 8, 9, 7, 4, 11, 1],
  [5, 2, 4, 6, 3, 12, 9, 1, 7, 10, 8, 11],
  [3, 6, 5, 2, 8, 11, 4, 10, 7, 9, 12, 1],
  [6, 4, 8, 5, 1, 10, 9, 2, 11, 12, 3, 7],
  [7, 5, 6, 12, 8, 10, 11, 9, 3, 2, 4, 1],
  [5, 4, 10, 1, 11, 7, 2, 3, 9, 6, 8, 12],
  [8, 11, 12, 10, 5, 7, 9, 2, 3, 1, 6, 4]
]
private def rows5 : List (List Nat) := [
  [2, 4, 1, 5, 12, 11, 7, 8, 3, 6, 9, 10],
  [6, 2, 10, 7, 12, 3, 1, 5, 9, 4, 8, 11],
  [5, 7, 10, 8, 6, 4, 12, 9, 11, 3, 2, 1],
  [9, 7, 5, 2, 11, 1, 4, 6, 8, 12, 3, 10],
  [8, 7, 1, 9, 2, 3, 12, 4, 6, 5, 11, 10],
  [12, 1, 7, 5, 11, 9, 4, 10, 2, 8, 6, 3],
  [6, 4, 9, 7, 3, 10, 2, 5, 11, 1, 8, 12],
  [7, 1, 4, 2, 9, 6, 11, 12, 10, 8, 3, 5],
  [3, 5, 8, 4, 11, 1, 9, 6, 7, 2, 12, 10],
  [5, 1, 8, 9, 12, 3, 2, 7, 10, 11, 6, 4],
  [4, 3, 8, 5, 11, 12, 1, 2, 7, 6, 10, 9],
  [7, 12, 11, 9, 1, 5, 8, 6, 10, 3, 2, 4]
]
private def rows6 : List (List Nat) := [
  [6, 11, 8, 9, 4, 10, 12, 1, 3, 2, 7, 5],
  [12, 4, 8, 9, 11, 3, 6, 1, 5, 7, 10, 2],
  [12, 5, 4, 9, 1, 2, 11, 8, 3, 6, 7, 10],
  [1, 7, 3, 12, 8, 10, 9, 11, 5, 6, 4, 2],
  [7, 1, 9, 11, 10, 3, 12, 8, 2, 6, 5, 4],
  [8, 7, 9, 1, 10, 11, 5, 12, 2, 6, 4, 3],
  [5, 2, 8, 10, 1, 4, 7, 9, 11, 3, 6, 12],
  [11, 8, 1, 10, 2, 7, 9, 4, 12, 6, 3, 5],
  [2, 3, 5, 4, 8, 1, 9, 11, 12, 7, 6, 10],
  [12, 5, 8, 7, 1, 2, 6, 3, 10, 11, 9, 4],
  [3, 12, 11, 9, 1, 4, 2, 8, 7, 5, 10, 6],
  [2, 11, 5, 4, 3, 12, 9, 6, 8, 10, 7, 1]
]
private def rows7 : List (List Nat) := [
  [3, 11, 8, 5, 10, 7, 12, 9, 1, 4, 2, 6],
  [3, 4, 5, 1, 11, 6, 10, 7, 12, 2, 8, 9],
  [10, 1, 4, 8, 2, 3, 6, 9, 11, 5, 7, 12],
  [8, 9, 2, 7, 10, 12, 11, 5, 3, 1, 4, 6],
  [12, 6, 10, 9, 5, 3, 7, 2, 4, 8, 11, 1],
  [1, 3, 10, 6, 8, 9, 5, 4, 11, 12, 2, 7],
  [1, 10, 8, 3, 7, 4, 6, 5, 11, 2, 9, 12],
  [11, 3, 8, 10, 2, 9, 6, 7, 4, 5, 1, 12],
  [6, 9, 3, 2, 10, 12, 1, 11, 4, 8, 7, 5],
  [3, 8, 7, 6, 11, 9, 10, 5, 12, 1, 2, 4],
  [11, 7, 3, 9, 6, 8, 10, 2, 4, 12, 1, 5],
  [5, 1, 11, 10, 9, 4, 2, 12, 7, 3, 8, 6]
]
private def rows8 : List (List Nat) := [
  [6, 3, 12, 2, 10, 9, 11, 7, 5, 1, 8, 4],
  [1, 11, 9, 6, 2, 5, 12, 10, 4, 8, 7, 3],
  [2, 4, 6, 7, 1, 3, 10, 9, 12, 8, 11, 5],
  [11, 5, 2, 10, 7, 9, 4, 8, 6, 3, 12, 1],
  [10, 7, 11, 6, 2, 3, 12, 8, 5, 1, 9, 4],
  [1, 4, 5, 6, 8, 10, 3, 2, 12, 9, 11, 7],
  [1, 3, 2, 4, 11, 5, 6, 12, 7, 10, 9, 8],
  [12, 7, 6, 3, 4, 1, 2, 11, 5, 10, 8, 9],
  [3, 9, 12, 1, 5, 7, 6, 10, 2, 8, 11, 4],
  [12, 5, 9, 10, 2, 11, 4, 6, 8, 1, 7, 3],
  [1, 11, 9, 10, 12, 5, 2, 3, 4, 7, 6, 8],
  [1, 3, 4, 8, 7, 12, 10, 11, 2, 6, 9, 5]
]
private def rows9 : List (List Nat) := [
  [9, 3, 10, 7, 8, 12, 5, 4, 2, 11, 1, 6],
  [12, 1, 5, 7, 3, 11, 10, 2, 4, 8, 6, 9],
  [5, 4, 12, 2, 10, 6, 8, 1, 7, 3, 11, 9],
  [12, 8, 4, 10, 7, 6, 3, 11, 9, 2, 5, 1],
  [10, 6, 12, 1, 4, 7, 8, 5, 3, 9, 11, 2],
  [2, 7, 8, 1, 10, 3, 4, 9, 5, 6, 12, 11],
  [10, 11, 7, 2, 6, 3, 4, 1, 12, 8, 5, 9],
  [9, 8, 11, 4, 6, 12, 10, 2, 7, 1, 3, 5],
  [4, 6, 11, 8, 1, 2, 3, 12, 7, 5, 9, 10],
  [10, 2, 1, 4, 11, 7, 9, 8, 12, 6, 3, 5],
  [6, 11, 1, 3, 12, 4, 9, 5, 8, 10, 7, 2],
  [7, 5, 12, 6, 9, 1, 10, 3, 8, 11, 4, 2]
]
private def rows10 : List (List Nat) := [
  [2, 7, 12, 6, 8, 11, 10, 3, 5, 1, 9, 4],
  [7, 10, 11, 4, 6, 5, 2, 3, 9, 12, 1, 8],
  [10, 1, 4, 11, 7, 2, 9, 3, 6, 5, 8, 12],
  [1, 9, 4, 2, 3, 7, 11, 12, 8, 5, 10, 6],
  [11, 10, 8, 1, 7, 5, 6, 3, 12, 4, 9, 2],
  [2, 6, 4, 9, 3, 12, 1, 11, 7, 5, 10, 8],
  [7, 9, 2, 12, 8, 5, 1, 10, 4, 11, 3, 6],
  [12, 1, 10, 3, 9, 2, 8, 4, 6, 7, 5, 11],
  [4, 11, 12, 8, 6, 3, 10, 7, 2, 1, 5, 9],
  [3, 4, 6, 7, 5, 8, 10, 1, 9, 12, 2, 11],
  [12, 1, 2, 10, 7, 5, 6, 3, 11, 8, 9, 4],
  [11, 6, 9, 8, 10, 3, 2, 1, 12, 4, 5, 7]
]
private def rows11 : List (List Nat) := [
  [2, 4, 11, 3, 8, 12, 7, 5, 10, 9, 6, 1],
  [4, 8, 3, 12, 11, 7, 5, 10, 6, 2, 9, 1],
  [9, 11, 5, 2, 12, 3, 10, 1, 4, 8, 7, 6],
  [12, 6, 5, 2, 11, 7, 1, 3, 4, 8, 10, 9],
  [2, 5, 8, 7, 10, 11, 4, 9, 6, 3, 12, 1],
  [1, 10, 6, 9, 4, 5, 11, 3, 7, 8, 2, 12],
  [1, 7, 8, 4, 11, 2, 10, 6, 12, 3, 5, 9],
  [6, 10, 8, 3, 12, 7, 2, 11, 1, 9, 4, 5],
  [1, 3, 10, 7, 4, 6, 8, 12, 5, 9, 11, 2],
  [8, 6, 7, 11, 12, 1, 5, 10, 3, 2, 4, 9],
  [8, 9, 10, 6, 4, 12, 3, 5, 7, 2, 1, 11],
  [8, 3, 1, 4, 12, 11, 10, 7, 9, 2, 6, 5]
]
private def rows12 : List (List Nat) := [
  [4, 2, 8, 6, 11, 3, 5, 9, 1, 10, 12, 7],
  [10, 12, 1, 2, 11, 3, 6, 7, 4, 8, 9, 5],
  [7, 1, 12, 11, 6, 8, 4, 9, 5, 3, 10, 2],
  [3, 8, 5, 10, 12, 4, 6, 2, 11, 7, 1, 9],
  [9, 8, 10, 3, 5, 7, 6, 2, 11, 4, 12, 1],
  [8, 1, 7, 10, 2, 11, 3, 9, 12, 5, 6, 4],
  [4, 3, 5, 10, 11, 9, 1, 8, 12, 6, 2, 7],
  [2, 12, 6, 1, 10, 7, 3, 11, 8, 5, 9, 4],
  [10, 6, 5, 4, 12, 9, 1, 2, 8, 3, 11, 7],
  [12, 1, 2, 3, 7, 11, 10, 5, 8, 6, 9, 4],
  [12, 11, 10, 9, 7, 8, 2, 5, 4, 1, 6, 3],
  [11, 8, 9, 1, 3, 5, 7, 4, 6, 12, 10, 2]
]
private def rows13 : List (List Nat) := [
  [9, 8, 1, 3, 7, 2, 4, 11, 6, 5, 10, 12],
  [6, 9, 11, 2, 1, 4, 10, 3, 8, 12, 5, 7],
  [4, 1, 11, 2, 12, 9, 5, 6, 7, 8, 10, 3],
  [9, 11, 5, 7, 6, 12, 1, 4, 3, 8, 10, 2],
  [6, 11, 4, 9, 2, 12, 10, 7, 8, 1, 3, 5],
  [3, 5, 4, 9, 12, 2, 6, 1, 8, 11, 7, 10],
  [7, 1, 9, 3, 10, 2, 6, 12, 8, 5, 11, 4],
  [11, 4, 7, 5, 12, 2, 10, 3, 9, 8, 6, 1],
  [2, 7, 8, 11, 10, 3, 4, 1, 9, 5, 6, 12],
  [10, 7, 5, 1, 9, 6, 12, 11, 3, 4, 2, 8],
  [1, 8, 5, 10, 11, 12, 9, 3, 4, 6, 7, 2],
  [11, 6, 7, 2, 12, 10, 8, 3, 9, 4, 5, 1]
]
private def rows14 : List (List Nat) := [
  [1, 9, 8, 11, 3, 6, 12, 2, 4, 10, 7, 5],
  [2, 7, 6, 9, 10, 12, 8, 1, 5, 11, 3, 4],
  [7, 2, 12, 6, 4, 3, 11, 9, 10, 8, 5, 1],
  [5, 1, 12, 11, 7, 10, 3, 2, 8, 9, 6, 4],
  [7, 1, 5, 8, 9, 10, 2, 6, 3, 11, 12, 4],
  [6, 2, 5, 8, 7, 3, 9, 11, 12, 1, 10, 4],
  [3, 4, 11, 2, 12, 9, 10, 1, 8, 6, 7, 5],
  [10, 12, 2, 6, 8, 1, 11, 9, 4, 3, 7, 5],
  [12, 10, 9, 5, 11, 3, 7, 1, 6, 2, 4, 8],
  [11, 4, 3, 10, 9, 12, 7, 8, 6, 2, 5, 1],
  [10, 3, 9, 12, 6, 5, 11, 7, 4, 1, 8, 2],
  [2, 4, 9, 11, 1, 3, 7, 8, 6, 5, 10, 12]
]
private def rows15 : List (List Nat) := [
  [2, 12, 8, 7, 4, 9, 1, 5, 3, 10, 11, 6],
  [5, 7, 1, 3, 11, 10, 4, 2, 9, 8, 12, 6],
  [11, 9, 3, 10, 4, 5, 6, 2, 8, 12, 7, 1],
  [10, 11, 8, 6, 7, 3, 4, 2, 1, 5, 12, 9],
  [7, 12, 11, 1, 2, 6, 5, 8, 10, 3, 9, 4],
  [9, 7, 11, 8, 4, 10, 12, 2, 3, 6, 1, 5],
  [6, 10, 1, 9, 12, 2, 7, 4, 8, 5, 3, 11],
  [7, 2, 3, 9, 1, 10, 5, 4, 6, 12, 11, 8],
  [3, 4, 2, 12, 5, 10, 7, 1, 6, 9, 8, 11],
  [2, 5, 9, 4, 11, 7, 6, 1, 12, 10, 3, 8],
  [6, 7, 9, 5, 3, 1, 11, 10, 12, 2, 4, 8]
]
def rows : List (List Nat) := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15

private def targetLabels : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def rowLabel (xs : List ℕ) (e : Edge) : ℕ := xs[e.val]?.getD 0

private def rowCheck (xs : List ℕ) : Bool :=
  decide (xs.length = 12) && decide xs.Nodup &&
  xs.all (fun a => decide (1 ≤ a ∧ a ≤ 12)) && targetLabels.all xs.contains

private theorem row_length {xs : List ℕ} (h : rowCheck xs = true) : xs.length = 12 := by
  simp only [rowCheck, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1

private theorem rowLabel_get {xs : List ℕ} (h : rowCheck xs = true) (e : Edge) :
    rowLabel xs e = xs[e.val]'(by rw [row_length h]; exact e.isLt) := by
  simp [rowLabel, row_length h, e.isLt]

private theorem rowLabel_valid {xs : List ℕ} (h : rowCheck xs = true) : valid (rowLabel xs) := by
  have hp := h
  simp only [rowCheck, Bool.and_eq_true] at hp
  have hn : xs.Nodup := of_decide_eq_true hp.1.1.2
  constructor
  · intro i j he
    rw [rowLabel_get h, rowLabel_get h] at he
    exact Fin.ext (List.nodup_iff_eq_of_getElem_eq.mp hn _ _ _ _ he)
  · intro e
    rw [rowLabel_get h]
    exact of_decide_eq_true (List.all_eq_true.mp hp.1.2 _
      (List.getElem_mem (l := xs) (n := e.val)
        (h := by rw [row_length h]; exact e.isLt)))

private theorem rowLabel_surj {xs : List ℕ} (h : rowCheck xs = true) {a : ℕ}
    (ha : 1 ≤ a ∧ a ≤ 12) : ∃ e, rowLabel xs e = a := by
  have hm : a ∈ targetLabels := by
    simp [targetLabels]
    omega
  have hp := h
  simp only [rowCheck, Bool.and_eq_true] at hp
  have hx : a ∈ xs := by
    simpa using List.all_eq_true.mp hp.2 a hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  let e : Edge := ⟨i, by rwa [row_length h] at hi⟩
  exact ⟨e, (rowLabel_get h e).trans he⟩

private theorem rows0_check : rows0.all rowCheck = true := by decide
private theorem rows1_check : rows1.all rowCheck = true := by decide
private theorem rows2_check : rows2.all rowCheck = true := by decide
private theorem rows3_check : rows3.all rowCheck = true := by decide
private theorem rows4_check : rows4.all rowCheck = true := by decide
private theorem rows5_check : rows5.all rowCheck = true := by decide
private theorem rows6_check : rows6.all rowCheck = true := by decide
private theorem rows7_check : rows7.all rowCheck = true := by decide
private theorem rows8_check : rows8.all rowCheck = true := by decide
private theorem rows9_check : rows9.all rowCheck = true := by decide
private theorem rows10_check : rows10.all rowCheck = true := by decide
private theorem rows11_check : rows11.all rowCheck = true := by decide
private theorem rows12_check : rows12.all rowCheck = true := by decide
private theorem rows13_check : rows13.all rowCheck = true := by decide
private theorem rows14_check : rows14.all rowCheck = true := by decide
private theorem rows15_check : rows15.all rowCheck = true := by decide

private theorem rows_check : rows.all rowCheck = true := by
  simp only [rows, List.all_append, rows0_check, rows1_check, rows2_check, rows3_check, rows4_check, rows5_check, rows6_check, rows7_check, rows8_check, rows9_check, rows10_check, rows11_check, rows12_check, rows13_check, rows14_check, rows15_check, Bool.and_self]

theorem valid_of_mem_rows {xs : List ℕ} (hx : xs ∈ rows) : valid (rowLabel xs) :=
  rowLabel_valid (List.all_eq_true.mp rows_check xs hx)

theorem surj_of_mem_rows {xs : List ℕ} (hx : xs ∈ rows) {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 12) :
    ∃ e, rowLabel xs e = a :=
  rowLabel_surj (List.all_eq_true.mp rows_check xs hx) ha

def shifted (r : Vertex → Residue) (xs : List ℕ) (v : Vertex) : Residue :=
  r v + Fin.ofNat 13 (fastSum (rowLabel xs) v)

def sepCheck (r : Vertex → Residue) (xs : List ℕ) : Bool :=
  decide (((List.finRange 8).map (shifted r xs)).Nodup)

theorem sepCheck_sound (r : Vertex → Residue) (xs : List ℕ)
    (h : sepCheck r xs = true) : separates r (rowLabel xs) := by
  have hn : ((List.finRange 8).map (shifted r xs)).Nodup := of_decide_eq_true h
  have inj : Function.Injective (shifted r xs) := by
    intro a b he
    apply Fin.ext
    refine hn.eq_of_getElem_eq (by simpa using a.isLt) (by simpa using b.isLt) ?_
    simpa using he
  simp only [separates, incidentSum_eq_fastSum]
  exact inj

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal
