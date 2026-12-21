/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/LabeledCertificate
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/CertificateImport.ofCertificate; instance=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/LabeledCertificate.completeA
   digest: Kernel-checked labeled traces on the three five-point representative graphs. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.RepresentativeEdges

namespace CompleteMobileCertificate

open CompleteMobileFivePoint (edgesC)

open FivePointVisibility

abbrev Edges := List (V × V)
abbrev Label := Fin 4
abbrev Config := V × V × V × V
abbrev Distances := V → V → Nat
abbrev Paths := V → V → List (List V)

def Config.at (s : Config) (i : Label) : V :=
  match i.val with
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | _ => s.2.2.2

def launch : Config := (0, 1, 2, 3)

private def labels : List Label := List.finRange 4

private theorem mem_labels (i : Label) : i ∈ labels := List.mem_finRange i
private theorem mem_vertices (v : V) : v ∈ vertices := List.mem_finRange v

def Distinct (s : Config) : Prop := Function.Injective s.at

/-- The destination was vacant before the move. All other labels stay put. -/
def LegalMove (es : Edges) (s t : Config) : Prop :=
  ∃ i : Label, edge es (s.at i) (t.at i) = true ∧
    (∀ j : Label, s.at j ≠ t.at i) ∧
    (∀ j : Label, j ≠ i → s.at j = t.at j)

/-- Every occupied pair admits an ambient shortest walk clear of all other labels. -/
def Visible (es : Edges) (s : Config) : Prop :=
  ∀ i j : Label, i < j →
    ∃ n p, Walk es (s.at i) (s.at j) n p ∧ Shortest es (s.at i) (s.at j) n ∧
      ∀ k : Label, k ≠ i → k ≠ j → s.at k ∉ p

structure CompleteTrace (es : Edges) (trace : List Config) : Prop where
  start : trace.head? = some launch
  moves : Chain (LegalMove es) launch trace.tail
  distinct : ∀ s ∈ trace, Distinct s
  visible : ∀ s ∈ trace, Visible es s
  coverage : ∀ (i : Label) (v : V), ∃ s ∈ trace, s.at i = v

private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

private def checkDistinct (s : Config) : Bool :=
  labels.all fun i => labels.all fun j => s.at i != s.at j || i == j

private theorem distinct_of_check {s : Config} (h : checkDistinct s = true) : Distinct s := by
  intro i j hij
  have hi := List.all_eq_true.mp h i (mem_labels i)
  have hj := List.all_eq_true.mp hi j (mem_labels j)
  simpa [hij] using hj

private def checkMove (es : Edges) (s t : Config) : Bool :=
  labels.any fun i =>
    edge es (s.at i) (t.at i) &&
    (labels.all fun j => s.at j != t.at i) &&
    (labels.all fun j => j == i || s.at j == t.at j)

private theorem move_of_check {es : Edges} {s t : Config}
    (h : checkMove es s t = true) : LegalMove es s t := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hi
  refine ⟨i, hi.1.1, ?_, ?_⟩
  · intro j
    simpa using List.all_eq_true.mp hi.1.2 j (mem_labels j)
  · intro j hji
    simpa [hji] using List.all_eq_true.mp hi.2 j (mem_labels j)

private def checkMoves (es : Edges) (s : Config) : List Config → Bool
  | [] => true
  | t :: ts => checkMove es s t && checkMoves es t ts

private theorem moves_of_check {es : Edges} {s : Config} {ts : List Config}
    (h : checkMoves es s ts = true) : Chain (LegalMove es) s ts := by
  induction ts generalizing s with
  | nil => exact .nil s
  | cons t ts ih =>
    have h' := and_true h
    exact .cons (move_of_check h'.1) (ih h'.2)

private def checkCoverage (trace : List Config) : Bool :=
  labels.all fun i => vertices.all fun v => trace.any fun s => s.at i == v

private theorem coverage_of_check {trace : List Config}
    (h : checkCoverage trace = true) :
    ∀ (i : Label) (v : V), ∃ s ∈ trace, s.at i = v := by
  intro i v
  have hi := List.all_eq_true.mp h i (mem_labels i)
  simpa only [List.any_eq_true, beq_iff_eq] using List.all_eq_true.mp hi v (mem_vertices v)

/-- A distance lower bound follows from a zero diagonal and the edge
inequality at every directed edge and every destination. -/
private def checkLowerRow (es : Edges) (d : Distances) (u : V) : Bool :=
  d u u == 0 &&
    (vertices.all fun w => !edge es u w ||
      vertices.all fun v => decide (d u v ≤ d w v + 1))

private theorem lower_of_check {es : Edges} {d : Distances}
    (h : ∀ u, checkLowerRow es d u = true) {u v n p} (walk : Walk es u v n p) :
    d u v ≤ n := by
  induction walk with
  | nil u =>
    have hd : d u u = 0 := by simpa using (and_true (h u)).1
    simp [hd]
  | @cons u w v n p he _ ih =>
    have hw := List.all_eq_true.mp (and_true (h u)).2 w (mem_vertices w)
    simp only [he, Bool.not_true, Bool.false_or] at hw
    have hv : d u v ≤ d w v + 1 := by
      simpa using List.all_eq_true.mp hw v (mem_vertices v)
    exact Nat.le_trans hv (Nat.succ_le_succ ih)

private def checkWalk (es : Edges) (u v : V) : Nat → List V → Bool
  | 0, [x] => x == u && u == v
  | n+1, x :: w :: rest => x == u && edge es u w && checkWalk es w v n (w :: rest)
  | _, _ => false

private theorem walk_of_check {es : Edges} {u v n p} (h : checkWalk es u v n p = true) :
    Walk es u v n p := by
  induction n generalizing u p with
  | zero =>
    cases p with
    | nil => simp [checkWalk] at h
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [checkWalk, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .nil _
      | cons => simp [checkWalk] at h
  | succ n ih =>
    cases p with
    | nil => simp [checkWalk] at h
    | cons x xs =>
      cases xs with
      | nil => simp [checkWalk] at h
      | cons w rest =>
        simp only [checkWalk, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, he⟩, hp⟩ := h
        exact .cons he (ih hp)

private def checkPathRow (es : Edges) (d : Distances) (paths : Paths) (u : V) : Bool :=
  vertices.all fun v => (paths u v).all (checkWalk es u v (d u v))

private def checkClear (s : Config) (i j : Label) (p : List V) : Bool :=
  labels.all fun k => k == i || k == j || !p.contains (s.at k)

/-- Paths are oriented in label order, with both vertex directions stored. -/
private def checkSee (paths : Paths) (s : Config) (i j : Label) : Bool :=
  (paths (s.at i) (s.at j)).any (checkClear s i j)

private def checkVisible (paths : Paths) (s : Config) : Bool :=
  labels.all fun i => labels.all fun j => !decide (i < j) || checkSee paths s i j

private theorem visible_of_check {es : Edges} {d : Distances} {paths : Paths}
    (lower : ∀ u, checkLowerRow es d u = true)
    (valid : ∀ u, checkPathRow es d paths u = true)
    {s : Config} (h : checkVisible paths s = true) : Visible es s := by
  intro i j hij
  have hi := List.all_eq_true.mp h i (mem_labels i)
  have hj : checkSee paths s i j = true := by
    simpa [hij] using List.all_eq_true.mp hi j (mem_labels j)
  obtain ⟨p, hp, clear⟩ := List.any_eq_true.mp hj
  have row := List.all_eq_true.mp (valid (s.at i)) (s.at j) (mem_vertices (s.at j))
  refine ⟨d (s.at i) (s.at j), p, walk_of_check (List.all_eq_true.mp row p hp),
    fun _ _ walk => lower_of_check lower walk, ?_⟩
  intro k hki hkj
  simpa [hki, hkj] using List.all_eq_true.mp clear k (mem_labels k)

private theorem certificate {es : Edges} {d : Distances} {paths : Paths}
    {trace : List Config} (start : trace.head? = some launch)
    (lower : ∀ u, checkLowerRow es d u = true)
    (valid : ∀ u, checkPathRow es d paths u = true)
    (moves : checkMoves es launch trace.tail = true)
    (states : trace.all (fun s => checkDistinct s && checkVisible paths s) = true)
    (coverage : checkCoverage trace = true) : CompleteTrace es trace := by
  refine ⟨start, moves_of_check moves, ?_, ?_, coverage_of_check coverage⟩
  · intro s hs
    exact distinct_of_check (and_true (List.all_eq_true.mp states s hs)).1
  · intro s hs
    exact visible_of_check lower valid (and_true (List.all_eq_true.mp states s hs)).2

private def table {α : Type} (default : α) (rows : Array (Array α)) (u v : V) : α :=
  (rows[u.val]?.getD #[])[v.val]?.getD default

private theorem rows_of_check {f : V → Bool} (h : vertices.all f = true) :
    ∀ u, f u = true := fun u => List.all_eq_true.mp h u (mem_vertices u)

/-- Full four-label trace from the coordinator replay. -/
def traceA : List Config := [
  (0, 1, 2, 3), (8, 1, 2, 3), (8, 1, 2, 7), (8, 1, 4, 7), (8, 1, 4, 6),
  (8, 1, 3, 6), (8, 9, 3, 6), (8, 9, 5, 6), (8, 4, 5, 6), (0, 4, 5, 6),
  (0, 2, 5, 6), (9, 2, 5, 6), (1, 2, 5, 6), (1, 2, 5, 7), (1, 2, 5, 0),
  (1, 2, 3, 0), (1, 2, 3, 8), (1, 2, 7, 8), (1, 4, 7, 8), (1, 4, 6, 8),
  (1, 3, 6, 8), (9, 3, 6, 8), (9, 5, 6, 8), (4, 5, 6, 8), (2, 5, 6, 8),
  (2, 5, 6, 0), (2, 5, 6, 9), (2, 5, 7, 9), (2, 5, 7, 1), (2, 5, 0, 1),
  (2, 3, 0, 1), (2, 3, 8, 1), (2, 7, 8, 1), (4, 7, 8, 1), (4, 6, 8, 1),
  (3, 6, 8, 1), (5, 6, 8, 1), (5, 6, 8, 9), (5, 6, 8, 4), (5, 6, 0, 4),
  (5, 6, 0, 2), (5, 6, 9, 2), (5, 7, 9, 2), (5, 7, 1, 2), (5, 0, 1, 2),
  (3, 0, 1, 2), (3, 8, 1, 2), (7, 8, 1, 2), (6, 8, 1, 2), (6, 8, 1, 4),
  (6, 8, 1, 3), (6, 8, 1, 5)]

private def distA : Distances := table 0 #[
  #[0, 2, 3, 2, 2, 3, 2, 1, 1, 1],
  #[2, 0, 3, 3, 2, 4, 4, 3, 3, 1],
  #[3, 3, 0, 2, 1, 3, 4, 3, 4, 2],
  #[2, 3, 2, 0, 1, 1, 2, 1, 3, 2],
  #[2, 2, 1, 1, 0, 2, 3, 2, 3, 1],
  #[3, 4, 3, 1, 2, 0, 3, 2, 4, 3],
  #[2, 4, 4, 2, 3, 3, 0, 1, 3, 3],
  #[1, 3, 3, 1, 2, 2, 1, 0, 2, 2],
  #[1, 3, 4, 3, 3, 4, 3, 2, 0, 2],
  #[1, 1, 2, 2, 1, 3, 3, 2, 2, 0]]

/-- Full shortest vertex sequences, indexed by source and destination. -/
private def pathsA : Paths := table [] #[
  #[[[0]], [[0, 9, 1]], [[0, 9, 4, 2]], [[0, 7, 3]], [[0, 9, 4]], [[0, 7, 3, 5]], [[0, 7, 6]], [[0, 7]], [[0, 8]], [[0, 9]]],
  #[[[1, 9, 0]], [[1]], [[1, 9, 4, 2]], [[1, 9, 4, 3]], [[1, 9, 4]], [[1, 9, 4, 3, 5]], [[1, 9, 0, 7, 6]], [[1, 9, 0, 7]], [[1, 9, 0, 8]], [[1, 9]]],
  #[[[2, 4, 9, 0]], [[2, 4, 9, 1]], [[2]], [[2, 4, 3]], [[2, 4]], [[2, 4, 3, 5]], [[2, 4, 3, 7, 6]], [[2, 4, 3, 7]], [[2, 4, 9, 0, 8]], [[2, 4, 9]]],
  #[[[3, 7, 0]], [[3, 4, 9, 1]], [[3, 4, 2]], [[3]], [[3, 4]], [[3, 5]], [[3, 7, 6]], [[3, 7]], [[3, 7, 0, 8]], [[3, 4, 9]]],
  #[[[4, 9, 0]], [[4, 9, 1]], [[4, 2]], [[4, 3]], [[4]], [[4, 3, 5]], [[4, 3, 7, 6]], [[4, 3, 7]], [[4, 9, 0, 8]], [[4, 9]]],
  #[[[5, 3, 7, 0]], [[5, 3, 4, 9, 1]], [[5, 3, 4, 2]], [[5, 3]], [[5, 3, 4]], [[5]], [[5, 3, 7, 6]], [[5, 3, 7]], [[5, 3, 7, 0, 8]], [[5, 3, 4, 9]]],
  #[[[6, 7, 0]], [[6, 7, 0, 9, 1]], [[6, 7, 3, 4, 2]], [[6, 7, 3]], [[6, 7, 3, 4]], [[6, 7, 3, 5]], [[6]], [[6, 7]], [[6, 7, 0, 8]], [[6, 7, 0, 9]]],
  #[[[7, 0]], [[7, 0, 9, 1]], [[7, 3, 4, 2]], [[7, 3]], [[7, 3, 4]], [[7, 3, 5]], [[7, 6]], [[7]], [[7, 0, 8]], [[7, 0, 9]]],
  #[[[8, 0]], [[8, 0, 9, 1]], [[8, 0, 9, 4, 2]], [[8, 0, 7, 3]], [[8, 0, 9, 4]], [[8, 0, 7, 3, 5]], [[8, 0, 7, 6]], [[8, 0, 7]], [[8]], [[8, 0, 9]]],
  #[[[9, 0]], [[9, 1]], [[9, 4, 2]], [[9, 4, 3]], [[9, 4]], [[9, 4, 3, 5]], [[9, 0, 7, 6]], [[9, 0, 7]], [[9, 0, 8]], [[9]]]]

set_option maxHeartbeats 0 in
/-- The coordinator trace certifies complete mobility of four labels. -/
theorem completeA : CompleteTrace edgesA traceA :=
  certificate (d := distA) (paths := pathsA) rfl
    (rows_of_check (by decide)) (rows_of_check (by decide))
    (by decide) (by decide) (by decide)

/-- Full four-label trace from the coordinator replay. -/
def traceB : List Config := [
  (0, 1, 2, 3), (7, 1, 2, 3), (7, 9, 2, 3), (6, 9, 2, 3), (1, 9, 2, 3),
  (6, 9, 2, 3), (6, 9, 8, 3), (2, 9, 8, 3), (6, 9, 8, 3), (1, 9, 8, 3),
  (1, 9, 8, 7), (5, 9, 8, 7), (3, 9, 8, 7), (4, 9, 8, 7), (3, 9, 8, 7),
  (5, 9, 8, 7), (5, 9, 2, 7), (8, 9, 2, 7), (8, 1, 2, 7), (0, 1, 2, 7),
  (9, 1, 2, 7), (4, 1, 2, 7), (4, 9, 2, 7), (4, 0, 2, 7), (4, 8, 2, 7),
  (4, 8, 6, 7), (4, 8, 1, 7), (4, 2, 1, 7), (4, 8, 1, 7), (4, 5, 1, 7),
  (4, 5, 1, 0), (4, 3, 1, 0), (4, 3, 6, 0), (9, 3, 6, 0), (1, 3, 6, 0),
  (1, 4, 6, 0), (5, 4, 6, 0), (5, 3, 6, 0), (5, 3, 2, 0), (5, 7, 2, 0),
  (5, 6, 2, 0), (5, 6, 2, 9), (5, 6, 8, 9), (5, 6, 0, 9), (5, 6, 7, 9),
  (5, 6, 3, 9), (5, 6, 4, 9), (8, 6, 4, 9), (8, 6, 3, 9), (8, 6, 5, 9),
  (8, 6, 5, 4), (8, 6, 1, 4), (8, 6, 9, 4), (8, 7, 9, 4), (8, 7, 9, 3),
  (8, 7, 9, 5), (8, 7, 9, 1), (8, 7, 9, 6), (8, 7, 9, 2), (5, 7, 9, 2),
  (5, 7, 9, 8)]

private def distB : Distances := table 0 #[
  #[0, 2, 2, 2, 2, 2, 2, 1, 1, 1],
  #[2, 0, 2, 2, 2, 1, 1, 2, 2, 1],
  #[2, 2, 0, 3, 4, 2, 1, 2, 1, 3],
  #[2, 2, 3, 0, 1, 1, 2, 1, 2, 2],
  #[2, 2, 4, 1, 0, 2, 3, 2, 3, 1],
  #[2, 1, 2, 1, 2, 0, 2, 2, 1, 2],
  #[2, 1, 1, 2, 3, 2, 0, 1, 2, 2],
  #[1, 2, 2, 1, 2, 2, 1, 0, 2, 2],
  #[1, 2, 1, 2, 3, 1, 2, 2, 0, 2],
  #[1, 1, 3, 2, 1, 2, 2, 2, 2, 0]]

/-- Full shortest vertex sequences, indexed by source and destination. -/
private def pathsB : Paths := table [] #[
  #[[[0]], [[0, 9, 1]], [[0, 8, 2]], [[0, 7, 3]], [[0, 9, 4]], [[0, 8, 5]], [[0, 7, 6]], [[0, 7]], [[0, 8]], [[0, 9]]],
  #[[[1, 9, 0]], [[1]], [[1, 6, 2]], [[1, 5, 3]], [[1, 9, 4]], [[1, 5]], [[1, 6]], [[1, 6, 7]], [[1, 5, 8]], [[1, 9]]],
  #[[[2, 8, 0]], [[2, 6, 1]], [[2]], [[2, 6, 7, 3], [2, 8, 5, 3]], [[2, 6, 1, 9, 4], [2, 6, 7, 3, 4], [2, 8, 0, 9, 4], [2, 8, 5, 3, 4]], [[2, 8, 5]], [[2, 6]], [[2, 6, 7]], [[2, 8]], [[2, 6, 1, 9], [2, 8, 0, 9]]],
  #[[[3, 7, 0]], [[3, 5, 1]], [[3, 5, 8, 2], [3, 7, 6, 2]], [[3]], [[3, 4]], [[3, 5]], [[3, 7, 6]], [[3, 7]], [[3, 5, 8]], [[3, 4, 9]]],
  #[[[4, 9, 0]], [[4, 9, 1]], [[4, 3, 5, 8, 2], [4, 3, 7, 6, 2], [4, 9, 0, 8, 2], [4, 9, 1, 6, 2]], [[4, 3]], [[4]], [[4, 3, 5]], [[4, 3, 7, 6], [4, 9, 1, 6]], [[4, 3, 7]], [[4, 3, 5, 8], [4, 9, 0, 8]], [[4, 9]]],
  #[[[5, 8, 0]], [[5, 1]], [[5, 8, 2]], [[5, 3]], [[5, 3, 4]], [[5]], [[5, 1, 6]], [[5, 3, 7]], [[5, 8]], [[5, 1, 9]]],
  #[[[6, 7, 0]], [[6, 1]], [[6, 2]], [[6, 7, 3]], [[6, 1, 9, 4], [6, 7, 3, 4]], [[6, 1, 5]], [[6]], [[6, 7]], [[6, 2, 8]], [[6, 1, 9]]],
  #[[[7, 0]], [[7, 6, 1]], [[7, 6, 2]], [[7, 3]], [[7, 3, 4]], [[7, 3, 5]], [[7, 6]], [[7]], [[7, 0, 8]], [[7, 0, 9]]],
  #[[[8, 0]], [[8, 5, 1]], [[8, 2]], [[8, 5, 3]], [[8, 0, 9, 4], [8, 5, 3, 4]], [[8, 5]], [[8, 2, 6]], [[8, 0, 7]], [[8]], [[8, 0, 9]]],
  #[[[9, 0]], [[9, 1]], [[9, 0, 8, 2], [9, 1, 6, 2]], [[9, 4, 3]], [[9, 4]], [[9, 1, 5]], [[9, 1, 6]], [[9, 0, 7]], [[9, 0, 8]], [[9]]]]

set_option maxHeartbeats 0 in
/-- The coordinator trace certifies complete mobility of four labels. -/
theorem completeB : CompleteTrace edgesB traceB :=
  certificate (d := distB) (paths := pathsB) rfl
    (rows_of_check (by decide)) (rows_of_check (by decide))
    (by decide) (by decide) (by decide)

/-- Full four-label trace from the coordinator replay. -/
def traceC : List Config := [
  (0, 1, 2, 3), (0, 9, 2, 3), (0, 9, 6, 3), (0, 4, 6, 3), (0, 2, 6, 3),
  (9, 2, 6, 3), (1, 2, 6, 3), (9, 2, 6, 3), (9, 8, 6, 3), (4, 8, 6, 3),
  (4, 0, 6, 3), (2, 0, 6, 3), (4, 0, 6, 3), (4, 8, 6, 3), (4, 8, 6, 7),
  (4, 8, 6, 0), (3, 8, 6, 0), (5, 8, 6, 0), (3, 8, 6, 0), (4, 8, 6, 0),
  (4, 8, 6, 9), (4, 8, 7, 9), (2, 8, 7, 9), (6, 8, 7, 9), (6, 8, 3, 9),
  (7, 8, 3, 9), (7, 2, 3, 9), (0, 2, 3, 9), (8, 2, 3, 9), (8, 2, 7, 9),
  (8, 4, 7, 9), (8, 3, 7, 9), (8, 5, 7, 9), (8, 3, 7, 9), (8, 4, 7, 9),
  (8, 2, 7, 9), (8, 6, 7, 9), (8, 6, 3, 9), (8, 7, 3, 9), (8, 6, 3, 9),
  (8, 6, 7, 9), (8, 6, 7, 4), (8, 6, 0, 4), (8, 6, 9, 4), (8, 6, 1, 4),
  (8, 6, 9, 4), (8, 6, 9, 3), (8, 6, 4, 3), (8, 6, 4, 7), (8, 6, 4, 0),
  (8, 6, 3, 0), (8, 6, 5, 0), (8, 6, 3, 0), (8, 6, 4, 0), (8, 6, 4, 7),
  (8, 6, 4, 3), (0, 6, 4, 3), (0, 6, 2, 3), (0, 6, 8, 3), (0, 6, 8, 4),
  (7, 6, 8, 4), (7, 6, 8, 9), (7, 6, 8, 1), (3, 6, 8, 1), (3, 6, 0, 1),
  (3, 6, 0, 9), (3, 6, 0, 4), (3, 6, 0, 2), (3, 6, 0, 4), (3, 6, 8, 4),
  (7, 6, 8, 4), (0, 6, 8, 4), (0, 6, 8, 3), (0, 6, 8, 5), (9, 6, 8, 5),
  (9, 2, 8, 5), (9, 2, 8, 3), (9, 2, 8, 7), (9, 4, 8, 7), (9, 4, 8, 6),
  (9, 3, 8, 6), (9, 3, 0, 6), (9, 3, 0, 2), (9, 3, 7, 2), (9, 3, 7, 8)]

private def distC : Distances := table 0 #[
  #[0, 2, 2, 2, 2, 3, 2, 1, 1, 1],
  #[2, 0, 3, 3, 2, 4, 4, 3, 3, 1],
  #[2, 3, 0, 2, 1, 3, 1, 2, 1, 2],
  #[2, 3, 2, 0, 1, 1, 2, 1, 3, 2],
  #[2, 2, 1, 1, 0, 2, 2, 2, 2, 1],
  #[3, 4, 3, 1, 2, 0, 3, 2, 4, 3],
  #[2, 4, 1, 2, 2, 3, 0, 1, 2, 3],
  #[1, 3, 2, 1, 2, 2, 1, 0, 2, 2],
  #[1, 3, 1, 3, 2, 4, 2, 2, 0, 2],
  #[1, 1, 2, 2, 1, 3, 3, 2, 2, 0]]

/-- Full shortest vertex sequences, indexed by source and destination. -/
private def pathsC : Paths := table [] #[
  #[[[0]], [[0, 9, 1]], [[0, 8, 2]], [[0, 7, 3]], [[0, 9, 4]], [[0, 7, 3, 5]], [[0, 7, 6]], [[0, 7]], [[0, 8]], [[0, 9]]],
  #[[[1, 9, 0]], [[1]], [[1, 9, 4, 2]], [[1, 9, 4, 3]], [[1, 9, 4]], [[1, 9, 4, 3, 5]], [[1, 9, 0, 7, 6], [1, 9, 4, 2, 6]], [[1, 9, 0, 7]], [[1, 9, 0, 8]], [[1, 9]]],
  #[[[2, 8, 0]], [[2, 4, 9, 1]], [[2]], [[2, 4, 3]], [[2, 4]], [[2, 4, 3, 5]], [[2, 6]], [[2, 6, 7]], [[2, 8]], [[2, 4, 9]]],
  #[[[3, 7, 0]], [[3, 4, 9, 1]], [[3, 4, 2]], [[3]], [[3, 4]], [[3, 5]], [[3, 7, 6]], [[3, 7]], [[3, 4, 2, 8], [3, 7, 0, 8]], [[3, 4, 9]]],
  #[[[4, 9, 0]], [[4, 9, 1]], [[4, 2]], [[4, 3]], [[4]], [[4, 3, 5]], [[4, 2, 6]], [[4, 3, 7]], [[4, 2, 8]], [[4, 9]]],
  #[[[5, 3, 7, 0]], [[5, 3, 4, 9, 1]], [[5, 3, 4, 2]], [[5, 3]], [[5, 3, 4]], [[5]], [[5, 3, 7, 6]], [[5, 3, 7]], [[5, 3, 4, 2, 8], [5, 3, 7, 0, 8]], [[5, 3, 4, 9]]],
  #[[[6, 7, 0]], [[6, 2, 4, 9, 1], [6, 7, 0, 9, 1]], [[6, 2]], [[6, 7, 3]], [[6, 2, 4]], [[6, 7, 3, 5]], [[6]], [[6, 7]], [[6, 2, 8]], [[6, 2, 4, 9], [6, 7, 0, 9]]],
  #[[[7, 0]], [[7, 0, 9, 1]], [[7, 6, 2]], [[7, 3]], [[7, 3, 4]], [[7, 3, 5]], [[7, 6]], [[7]], [[7, 0, 8]], [[7, 0, 9]]],
  #[[[8, 0]], [[8, 0, 9, 1]], [[8, 2]], [[8, 0, 7, 3], [8, 2, 4, 3]], [[8, 2, 4]], [[8, 0, 7, 3, 5], [8, 2, 4, 3, 5]], [[8, 2, 6]], [[8, 0, 7]], [[8]], [[8, 0, 9]]],
  #[[[9, 0]], [[9, 1]], [[9, 4, 2]], [[9, 4, 3]], [[9, 4]], [[9, 4, 3, 5]], [[9, 0, 7, 6], [9, 4, 2, 6]], [[9, 0, 7]], [[9, 0, 8]], [[9]]]]

set_option maxHeartbeats 0 in
/-- The coordinator trace certifies complete mobility of four labels. -/
theorem completeC : CompleteTrace edgesC traceC :=
  certificate (d := distC) (paths := pathsC) rfl
    (rows_of_check (by decide)) (rows_of_check (by decide))
    (by decide) (by decide) (by decide)

end CompleteMobileCertificate
