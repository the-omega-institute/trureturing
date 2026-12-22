/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/CompactBfs
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin.normalizedMargin_of_compact; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005.witness0
   digest: Check breadth-first distance and multiplicity rows against the graph. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.GeodesicWitness

namespace MostafaCompact

open MostafaGeodesicWitness MostafaSparseGeodesics

abbrev Entry := Nat × Nat
abbrev Adjacency := List (List Nat)
abbrev Row := List Entry
abbrev Witness := List Row

def adjData {n : Nat} (a : Vector (List (Fin n)) n) : Adjacency :=
  a.toList.map (List.map Fin.val)

def witnessData {n : Nat} (w : Vector (Vector Entry n) n) : Witness :=
  w.toList.map Vector.toList

def entry (row : Row) (j : Nat) : Entry := row.getD j (0, 0)

def previousCount (row : Row) (d : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    (if (entry row j).1 + 1 == d then (entry row j).2 else 0) +
      previousCount row d js

def rowCheck (n root : Nat) (adj : Adjacency) (row : Row) : Bool :=
  entry row root == (0, 1) &&
    (List.range n).all fun j =>
      let (d, c) := entry row j
      let neighbors := adj.getD j []
      (d < n) && (0 < c) && (d != 0 || j == root) &&
        neighbors.all (fun p => d ≤ (entry row p).1 + 1) &&
        (j == root || previousCount row d neighbors == c)

def bfsCheck (n : Nat) (adj : Adjacency) (w : Witness) : Bool :=
  (List.range n).all fun root => rowCheck n root adj (w.getD root [])

private theorem getD_map_fin {α β : Type} (xs : Vector α n) (f : α → β)
    (j : Fin n) (fallback : β) :
    (xs.toList.map f).getD j.val fallback = f (xs.get j) := by
  simp [List.getD_eq_getElem?_getD, j.isLt, Vector.get]

@[simp] theorem adjData_get {n : Nat} (a : Vector (List (Fin n)) n) (j : Fin n) :
    (adjData a).getD j.val [] = (a.get j).map Fin.val :=
  getD_map_fin a _ j []

@[simp] theorem witnessData_get {n : Nat} (w : Vector (Vector Entry n) n) (j : Fin n) :
    (witnessData w).getD j.val [] = (w.get j).toList :=
  getD_map_fin w _ j []

@[simp] theorem entry_get {n : Nat} (r : Vector Entry n) (j : Fin n) :
    entry r.toList j.val = r.get j := by
  simp [entry, List.getD_eq_getElem?_getD, j.isLt, Vector.get]

private theorem previousCount_eq {n : Nat} (r : Vector Entry n) (d : Nat)
    (js : List (Fin n)) :
    previousCount r.toList d (js.map Fin.val) =
      (js.map (fun p => if (r.get p).1 + 1 = d then (r.get p).2 else 0)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [previousCount, ih]

theorem rowCheck_sound {n : Nat} (adj : Vector (List (Fin n)) n)
    (row : Vector Entry n) (root : Fin n)
    (h : rowCheck n root.val (adjData adj) row.toList = true) :
    distancesRowValid adj root row := by
  simp only [rowCheck, Bool.and_eq_true, beq_iff_eq, entry_get] at h
  refine ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, ?_⟩
  intro j
  have hj := List.all_eq_true.mp h.2 j.val (List.mem_range.mpr j.isLt)
  simp only [entry_get, adjData_get, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, previousCount_eq] at hj
  rcases hj with ⟨⟨⟨⟨hd, hc⟩, hz⟩, he⟩, hw⟩
  refine ⟨hd, hc, ?_, ?_, ?_⟩
  · intro h0
    exact Fin.ext (hz.resolve_left (fun hne => hne h0))
  · intro p hp
    have hb := List.all_eq_true.mp he p.val (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simpa only [entry_get, decide_eq_true_eq] using hb
  · intro hne
    exact hw.resolve_left (fun h => hne (Fin.ext h))

theorem bfsCheck_sound {n : Nat} (adj : Vector (List (Fin n)) n)
    (tab : Vector (Vector Entry n) n)
    (h : bfsCheck n (adjData adj) (witnessData tab) = true) :
    geodesicTableFrom adj = tab.map (fun row => row.map some) := by
  apply geodesicTableFrom_eq_witness
  apply List.all_eq_true.mpr
  intro root _
  apply decide_eq_true
  apply rowCheck_sound
  have hr := List.all_eq_true.mp h root.val (List.mem_range.mpr root.isLt)
  simpa only [witnessData_get] using hr

end MostafaCompact
