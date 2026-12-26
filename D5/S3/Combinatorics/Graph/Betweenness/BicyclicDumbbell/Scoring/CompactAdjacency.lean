/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/CompactAdjacency
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/ScoreRanges.scoresOn_cons_of_compact; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At0N2.vertices0
   digest: Prove the compact edge and vertex order certificate yields the indexed adjacency. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.IndexedAdjacency

namespace MostafaCompact

open MostafaSubdivision MostafaSparseGeodesics

def vertexKey {k m : Nat} (c : Code k m) : c.Vertex → Nat
  | Sum.inl i => 2 * i.val
  | Sum.inr ⟨i, j⟩ => 2 * Nat.pair i.val j.val + 1

def increasing : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x < y) && increasing xs

private theorem increasing_sound {xs : List Nat} (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    exact .cons (fun y hy => of_decide_eq_true (List.all_eq_true.mp hh.1 y hy)) (ih hh.2)

private theorem vertexVector_of_pairwise {V : Type} [Fintype V] [LinearOrder V]
    (vs : Vector V (Fintype.card V)) (hLT : vs.toList.Pairwise (· < ·)) :
    vertexVector V = vs := by
  have hn : vs.toList.Nodup := hLT.nodup
  have hu : vs.toList.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn, Vector.length_toList]
  apply Vector.toList_inj.mp
  have hs := (List.toFinset_sort (α := V) (· ≤ ·) hn).mpr (hLT.imp le_of_lt)
  rw [hu] at hs
  simpa [vertexVector] using hs

theorem vertexVector_of_increasing {k m : Nat} (c : Code k m)
    (vs : Vector c.Vertex (Fintype.card c.Vertex))
    (h : increasing (vs.toList.map (vertexKey c)) = true) :
    letI := MostafaLeaf.codeOrder c
    vertexVector c.Vertex = vs := by
  let := MostafaLeaf.codeOrder c
  apply vertexVector_of_pairwise
  exact (List.pairwise_map (R := fun a b : Nat => a < b) (f := vertexKey c)).mp
    (increasing_sound h)

open MostafaIndexedAdjacency

private theorem vertexKey_injective {k m : Nat} (c : Code k m) :
    Function.Injective (vertexKey c) := by
  intro u v h
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp only [vertexKey] at h
      congr 1
      apply Fin.ext
      omega
    | inr j =>
      simp only [vertexKey] at h
      omega
  | inr i =>
    cases v with
    | inl j =>
      simp only [vertexKey] at h
      omega
    | inr j =>
      simp only [vertexKey] at h
      have hp : Nat.pair i.1.val i.2.val = Nat.pair j.1.val j.2.val := by omega
      have hp' := Nat.pair_eq_pair.mp hp
      have hi : i.1 = j.1 := Fin.ext hp'.1
      cases i with
      | mk i i' =>
        cases j with
        | mk j j' =>
          dsimp at hi hp'
          subst j
          have hj : i' = j' := Fin.ext hp'.2
          subst j'
          rfl

private def neighborKeys (v : Nat) (edges : List (Nat × Nat)) : List Nat :=
  edges.filterMap fun (a, b) =>
    if a = v then some b else if b = v then some a else none

private theorem mem_neighborKeys {u v : Nat} {edges : List (Nat × Nat)} :
    u ∈ neighborKeys v edges ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  simp only [neighborKeys, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, h, hab⟩
    by_cases ha : a = v
    · simp [ha] at hab
      exact Or.inr (by simpa [ha, hab] using h)
    · by_cases hb : b = v
      · simp [ha, hb] at hab
        exact Or.inl (by simpa [hb, hab] using h)
      · simp [ha, hb] at hab
  · rintro (h | h)
    · exact ⟨(u, v), h, by by_cases huv : u = v <;> simp [huv]⟩
    · exact ⟨(v, u), h, by simp⟩

/-- Collect neighbor keys for each target and filter indices in their original order. -/
def keyedPredecessors {k m : Nat} (c : Code k m)
    (vs : Vector c.Vertex (Fintype.card c.Vertex))
    (es : List (c.Vertex × c.Vertex)) :
    Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex) :=
  let keys := vs.map (vertexKey c)
  let edges := es.map (fun (u, v) => (vertexKey c u, vertexKey c v))
  let js := List.finRange (Fintype.card c.Vertex)
  Vector.ofFn fun t =>
    let v := keys.get t
    let neighbors := neighborKeys v edges
    js.filter fun s =>
      let u := keys.get s
      u != v && neighbors.contains u

/-- The keyed computation yields the same ordered predecessor lists for every input. -/
theorem keyedPredecessors_eq {k m : Nat} (c : Code k m)
    (vs : Vector c.Vertex (Fintype.card c.Vertex)) (es : List (c.Vertex × c.Vertex)) :
    keyedPredecessors c vs es = predecessorsFrom c vs es := by
  have hi := vertexKey_injective c
  have he (u v : c.Vertex) : (vertexKey c u, vertexKey c v) ∈
      es.map (fun (a, b) => (vertexKey c a, vertexKey c b)) ↔ (u, v) ∈ es := by
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hm, heq⟩ := List.mem_map.mp h
      replace heq := Prod.mk.inj heq
      simpa [hi heq.1, hi heq.2] using hm
    · intro h
      exact List.mem_map.mpr ⟨(u, v), h, rfl⟩
  apply Vector.ext
  intro j hj
  change (keyedPredecessors c vs es).get ⟨j, hj⟩ = (predecessorsFrom c vs es).get ⟨j, hj⟩
  simp only [keyedPredecessors, predecessorsFrom, Vector.get_ofFn, Vector.get_map]
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem, mem_neighborKeys,
    decide_eq_true_eq, hi.ne_iff, he]

theorem predecessors_check_of_keyed {k m : Nat} (c : Code k m)
    (vs : Vector c.Vertex (Fintype.card c.Vertex))
    (es : List (c.Vertex × c.Vertex))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (h : ((keyedPredecessors c vs es).toList == adj.toList) = true) :
    ((predecessorsFrom c vs es).toList == adj.toList) = true := by
  rwa [keyedPredecessors_eq] at h


end MostafaCompact
