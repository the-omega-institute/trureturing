/- GID: D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Compositions/PrellbergElevenPart.composition_identity; instance=D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.checked
   digest: Saturated ribbons partition the nonempty proper subsets of an eleven-slot block. -/

import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists

/-! The local strict-cut ribbons used in the eleven-part Gaussian quotient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergElevenPartRibbons

private abbrev Vertex := List ℕ
private abbrev Ribbon := List Vertex

/-- The starting cuts and the zero-based indices of the successive unit increments. -/
private def decode (start : Vertex) (moves : List ℕ) : Ribbon :=
  moves.scanl (fun cuts i => cuts.modify i (· + 1)) start

private def baseRows : ℕ → List Ribbon
  | 1 =>
    [decode [0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | 2 =>
    [decode [0, 1] [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     decode [0, 3] [1, 0, 1, 0, 1, 0, 1, 0, 0, 0],
     decode [0, 5] [1, 0, 1, 0, 1, 0, 0, 0, 0, 0],
     decode [0, 7] [1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     decode [0, 9] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | 3 =>
    [decode [0, 1, 2] [2, 1, 2, 2, 2, 1, 0, 0, 1, 1],
     decode [0, 1, 4] [2, 2, 2, 1, 1, 0, 0, 1, 0, 2],
     decode [0, 1, 8] [2, 2, 1, 0, 1, 0, 1, 0, 1, 0],
     decode [0, 2, 8] [2, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     decode [0, 3, 4] [2, 1, 2, 1, 2, 1, 0, 0, 2, 0],
     decode [0, 3, 8] [2, 1, 0, 2, 1, 0, 1, 0, 0, 0],
     decode [0, 3, 10] [1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
     decode [0, 4, 7] [2, 1, 1, 0, 1, 0, 0, 0, 0, 0],
     decode [0, 5, 9] [1, 0, 1, 0, 1, 0, 0, 0, 0, 0],
     decode [0, 7, 8] [2, 1, 0, 2, 0, 0, 0, 0, 0, 0],
     decode [0, 7, 10] [1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     decode [1, 2, 3] [2, 2, 1, 1, 2, 1, 2, 0, 0, 1],
     decode [1, 2, 6] [2, 2, 1, 0, 1, 1, 0, 0, 1, 0],
     decode [1, 3, 4] [0, 2, 1, 0, 2, 1, 0, 2, 1, 0],
     decode [1, 4, 7] [2, 1, 2, 0, 1, 0, 1, 0, 0, 0]]
  | 4 =>
    [decode [0, 1, 2, 3] [3, 2, 1, 0, 3, 2, 1, 0, 3, 3],
     decode [0, 1, 2, 5] [3, 2, 2, 3, 3, 2, 2, 2, 1, 0],
     decode [0, 1, 2, 7] [2, 1, 2, 3, 2, 3, 3, 2, 2, 0],
     decode [0, 1, 2, 8] [3, 3, 2, 2, 2, 2, 2, 2, 2, 1],
     decode [0, 1, 3, 5] [2, 1, 1, 3, 2, 1, 0, 0, 0, 3],
     decode [0, 1, 3, 8] [1, 3, 3, 2, 1, 0, 0, 2, 2, 2],
     decode [0, 1, 3, 9] [2, 2, 2, 2, 1, 0, 2, 1, 1, 0],
     decode [0, 1, 5, 6] [3, 2, 1, 1, 1, 1, 3, 2, 1, 0],
     decode [0, 1, 8, 9] [1, 1, 3, 1, 1, 2, 1, 1, 1, 0],
     decode [0, 2, 3, 5] [3, 0, 3, 3, 3, 3, 2, 2, 2, 1],
     decode [0, 2, 4, 6] [0, 2, 3, 3, 3, 1, 1, 2, 2, 3],
     decode [0, 2, 4, 9] [1, 2, 3, 0, 1, 2, 0, 1, 2, 1],
     decode [0, 2, 5, 6] [3, 1, 1, 3, 3, 2, 1, 2, 1, 2],
     decode [0, 2, 6, 8] [1, 1, 2, 0, 1, 0, 1, 3, 0, 0],
     decode [0, 2, 6, 9] [1, 3, 2, 1, 1, 1, 2, 1, 0, 0],
     decode [0, 2, 8, 10] [0, 2, 1, 0, 1, 0, 1, 0, 1, 0],
     decode [0, 3, 4, 7] [3, 2, 0, 1, 2, 1, 3, 2, 1, 2],
     decode [0, 3, 7, 8] [3, 1, 2, 1, 0, 0, 1, 0, 0, 0],
     decode [0, 3, 9, 10] [1, 0, 1, 0, 1, 0, 1, 1, 0, 0],
     decode [0, 4, 5, 10] [2, 1, 0, 2, 1, 2, 2, 1, 0, 1],
     decode [0, 7, 8, 9] [0, 0, 0, 0, 0, 0, 3, 2, 1, 0],
     decode [1, 2, 4, 7] [3, 3, 1, 0, 2, 1, 3, 0, 2, 1],
     decode [1, 2, 6, 7] [1, 0, 3, 1, 0, 1, 3, 0, 3, 2],
     decode [1, 2, 6, 8] [3, 1, 0, 1, 2, 3, 0, 1, 1, 0],
     decode [1, 3, 4, 6] [2, 0, 3, 1, 2, 0, 1, 0, 3, 2],
     decode [1, 3, 4, 7] [3, 0, 2, 1, 0, 3, 2, 2, 2, 1],
     decode [1, 3, 5, 7] [1, 2, 1, 0, 3, 3, 2, 0, 0, 2],
     decode [1, 3, 6, 8] [2, 0, 1, 0, 1, 1, 0, 0, 3, 3],
     decode [1, 3, 7, 9] [3, 2, 1, 1, 0, 1, 0, 1, 0, 2],
     decode [2, 3, 7, 9] [2, 3, 1, 0, 1, 0, 1, 0, 1, 2]]
  | 5 =>
    [decode [0, 1, 2, 3, 4] [4, 3, 2, 1, 0, 4, 3, 2, 1, 0],
     decode [0, 1, 2, 3, 6] [4, 4, 4, 4, 3, 3, 3, 3, 3, 3],
     decode [0, 1, 2, 4, 6] [4, 3, 3, 2, 1, 2, 4, 1, 3, 0],
     decode [0, 1, 2, 4, 8] [2, 1, 0, 4, 4, 3, 3, 3, 3, 3],
     decode [0, 1, 2, 4, 9] [2, 3, 2, 3, 2, 4, 1, 0, 1, 1],
     decode [0, 1, 2, 5, 6] [2, 2, 4, 3, 2, 1, 1, 1, 4, 3],
     decode [0, 1, 2, 5, 8] [4, 3, 3, 3, 2, 1, 0, 2, 1, 2],
     decode [0, 1, 2, 6, 8] [2, 2, 2, 1, 1, 3, 0, 1, 2, 1],
     decode [0, 1, 2, 7, 8] [2, 2, 1, 2, 2, 1, 1, 1, 4, 3],
     decode [0, 1, 3, 4, 6] [4, 3, 4, 1, 0, 4, 2, 4, 3, 3],
     decode [0, 1, 3, 4, 10] [3, 2, 1, 1, 3, 2, 1, 3, 2, 1],
     decode [0, 1, 3, 6, 9] [1, 2, 3, 1, 0, 0, 3, 2, 2, 2],
     decode [0, 1, 3, 6, 10] [2, 3, 2, 1, 0, 3, 1, 2, 3, 1],
     decode [0, 1, 3, 7, 9] [4, 3, 3, 1, 2, 0, 2, 2, 2, 2],
     decode [0, 1, 4, 5, 8] [1, 1, 0, 0, 4, 4, 3, 2, 1, 0],
     decode [0, 1, 4, 7, 9] [3, 4, 2, 2, 3, 2, 2, 1, 1, 1],
     decode [0, 1, 4, 9, 10] [2, 1, 2, 2, 1, 1, 0, 1, 1, 0],
     decode [0, 1, 5, 7, 8] [4, 3, 1, 0, 2, 1, 1, 1, 0, 2],
     decode [0, 1, 6, 7, 8] [4, 3, 1, 4, 0, 2, 1, 3, 2, 1],
     decode [0, 1, 6, 7, 10] [1, 1, 0, 0, 3, 2, 3, 2, 1, 0],
     decode [0, 1, 7, 8, 9] [1, 0, 1, 1, 1, 4, 1, 0, 0, 0],
     decode [0, 1, 7, 8, 10] [1, 1, 1, 1, 1, 3, 2, 1, 0, 0],
     decode [0, 2, 3, 4, 6] [3, 2, 1, 4, 0, 0, 3, 2, 1, 0],
     decode [0, 2, 3, 4, 7] [0, 3, 3, 4, 3, 4, 2, 2, 2, 4],
     decode [0, 2, 3, 4, 9] [4, 3, 3, 2, 3, 1, 3, 3, 2, 1],
     decode [0, 2, 3, 5, 7] [2, 0, 3, 2, 4, 4, 1, 3, 1, 3],
     decode [0, 2, 3, 5, 9] [2, 1, 3, 2, 1, 3, 2, 3, 4, 1],
     decode [0, 2, 3, 6, 8] [3, 4, 4, 3, 2, 0, 1, 0, 2, 1],
     decode [0, 2, 4, 8, 9] [1, 2, 2, 2, 1, 1, 1, 0, 0, 0],
     decode [0, 2, 5, 6, 9] [3, 1, 4, 0, 1, 2, 0, 0, 1, 3],
     decode [0, 2, 5, 8, 10] [1, 2, 3, 1, 1, 2, 2, 0, 1, 0],
     decode [0, 2, 6, 7, 9] [1, 0, 1, 1, 4, 3, 3, 0, 0, 0],
     decode [0, 3, 4, 6, 7] [0, 2, 1, 4, 4, 0, 0, 3, 2, 1],
     decode [0, 4, 5, 8, 9] [4, 0, 2, 2, 0, 1, 0, 0, 3, 1],
     decode [1, 2, 3, 6, 9] [2, 1, 0, 2, 3, 2, 1, 3, 4, 1],
     decode [1, 2, 4, 5, 8] [3, 3, 2, 2, 1, 0, 1, 1, 4, 4],
     decode [1, 3, 4, 5, 9] [4, 3, 3, 0, 2, 1, 0, 3, 2, 2],
     decode [1, 3, 4, 6, 8] [2, 0, 1, 0, 3, 2, 1, 0, 4, 4],
     decode [1, 3, 4, 9, 10] [2, 1, 0, 0, 2, 2, 1, 1, 2, 1],
     decode [2, 3, 4, 6, 8] [3, 2, 1, 4, 3, 0, 2, 1, 0, 4],
     decode [2, 3, 4, 9, 10] [2, 2, 1, 2, 1, 2, 0, 0, 1, 1],
     decode [2, 4, 7, 8, 9] [0, 1, 0, 1, 0, 4, 3, 2, 1, 0]]
  | _ => []

private def reflectedComplement (u : Vertex) : Vertex :=
  (List.range 11).filter (fun i => !(u.contains (10 - i)))

private def rows (a : ℕ) : List Ribbon :=
  if a ≤ 5 then baseRows a else (baseRows (11 - a)).map (List.map reflectedComplement)

private def Cover (u v : Vertex) : Prop :=
  (∀ w ∈ u.zip v, w.1 ≤ w.2) ∧ v.sum = u.sum + 1

private instance (u v : Vertex) : Decidable (Cover u v) := by
  unfold Cover
  infer_instance

private def Checked (a : ℕ) : Prop :=
  List.insertionSort (fun u v : Vertex => u.lex v = true) (rows a).flatten =
      List.insertionSort (fun u v : Vertex => u.lex v = true) ((List.range 11).sublistsLen a) ∧
    ∀ path ∈ rows a, path.length = 11 ∧ path.IsChain Cover

private instance (a : ℕ) : Decidable (Checked a) := by
  unfold Checked
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
-- Kernel replay sorts the decoded vertices in each of the ten shapes.
private theorem checked (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 10) : Checked a := by
  interval_cases a <;> decide +kernel

private theorem local_perm {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 10) :
    (rows a).flatten.Perm ((List.range 11).sublistsLen a) := by
  have h := (checked a ha hb).1
  have hp := (List.perm_insertionSort (fun u v : Vertex => u.lex v = true) (rows a).flatten).symm
  rw [h] at hp
  exact hp.trans (List.perm_insertionSort _ _)

def Local (a : ℕ) (u : Vertex) : Prop :=
  u.length = a ∧ u.Pairwise (· < ·) ∧ ∀ i ∈ u, i < 11

private theorem local_iff {a : ℕ} {u : Vertex} :
    u ∈ (List.range 11).sublistsLen a ↔ Local a u := by
  rw [List.mem_sublistsLen]
  constructor
  · rintro ⟨hs, hl⟩
    exact ⟨hl, List.pairwise_lt_range.sublist hs, fun i hi => List.mem_range.mp (hs.subset hi)⟩
  · rintro ⟨hl, hp, hb⟩
    have hsub := List.subperm_of_subset (hp.imp (fun h => Nat.ne_of_lt h))
      (fun i hi => List.mem_range.mpr (hb i hi))
    exact ⟨List.sublist_of_subperm_of_pairwise hsub
      (hp.imp (fun h => Nat.le_of_lt h)) (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)), hl⟩

private theorem row_length {a : ℕ} {path : Ribbon} (ha : 1 ≤ a) (hb : a ≤ 10)
    (hp : path ∈ rows a) : path.length = 11 :=
  ((checked a ha hb).2 path hp).1

private theorem row_vertex {a : ℕ} {path : Ribbon} {u : Vertex} (ha : 1 ≤ a) (hb : a ≤ 10)
    (hp : path ∈ rows a) (hu : u ∈ path) : Local a u :=
  local_iff.mp ((local_perm ha hb).mem_iff.mp (List.mem_flatten.mpr ⟨path, hp, hu⟩))

private theorem row_unique {a : ℕ} {p q : Ribbon} {u : Vertex} (ha : 1 ≤ a) (hb : a ≤ 10)
    (hp : p ∈ rows a) (hq : q ∈ rows a) (hup : u ∈ p) (huq : u ∈ q) : p = q := by
  have hd := ((local_perm ha hb).nodup_iff.mpr
    (List.nodup_sublistsLen a List.nodup_range))
  have hpair := (List.nodup_flatten.mp hd).2
  generalize rows a = paths at hp hq hpair
  induction paths with
  | nil => simp at hp
  | cons r rest ih =>
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp hp with he | hp
    · subst p
      rcases List.mem_cons.mp hq with he | hq
      · exact he.symm
      · exact False.elim (hpair.1 q hq hup huq)
    · rcases List.mem_cons.mp hq with he | hq
      · subst q
        exact False.elim (hpair.1 p hp huq hup)
      · exact ih hp hq hpair.2

def localPath (u : Vertex) : Ribbon :=
  ((rows u.length).find? (fun path => path.contains u)).getD []

private theorem localPath_spec {a : ℕ} {u : Vertex} (ha : 1 ≤ a) (hb : a ≤ 10)
    (hu : Local a u) : localPath u ∈ rows a ∧ u ∈ localPath u := by
  have hm := (local_perm ha hb).mem_iff.mpr (local_iff.mpr hu)
  obtain ⟨path, hp, hup⟩ := List.mem_flatten.mp hm
  unfold localPath
  rw [hu.1]
  cases he : (rows a).find? (fun path => path.contains u) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp he) path hp (List.contains_iff_mem.mpr hup))
  | some path =>
    have hm := List.find?_some (p := fun v : Ribbon => v.contains u) he
    exact ⟨List.mem_of_find?_eq_some he, List.contains_iff_mem.mp hm⟩

private theorem localPath_eq {a : ℕ} {u : Vertex} {path : Ribbon}
    (ha : 1 ≤ a) (hb : a ≤ 10) (hp : path ∈ rows a) (hu : u ∈ path) :
    localPath u = path := by
  obtain ⟨hs, hus⟩ := localPath_spec ha hb (row_vertex ha hb hp hu)
  exact row_unique ha hb hs hp hus hu

private theorem row_rank {a : ℕ} {path : Ribbon} (ha : 1 ≤ a) (hb : a ≤ 10)
    (hp : path ∈ rows a) (j : ℕ) (hj : j < path.length) :
    path[j].sum = (path.headD []).sum + j := by
  induction j with
  | zero =>
    cases path with
    | nil => simp at hj
    | cons x xs => simp
  | succ j ih =>
    have ht := (List.isChain_iff_getElem.mp ((checked a ha hb).2 path hp).2 j hj).2
    rw [ht, ih (by omega), Nat.add_assoc]


/-- The checked ribbon through a local vertex, with its classifier and rank laws. -/
structure LocalRibbon (a : ℕ) (u : List ℕ) where
  path : List (List ℕ)
  length_eq : path.length = 11
  mem : u ∈ path
  valid : ∀ v ∈ path, Local a v
  stable : ∀ v ∈ path, localPath v = path
  rank_eq : ∀ (j : ℕ) (hj : j < path.length), path[j].sum = (path.headD []).sum + j

/-- Replay and select for a nonempty proper subset of the block. -/
def localRibbon {a : ℕ} {u : List ℕ} (ha : 1 ≤ a) (hb : a ≤ 10)
    (hu : Local a u) : LocalRibbon a u := by
  let hp := (localPath_spec ha hb hu).1
  exact ⟨localPath u, row_length ha hb hp, (localPath_spec ha hb hu).2,
    fun _ => row_vertex ha hb hp, fun _ => localPath_eq ha hb hp, row_rank ha hb hp⟩

end D5.S3.Combinatorics.Compositions.PrellbergElevenPartRibbons
