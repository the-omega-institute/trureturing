/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/GeodesicWitness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove the local shortest-distance and walk-count witness conditions determine the geodesic table. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.SparseRemaining

namespace MostafaGeodesicWitness

open MostafaSparseGeodesics
open private nextRow rows count firstHit from D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.MostafaSparseGeodesics

def distancesRowValid {n : ℕ} (adj : Vector (List (Fin n)) n) (root : Fin n)
    (row : Vector (ℕ × ℕ) n) : Prop :=
  let d := fun j => (row.get j).1
  let w := fun j => (row.get j).2
  d root = 0 ∧ w root = 1 ∧
  ∀ j, d j < n ∧ 0 < w j ∧
    (d j = 0 → j = root) ∧
    (∀ p ∈ adj.get j, d j ≤ d p + 1) ∧
    (j ≠ root → ((adj.get j).map (fun p => if d p + 1 = d j then w p else 0)).sum = w j)

instance {n : ℕ} (adj : Vector (List (Fin n)) n) (root : Fin n)
    (row : Vector (ℕ × ℕ) n) : Decidable (distancesRowValid adj root row) := by
  unfold distancesRowValid
  dsimp only
  infer_instance

private theorem scan_count_zero_or_exact {n : ℕ} (adj : Vector (List (Fin n)) n)
    (root : Fin n) (row : Vector (ℕ × ℕ) n) (hv : distancesRowValid adj root row)
    (t : ℕ) (ht : t < n) (j : Fin n) :
    (t < (row.get j).1 → count (rows adj root) j t = 0) ∧
    (t = (row.get j).1 → count (rows adj root) j t = (row.get j).2) := by
  let d := fun j => (row.get j).1
  let w := fun j => (row.get j).2
  change (t < d j → count (rows adj root) j t = 0) ∧
    (t = d j → count (rows adj root) j t = w j)
  have hc : ∀ t < n, ∀ j,
      count (rows adj root) j t =
        ((List.replicate t ()).foldl (fun r _ => nextRow adj r)
          (Vector.ofFn fun p => if root = p then 1 else 0)).get j := by
    intro t ht j
    have hh : t < (rows adj root).length := by simp [rows]; omega
    simp only [count, getElem?_pos (rows adj root) t hh]
    unfold rows at hh ⊢
    dsimp only at hh ⊢
    simp only [List.getElem_scanl, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt ht)]
  rw [hc t ht]
  obtain ⟨h0, h1, hs⟩ := hv
  change d root = 0 at h0
  change w root = 1 at h1
  induction t generalizing j with
  | zero =>
    simp only [List.replicate_zero, List.foldl_nil, Vector.get_ofFn]
    constructor
    · intro h
      have hj : root ≠ j := by rintro rfl; omega
      simp [hj]
    · intro h
      have hj := (hs j).2.2.1 h.symm
      subst j
      simp [h1]
  | succ t ih =>
    simp only [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
      nextRow, Vector.get_ofFn]
    have hh := hs j
    change d j < n ∧ 0 < w j ∧ (d j = 0 → j = root) ∧
      (∀ p ∈ adj.get j, d j ≤ d p + 1) ∧
      (j ≠ root → ((adj.get j).map (fun p => if d p + 1 = d j then w p else 0)).sum = w j) at hh
    constructor
    · intro h
      apply List.sum_eq_zero_iff_forall_eq_nat.mpr
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp' := hh.2.2.2.1 p hp
      exact (ih (by omega) p).1 (by omega)
    · intro h
      have hj : j ≠ root := by rintro rfl; omega
      rw [← hh.2.2.2.2 hj]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hp' := hh.2.2.2.1 p hp
      split_ifs with hp''
      · exact (ih (by omega) p).2 (by omega)
      · exact (ih (by omega) p).1 (by omega)

private theorem find_range_at (p : ℕ → Bool) (d n : ℕ) (hd : d < n)
    (h : p d = true) (hz : ∀ t < d, p t = false) :
    (List.range n).find? p = some d := by
  have he : n = d + 1 + (n - (d+1)) := by omega
  conv_lhs => rw [he, List.range_add, List.range_succ]
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨h, List.range d, (List.range (n - (d+1))).map (d+1+·), by simp, ?_⟩
  intro t ht
  simp [hz t (List.mem_range.mp ht)]

theorem geodesicTableFrom_eq_witness {n : ℕ} (adj : Vector (List (Fin n)) n)
    (tab : Vector (Vector (ℕ × ℕ) n) n)
    (hv : (List.finRange n).all (fun i => decide (distancesRowValid adj i (tab.get i))) = true) :
    geodesicTableFrom adj = tab.map (fun row => row.map some) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let r : Fin n := ⟨i,hi⟩
  let t : Fin n := ⟨j,hj⟩
  change ((geodesicTableFrom adj).get r).get t = ((tab.map (fun row : Vector (ℕ × ℕ) n => row.map some)).get r).get t
  simp only [geodesicTableFrom, Vector.get_ofFn, Vector.get_map]
  let row := tab.get r
  let d := (row.get t).1
  let w := (row.get t).2
  have hvalid : distancesRowValid adj r row :=
    of_decide_eq_true (List.all_eq_true.mp hv r (List.mem_finRange r))
  have hd : d < n := (hvalid.2.2 t).1
  have hw : 0 < w := (hvalid.2.2 t).2.1
  have he : count (rows adj r) t d = w :=
    (scan_count_zero_or_exact adj r row hvalid d hd t).2 rfl
  have hfind : ((List.range n).find? fun z => decide (0 < count (rows adj r) t z)) =
      some d := by
    apply find_range_at _ d n hd
    · simp [he, hw]
    · intro z hz
      have hzero := (scan_count_zero_or_exact adj r row hvalid z (lt_trans hz hd) t).1 hz
      simp [hzero]
  unfold firstHit
  rw [hfind]
  change some (d, count (rows adj r) t d) = some (row.get t)
  rw [he]

end MostafaGeodesicWitness
