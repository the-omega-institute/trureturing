/- GID: D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/TreeGroupedFillTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick.tree_rectangle_tick_spec; instance=D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick.path_rectangle
   digest: Tree-edge differences and signed line scans retain exact fill ticks. -/

import D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan
import D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

/-! A tree of row differences gives a heterogeneous rectangular table for exact fill ticks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick

open scoped BigOperators
open CompactGroupedFillTick GroupedFillTick MembershipParityFill
open CooperativeFillTime ConvexFillRate OrderedFillProbe ThresholdCoverSearch

namespace TreeCoordinates

structure Tree (m : Nat) where
  parent : Fin m → Fin (m + 1)
  earlier : ∀ j, (parent j).val < j.succ.val

private def restore {m : Nat} (tree : Tree m) (diff : Fin m → Int) (height : Int)
    (j : Fin (m + 1)) : Int :=
  if nonroot : j.val = 0 then height else
    let i : Fin m := ⟨j.val - 1, by have hj := j.isLt; omega⟩
    restore tree diff height (tree.parent i) - 2 * diff i
termination_by j.val
decreasing_by
  have hparent := tree.earlier i
  change (tree.parent i).val < j.val
  change (tree.parent i).val < i.val + 1 at hparent
  have hi : i.val = j.val - 1 := rfl
  omega

private theorem restore_root {m : Nat} (tree : Tree m) (diff : Fin m → Int) (height : Int) :
    restore tree diff height 0 = height := by
  rw [restore]
  rfl

private theorem restore_child {m : Nat} (tree : Tree m) (diff : Fin m → Int) (height : Int)
    (j : Fin m) :
    restore tree diff height j.succ = restore tree diff height (tree.parent j) - 2 * diff j := by
  rw [restore]
  have nonzero : j.succ.val ≠ 0 := by simp
  rw [dite_eq_right nonzero]
  have atChild : (⟨j.succ.val - 1, by simp⟩ : Fin m) = j := Fin.ext (by simp)
  rw [atChild]

private theorem restore_exact {m : Nat} (tree : Tree m) (diff : Fin m → Int)
    (score : Fin (m + 1) → Int) (edges : ∀ j, score (tree.parent j) - score j.succ = 2 * diff j) :
    ∀ j, restore tree diff (score 0) j = score j := by
  let P (i : Nat) := ∀ j : Fin (m + 1), j.val = i → restore tree diff (score 0) j = score j
  have correct (i : Nat) : P i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hj
      refine Fin.cases ?_ (fun child => ?_) j hj
      · intro _
        exact restore_root tree diff (score 0)
      · intro same
        rw [restore_child]
        have earlier := tree.earlier child
        have before : (tree.parent child).val < i := by omega
        rw [ih _ before _ rfl]
        have d := edges child
        omega
  exact fun j => correct j.val j rfl

private theorem same_edges_raise_height {m : Nat} (tree : Tree m) (diff : Fin m → Int) (h a : Int)
    (lower : h ≤ a) (j : Fin (m + 1)) :
    restore tree diff h j ≤ restore tree diff a j := by
  let P (i : Nat) := ∀ j : Fin (m + 1), j.val = i →
    restore tree diff h j ≤ restore tree diff a j
  have correct (i : Nat) : P i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hj
      refine Fin.cases ?_ (fun child => ?_) j hj
      · intro _
        simp only [restore_root]
        exact lower
      · intro same
        simp only [restore_child]
        have earlier := tree.earlier child
        have before : (tree.parent child).val < i := by omega
        exact sub_le_sub_right (ih _ before _ rfl) _
  exact correct j.val j rfl

private def oriented {m : Nat} (c : ScoreColumn m) (j : Fin (m + 1)) : Int :=
  normalizedColumn (asSigned c).orient j

private theorem oriented_sign {m : Nat} (c : ScoreColumn m) (j : Fin (m + 1)) :
    oriented c j = 1 ∨ oriented c j = -1 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [oriented, normalizedColumn]
  · by_cases active : j ∈ (asSigned c).orient.active <;>
      simp [oriented, normalizedColumn, active]

private theorem oriented_root {m : Nat} (c : ScoreColumn m) : oriented c 0 = 1 := rfl

private theorem oriented_apply {m : Nat} (c : ScoreColumn m) (j : Fin (m + 1)) :
    oriented c j = if c.vector 0 = 1 then c.vector j else -c.vector j := by
  rcases c.isSign 0 with base | base
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [oriented, normalizedColumn, base]
    · rcases c.isSign j.succ with sign | sign <;>
        simp [oriented, normalizedColumn, SignedColumn.orient, asSigned, base, sign]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [oriented, normalizedColumn, base]
    · rcases c.isSign j.succ with sign | sign <;>
        simp [oriented, normalizedColumn, SignedColumn.orient, asSigned, base, sign]

private def edgeStep {m : Nat} (tree : Tree m) (c : ScoreColumn m) (j : Fin m) : Int :=
  (oriented c (tree.parent j) - oriented c j.succ) / 2

private theorem edge_step_exact {m : Nat} (tree : Tree m) (c : ScoreColumn m) (j : Fin m) :
    2 * edgeStep tree c j = oriented c (tree.parent j) - oriented c j.succ ∧
    (edgeStep tree c j = 1 ∨ edgeStep tree c j = 0 ∨ edgeStep tree c j = -1) := by
  rcases oriented_sign c (tree.parent j) with left | left <;>
    rcases oriented_sign c j.succ with right | right <;>
    simp [edgeStep, left, right]

private def addCoords {m : Nat} (a b : Fin m → Int) : Fin m → Int := fun j => a j + b j

private theorem restore_add_step {m : Nat} (tree : Tree m) (diff : Fin m → Int)
    (h : Int) (column : ScoreColumn m) (t : Nat) (j : Fin (m + 1)) :
    restore tree (addCoords diff (fun e => (t : Int) * edgeStep tree column e))
      (h + t) j = restore tree diff h j + (t : Int) * oriented column j := by
  let P (i : Nat) := ∀ j : Fin (m + 1), j.val = i →
    restore tree (addCoords diff (fun e => (t : Int) * edgeStep tree column e)) (h + t) j =
      restore tree diff h j + (t : Int) * oriented column j
  have correct (i : Nat) : P i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hj
      refine Fin.cases ?_ (fun child => ?_) j hj
      · intro _
        simp only [restore_root, oriented_root, mul_one]
      · intro same
        rw [restore_child, restore_child]
        have earlier := tree.earlier child
        have before : (tree.parent child).val < i := by omega
        rw [ih _ before _ rfl]
        have step := (edge_step_exact tree column child).1
        simp only [addCoords]
        linear_combination -(t : Int) * step
  exact correct j.val j rfl

private def orientedReach {m : Nat} : List (ScoreColumn m) → (Fin (m + 1) → Int) → Prop
  | [], score => score = 0
  | c :: cs, score => ∃ t : Nat, t ≤ c.cap ∧ orientedReach cs
      (fun j => score j - (t : Int) * oriented c j)

private def signedOffset {m : Nat} (cols : List (ScoreColumn m)) : Fin (m+1) → Int :=
  orientationOffset (cols.map asSigned)

private theorem oriented_iff_normalized {m : Nat} (cols : List (ScoreColumn m))
    (score : Fin (m+1) → Int) :
    orientedReach cols score ↔
      normalizedReachable ((cols.map asSigned).map SignedColumn.orient) score := by
  induction cols generalizing score with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientedReach, List.map_cons, normalizedReachable, ih]
    rfl

private theorem orient_reach_exact {m : Nat} (cols : List (ScoreColumn m))
    (score : Fin (m + 1) → Int) :
    reachable cols score ↔ orientedReach cols (fun j => score j - signedOffset cols j) :=
  (same_reachable cols score).symm.trans ((orientation_exact (cols.map asSigned) score).trans
    ((oriented_iff_normalized cols _).symm))

end TreeCoordinates

open SignedBoxHeightScan TreeCoordinates

private def asColumn {m : Nat} (tree : Tree m) (c : ScoreColumn m) : Column m where
  positive := Finset.univ.filter (fun j => edgeStep tree c j = 1)
  negative := Finset.univ.filter (fun j => edgeStep tree c j = -1)
  capacity := c.cap

private theorem asColumn_step {m : Nat} (tree : Tree m) (c : ScoreColumn m) (j : Fin m) :
    step (asColumn tree c).positive (asColumn tree c).negative j = edgeStep tree c j := by
  rcases (edge_step_exact tree c j).2 with h | h | h <;> simp [step, asColumn, h]

private theorem restore_zero {m : Nat} (tree : Tree m) : restore tree 0 0 = 0 := by
  exact funext (restore_exact tree 0 0 (by simp))

private theorem oriented_has_coords {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m))
    (score : Fin (m + 1) → Int) :
    orientedReach cols score ↔ ∃ d h, rawReach (cols.map (asColumn tree)) d h ∧
      score = restore tree d h := by
  induction cols generalizing score with
  | nil =>
    simp only [orientedReach, List.map_nil, rawReach]
    constructor
    · rintro rfl
      exact ⟨0, 0, ⟨rfl, rfl⟩, (restore_zero tree).symm⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
      exact restore_zero tree
  | cons c cs ih =>
    simp only [orientedReach, List.map_cons, rawReach]
    constructor
    · rintro ⟨t, ht, reach⟩
      obtain ⟨d, h, reached, old⟩ := (ih _).mp reach
      let after := addCoords d (fun j => (t : Int) * edgeStep tree c j)
      have previous : (fun j => after j -
        (t : Int) * step (asColumn tree c).positive (asColumn tree c).negative j) = d := by
        funext j
        rw [asColumn_step]
        simp [after, addCoords]
      refine ⟨after, h + t, ⟨t, ht, h, previous.symm ▸ reached, rfl⟩, ?_⟩
      funext j
      rw [restore_add_step]
      have hj := congrFun old j
      omega
    · rintro ⟨after, _, ⟨t, ht, h, prev, rfl⟩, rfl⟩
      let d := fun j => after j - (t : Int) * edgeStep tree c j
      have reached : rawReach (cs.map (asColumn tree)) d h := by
        simpa only [asColumn_step, d] using prev
      have previous : addCoords d (fun j => (t : Int) * edgeStep tree c j) = after := by
        funext j
        simp [d, addCoords]
      refine ⟨t, ht, (ih _).mpr ⟨d, h, reached, ?_⟩⟩
      funext j
      rw [← previous, restore_add_step]
      simp

private def lower {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) (j : Fin m) : Nat :=
  negativeCapacity j (cols.map (asColumn tree))

private def upper {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) (j : Fin m) : Nat :=
  positiveCapacity j (cols.map (asColumn tree))

private def width {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) (j : Fin m) : Nat :=
  lower tree cols j + upper tree cols j

private def zero {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) : Box (width tree cols) :=
  fun j => ⟨lower tree cols j, by unfold width; omega⟩

private def cellScore {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m))
    (offset : Fin (m + 1) → Int) (x : Box (width tree cols)) (h : Int) (j : Fin (m + 1)) : Int :=
  offset j + 2 * (signedOffset cols j + restore tree (delta (zero tree cols) x) h j)

private def treeBest {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m))
    (offset : Fin (m + 1) → Int) : Option Int :=
  let initial := zero tree cols
  let table := allHeightTables initial (cols.map (asColumn tree))
  best ((List.finRange (boxCard (width tree cols))).map fun i =>
    (table.get i).map fun h =>
      rowMinimum (cellScore tree cols offset ((boxIndex (width tree cols)).symm i) h))

private theorem treeBest_threshold {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m))
    (offset : Fin (m + 1) → Int) (z : Int) :
    achieves (treeBest tree cols offset) z ↔
    ∃ score, reachable cols score ∧ ∀ j, z ≤ offset j + 2 * score j := by
  let initial := zero tree cols
  let columns := cols.map (asColumn tree)
  let index := boxIndex (width tree cols)
  have tableSpec (x : Box (width tree cols)) (threshold : Int) :
      (∃ h, (allHeightTables initial columns).get (index x) = some h ∧ threshold ≤ h) ↔
        ∃ h, rawReach columns (delta initial x) h ∧ threshold ≤ h := by
    have fitsLow (j) : negativeCapacity j columns ≤ (initial j).val := le_rfl
    have fitsHigh (j) : (initial j).val + positiveCapacity j columns ≤ width tree cols j := le_rfl
    exact (height_table_spec _ columns threshold).1 initial fitsLow fitsHigh x
  have step (x : Box (width tree cols)) :
      (∃ h, (allHeightTables initial columns).get (index x) = some h ∧
        ∀ j, z ≤ cellScore tree cols offset x h j) ↔
      ∃ h, rawReach columns (delta initial x) h ∧
        ∀ j, z ≤ cellScore tree cols offset x h j := by
    have monotone (h a : Int) (ha : h ≤ a) (j : Fin (m + 1)) :
        cellScore tree cols offset x h j ≤ cellScore tree cols offset x a j := by
      have p := same_edges_raise_height tree (delta initial x) h a ha j
      unfold cellScore
      dsimp only [initial] at p
      omega
    constructor
    · rintro ⟨h, hit, hz⟩
      obtain ⟨a, reachable, ha⟩ := (tableSpec x h).mp ⟨h, hit, le_rfl⟩
      exact ⟨a, reachable, fun j => (hz j).trans (monotone h a ha j)⟩
    · rintro ⟨h, reachable, hz⟩
      obtain ⟨a, hit, ha⟩ := (tableSpec x h).mpr ⟨h, reachable, le_rfl⟩
      exact ⟨a, hit, fun j => (hz j).trans (monotone h a ha j)⟩
  unfold treeBest
  dsimp only
  rw [achieves_best]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, v, value, hv⟩
    obtain ⟨h, height, rfl⟩ := Option.map_eq_some_iff.mp value
    let x := index.symm i
    have hi : index x = i := index.apply_symm_apply i
    have tab : (allHeightTables initial columns).get (index x) = some h := hi.symm ▸ height
    obtain ⟨a, ha, score⟩ := (step x).mp ⟨h, tab, (le_rowMinimum _ _).mp hv⟩
    let s := fun j => signedOffset cols j + restore tree (delta initial x) a j
    have shifted : (fun j => s j - signedOffset cols j) = restore tree (delta initial x) a := by
      funext j
      simp [s]
    refine ⟨s, (orient_reach_exact _ _).mpr ?_, score⟩
    rw [shifted]
    exact (oriented_has_coords tree cols _).mpr ⟨delta initial x, a, ha, rfl⟩
  · rintro ⟨s, reach, score⟩
    obtain ⟨d, h, ha, hd⟩ :=
      (oriented_has_coords tree cols _).mp ((orient_reach_exact _ _).mp reach)
    have fit (j : Fin m) :
        0 ≤ d j + lower tree cols j ∧ d j + lower tree cols j ≤ width tree cols j := by
      obtain ⟨hl, hu⟩ := (height_table_spec (width tree cols) columns 0).2.1 d h j ha
      unfold width lower upper
      dsimp only [columns] at hl hu
      exact ⟨by omega, by omega⟩
    let x : Box (width tree cols) := fun j => ⟨(d j + lower tree cols j).toNat, by
      have hu := (fit j).2
      omega⟩
    have read : delta initial x = d := by
      funext j
      have hh := Int.toNat_of_nonneg (fit j).1
      change (((d j + lower tree cols j).toNat : Nat) : Int) - lower tree cols j = d j
      omega
    have score' (j : Fin (m + 1)) : z ≤ cellScore tree cols offset x h j := by
      have hj := congrFun hd j
      have hz := score j
      unfold cellScore
      change z ≤ offset j + 2 * (signedOffset cols j + restore tree (delta initial x) h j)
      rw [read]
      omega
    obtain ⟨a, hit, result⟩ := (step x).mpr ⟨h, read.symm ▸ ha, score'⟩
    refine ⟨_, ⟨index x, List.mem_finRange _, rfl⟩,
      rowMinimum (cellScore tree cols offset x a), ?_, ?_⟩
    · rw [index.symm_apply_apply x]
      exact Option.map_eq_some_iff.mpr ⟨a, hit, rfl⟩
    · exact (le_rowMinimum _ _).mpr result

def groupedColumns {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m+1) → ↥M) : List (ScoreColumn m) :=
  (groupList M).map (groupColumn M r fun j => (rows j).val)

def treeTick {k m : Nat} (tree : Tree m) (D r : Nat) (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) : Option Nat :=
  (treeBest tree (groupedColumns M r rows) (rowOffset M r fun j => (rows j).val)).map
    (fun level => ((2 * (r + 1) * D - (k : Int) * r + level) / 2).toNat)

private theorem tree_tick_eq {k m : Nat} (tree : Tree m) (D r : Nat) (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) :
    treeTick tree D r M rows = rectangleTick D r M rows := by
  let result := treeBest tree (groupedColumns M r rows) (rowOffset M r fun j => (rows j).val)
  have compare (z : Int) : achieves result z ↔ achieves (groupedBest M r rows) z := by
    rw [groupedBest_correct M r rows complete, grouped_scores_iff M r rows complete]
    apply treeBest_threshold
  have eqn := option_eq_of_achieves compare
  unfold treeTick rectangleTick
  rw [show treeBest tree (groupedColumns M r rows) _ = groupedBest M r rows from eqn]

noncomputable def visits {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) : Nat :=
  visitBudget (width tree cols) (cols.map (asColumn tree))

private theorem visits_bound {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) :
    visits tree cols ≤ (6 * cols.length + 2) * boxCard (width tree cols) := by
  simpa only [visits, List.length_map] using
    (height_table_spec (width tree cols) (cols.map (asColumn tree)) 0).2.2

private theorem width_sum {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) (j : Fin m) :
    width tree cols j =
      (cols.map fun c => if c.vector (tree.parent j) = c.vector j.succ then 0 else c.cap).sum := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    have splitWidth : width tree (c :: cs) j =
      (if edgeStep tree c j = -1 then c.cap else 0) +
      (if edgeStep tree c j ≠ -1 ∧ edgeStep tree c j = 1 then c.cap else 0) +
      width tree cs j := by
      unfold width lower upper negativeCapacity positiveCapacity
      simp only [List.map_cons, List.sum_cons, asColumn, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases (edge_step_exact tree c j).2 with h | h | h <;> simp [h] <;> omega
    rw [splitWidth, ih]
    simp only [List.map_cons, List.sum_cons]
    rcases c.isSign (tree.parent j) with a | a <;> rcases c.isSign j.succ with b | b <;>
      by_cases h : c.vector 0 = 1 <;> simp [edgeStep, oriented_apply, h, a, b]

private theorem tree_rectangle_width {k m : Nat} (tree : Tree m) (M : Finset (Finset (Fin k)))
    (r : Nat) (rows : Fin (m + 1) → ↥M) (j : Fin m) :
    width tree (groupedColumns M r rows) j =
      (r / 2) * ((((rows (tree.parent j)).val \ (rows j.succ).val).card) +
        (((rows j.succ).val \ (rows (tree.parent j)).val).card)) := by
  let S := (rows (tree.parent j)).val
  let T := (rows j.succ).val
  let differs (W : Finset (Finset (Fin k))) :=
    ((S ∈ W) ∧ (T ∉ W)) ∨ ((T ∈ W) ∧ (S ∉ W))
  let indicator (W : Finset (Finset (Fin k))) : Nat := if differs W then 1 else 0
  let count (W : Finset (Finset (Fin k))) : Nat := if differs W then (axesAt M W).card else 0
  have groups_eq : (groupList M).toFinset = groups M := by
    ext
    simp [groupList, groups, List.mem_map, Finset.mem_image, List.mem_finRange]
  have counts_eq (W : Finset (Finset (Fin k))) :
      (if (groupColumn M r (fun j => (rows j).val) W).vector (tree.parent j) =
            (groupColumn M r (fun j => (rows j).val) W).vector j.succ
        then 0 else (groupColumn M r (fun j => (rows j).val) W).cap) = count W * (r / 2) := by
    change (if (if S ∈ W then (1 : Int) else -1) = (if T ∈ W then 1 else -1)
      then 0 else (axesAt M W).card * (r/2)) = _
    by_cases hS : S ∈ W <;> by_cases hT : T ∈ W <;> simp [count, differs, hS, hT]
  have sumEq : ∑ W ∈ groups M, count W = ∑ i : Fin k, indicator (mask M i) := by
    have maps (i : Fin k) (_ : i ∈ Finset.univ) : mask M i ∈ groups M :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← Finset.sum_fiberwise_of_maps_to maps (fun i => indicator (mask M i))]
    apply Finset.sum_congr rfl
    intro W _
    change count W = ∑ i ∈ axesAt M W, indicator (mask M i)
    have same (i : Fin k) (hi : i ∈ axesAt M W) : indicator (mask M i) = indicator W :=
      congrArg indicator (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl same]
    by_cases hd : differs W <;> simp [count, indicator, hd]
  have point (i : Fin k) : indicator (mask M i) =
      (if i ∈ S \ T then 1 else 0) + (if i ∈ T \ S then 1 else 0) := by
    have hS : S ∈ M := (rows (tree.parent j)).property
    have hT : T ∈ M := (rows j.succ).property
    by_cases iS : i ∈ S <;> by_cases iT : i ∈ T <;>
      simp [indicator, differs, mask, hS, hT, Finset.mem_sdiff, iS, iT]
  rw [width_sum]
  unfold groupedColumns
  rw [List.map_map]
  have unique : (groupList M).Nodup := List.nodup_dedup _
  rw [← List.sum_toFinset _ unique, groups_eq]
  simp only [Function.comp_apply, counts_eq]
  rw [← Finset.sum_mul, sumEq]
  rw [Finset.sum_congr rfl (fun i _ => point i), Finset.sum_add_distrib]
  have card (U V : Finset (Fin k)) :
     (∑ i : Fin k, if i ∈ U \ V then 1 else 0) = (U \ V).card := by
    rw [← Finset.card_filter]
    congr 1
    ext
    simp
  rw [card, card, Nat.mul_comm]

private theorem tree_bound {k m : Nat} (tree : Tree m) (M : Finset (Finset (Fin k)))
    (r : Nat) (rows : Fin (m + 1) → ↥M) :
    visits tree (groupedColumns M r rows) ≤
      (6 * (groupList M).length + 2) *
        ∏ j : Fin m, ((r / 2) * ((((rows (tree.parent j)).val \ (rows j.succ).val).card) +
          (((rows j.succ).val \ (rows (tree.parent j)).val).card)) + 1) := by
  simpa only [boxCard, tree_rectangle_width, show (groupedColumns M r rows).length =
    (groupList M).length by simp [groupedColumns]] using visits_bound tree (groupedColumns M r rows)

private def left : Fin 5 → Nat := fun _ => 1
private def right : Fin 5 → Nat := ![2, 2, 3, 3, 5]
private theorem bilateral : ∀ i, i ∈ bilateralAxes left right := by decide +kernel
private def number : Fin 5 ≃ Axis left right where
  toFun i := ⟨i, bilateral i⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

private def row (j : Fin 4) : Finset (Fin 5) :=
  ![{0, 1, 3}, {0, 1, 2}, {2, 3}, {4}] j
private def cover : Finset (Finset (Fin 5)) := Finset.univ.image row
private def feasible : Finset (Finset (Fin 5)) :=
  (thresholdSigns (marginGap left right ∘ number)
    (2 * (9 : Int) - baseCapacity left right)).image posSet
private def path : TreeCoordinates.Tree 3 where
  parent := fun j => j.castSucc
  earlier := by intro j; exact Nat.lt_succ_self j.val

private def distance (a b : Fin 4) : Nat :=
  ((row a) \ (row b)).card + ((row b) \ (row a)).card

private def starBox (root : Fin 4) (q : Nat) : Nat :=
  ∏ j : Fin 4, (1 + q * distance root j)



/-- A parent-before-child numbering gives the same grouped tick and an edge-dependent
bound for the specified table passes. The bound excludes tree selection, grouping,
index generation, coordinate work, candidate collection and reduction, and bit costs. -/
theorem tree_rectangle_tick_spec {k m : Nat} (tree : TreeCoordinates.Tree m) (D r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    treeTick tree D r M rows = rectangleTick D r M rows ∧
    visits tree (groupedColumns M r rows) ≤
      (6 * (groupList M).length + 2) *
        ∏ j : Fin m, ((r / 2) * ((((rows (tree.parent j)).val \ (rows j.succ).val).card) +
          (((rows j.succ).val \ (rows (tree.parent j)).val).card)) + 1) :=
  ⟨tree_tick_eq tree D r M rows complete, tree_bound tree M r rows⟩

def pathCoverFeasible : Prop :=
  cover ⊆ feasible ∧ ∀ S ∈ feasible, ∃ U ∈ cover, U ⊆ S

def pathCellCount : Nat :=
  boxCard (width path (groupedColumns cover 2 (listedRows row)))

def pathStarCellCount (root : Fin 4) : Nat := starBox root 1

def pathTick : Option Nat := treeTick path 9 2 cover (listedRows row)

/-- This rectangle has a feasible four-row cover with a 48-cell path at radius two.
Every star on the same rows has at least 60 cells. The path returns tick 22. -/
theorem path_rectangle :
    pathCoverFeasible ∧ pathCellCount = 48 ∧ (∀ root, 60 ≤ pathStarCellCount root) ∧
      pathTick = some 22 :=
  ⟨by unfold pathCoverFeasible; decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
