/- GID: D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/CompactGroupedFillTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.compact_rectangle_tick_spec; instance=D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.four_singletons_tick_two
   digest: Row differences and clipped line scans compute the exact grouped fill tick. -/

import D5.S3.Combinatorics.Polycubes.GroupedFillTick
import D5.S3.Combinatorics.Polycubes.RemainderFillCost
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! The greatest first-row coordinate at each row difference suffices for exact fill ticks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick

open GroupedFillTick RemainderFillCost
open scoped BigOperators

private def onLine {m : Nat} (active : Finset (Fin m)) (root : Fin m → Nat)
    (position : Nat) : Fin m → Nat :=
  fun j => if j ∈ active then root j + position else root j

private def StartsLine {m : Nat} (active : Finset (Fin m)) (root : Fin m → Nat) : Prop :=
  ∃ j ∈ active, root j = 0

private theorem line_coordinates_unique {m : Nat} (active : Finset (Fin m))
    {root other : Fin m → Nat} {position next : Nat}
    (hroot : StartsLine active root) (hother : StartsLine active other)
    (same : onLine active root position = onLine active other next) :
    root = other ∧ position = next := by
  obtain ⟨j, hj, zero_j⟩ := hroot
  obtain ⟨k, hk, zero_k⟩ := hother
  have p := congrFun same j
  have q := congrFun same k
  simp only [onLine, ite_eq_left hj, zero_j, Nat.zero_add] at p
  simp only [onLine, ite_eq_left hk, zero_k, Nat.zero_add] at q
  have hpos : position = next := by omega
  refine ⟨?_, hpos⟩
  funext i
  have hi := congrFun same i
  rw [← hpos] at hi
  by_cases h : i ∈ active
  · simp only [onLine, ite_eq_left h] at hi
    exact Nat.add_right_cancel hi
  · simpa [onLine, h] using hi

private theorem line_coordinates_exist {m : Nat} (active : Finset (Fin m)) (nonempty : active.Nonempty)
    (x : Fin m → Nat) (Q : Nat) (bounds : ∀ j, x j ≤ Q) :
    ∃ root position, StartsLine active root ∧ (∀ j, root j ≤ Q) ∧
      position ≤ Q ∧ onLine active root position = x := by
  let images := active.image x
  have nonempty_images : images.Nonempty := nonempty.image x
  let position := images.min' nonempty_images
  have pos_mem : position ∈ images := Finset.min'_mem _ _
  obtain ⟨i, hi, value⟩ := Finset.mem_image.mp pos_mem
  refine ⟨fun j => if j ∈ active then x j - position else x j, position, ?_, ?_, ?_, ?_⟩
  · exact ⟨i, hi, by simp [hi, value]⟩
  · intro j
    by_cases hj : j ∈ active
    · exact (ite_eq_left hj).le.trans ((Nat.sub_le _ _).trans (bounds j))
    · simpa [hj] using bounds j
  · rw [← value]
    exact bounds i
  · funext j
    by_cases hj : j ∈ active
    · have bound : position ≤ x j := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
      exact by simp [onLine, hj, Nat.sub_add_cancel bound]
    · simp [onLine, hj]

private def endPosition {m : Nat} (active : Finset (Fin m)) (nonempty : active.Nonempty)
    (Q : Nat) (root : Fin m → Nat) : Nat :=
  Q - (active.image root).max' (nonempty.image root)

private theorem onLine_in_box {m : Nat} (active : Finset (Fin m)) (nonempty : active.Nonempty)
    (Q : Nat) (root : Fin m → Nat) (bound : ∀ j, root j ≤ Q) (p : Nat) :
    (∀ j, onLine active root p j ≤ Q) ↔ p ≤ endPosition active nonempty Q root := by
  let a := (active.image root).max' (nonempty.image root)
  have maximal : ∀ j ∈ active, root j ≤ a := fun j hj =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hj)
  have amem : a ∈ active.image root := Finset.max'_mem _ _
  obtain ⟨i, hi, top⟩ := Finset.mem_image.mp amem
  have abound : a ≤ Q := top ▸ bound i
  change (∀ j, onLine active root p j ≤ Q) ↔ p ≤ Q - a
  constructor
  · intro inBox
    have atTop := inBox i
    simp only [onLine, ite_eq_left hi, top] at atTop
    omega
  · intro hp j
    by_cases hj : j ∈ active
    · have hmax := maximal j hj
      simp only [onLine, ite_eq_left hj]
      omega
    · simpa [onLine, hj] using bound j

private abbrev Roots {m : Nat} (Q : Nat) (active : Finset (Fin m)) :=
  {root : Fin m → Fin (Q + 1) // StartsLine active fun j => (root j).val}

private noncomputable def boxByLines {m : Nat} (Q : Nat) (active : Finset (Fin m))
    (nonempty : active.Nonempty) :
    (Σ root : Roots Q active,
      Fin (endPosition active nonempty Q (fun j => (root.val j).val) + 1)) ≃
    (Fin m → Fin (Q + 1)) := by
  let encode (p : Σ root : Roots Q active,
      Fin (endPosition active nonempty Q (fun j => (root.val j).val) + 1)) :
      Fin m → Fin (Q + 1) := fun j =>
    let root : Fin m → Nat := fun j => (p.1.val j).val
    have bound (j : Fin m) : root j ≤ Q := Nat.le_of_lt_succ (p.1.val j).isLt
    have hp : p.2.val ≤ endPosition active nonempty Q root := Nat.le_of_lt_succ p.2.isLt
    ⟨onLine active root p.2.val j, Nat.lt_succ_of_le ((onLine_in_box active nonempty Q root bound _).mpr hp j)⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro x y eqn
    have hvalue : onLine active (fun j => (x.1.val j).val) x.2.val =
        onLine active (fun j => (y.1.val j).val) y.2.val := by
      funext j
      exact congrArg Fin.val (congrFun eqn j)
    obtain ⟨hroot, hpos⟩ := line_coordinates_unique active x.1.property y.1.property hvalue
    obtain ⟨xr, xp⟩ := x
    obtain ⟨yr, yp⟩ := y
    have hr : xr = yr := Subtype.ext (funext fun j => Fin.ext (congrFun hroot j))
    subst yr
    have h : xp = yp := Fin.ext hpos
    subst yp
    rfl
  · intro point
    let x : Fin m → Nat := fun j => (point j).val
    have hx : ∀ j, x j ≤ Q := fun j => Nat.le_of_lt_succ (point j).isLt
    obtain ⟨root, position, starts, rootBound, _, line⟩ :=
      line_coordinates_exist active nonempty x Q hx
    have posBound : position ≤ endPosition active nonempty Q root :=
      (onLine_in_box active nonempty Q root rootBound position).mp (line ▸ hx)
    let root' : Roots Q active := ⟨fun j => ⟨root j, Nat.lt_succ_of_le (rootBound j)⟩, starts⟩
    refine ⟨⟨root', ⟨position, Nat.lt_succ_of_le posBound⟩⟩, ?_⟩
    funext j
    exact Fin.ext (congrFun line j)

open Classical in
private theorem box_line_count {m : Nat} (Q : Nat) (active : Finset (Fin m))
    (nonempty : active.Nonempty) :
    (∑ root : Roots Q active, (endPosition active nonempty Q (fun j => (root.val j).val) + 1)) =
      (Q + 1) ^ m := by
  have card := Fintype.card_congr (boxByLines Q active nonempty)
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun] using card

private def backsUpAlong {m : Nat} (active : Finset (Fin m)) (x : Fin m → Nat) (t : Nat) :
    Prop := ∀ i ∈ active, t ≤ x i

private def backAlong {m : Nat} (active : Finset (Fin m)) (x : Fin m → Nat) (t : Nat) :
    Fin m → Nat := fun j => if j ∈ active then x j - t else x j

private theorem backsUpAlong_onLine {m : Nat} (active : Finset (Fin m)) {root : Fin m → Nat}
    (start : StartsLine active root) (p t : Nat) :
    backsUpAlong active (onLine active root p) t ↔ t ≤ p := by
  obtain ⟨j, hj, hj0⟩ := start
  constructor
  · intro h
    simpa [onLine, hj, hj0] using h j hj
  · intro h i hi
    simp only [onLine, ite_eq_left hi]
    omega

private theorem backAlong_onLine {m : Nat} (active : Finset (Fin m)) (root : Fin m → Nat)
    (p t : Nat) (ht : t ≤ p) :
    backAlong active (onLine active root p) t = onLine active root (p - t) := by
  funext j
  by_cases h : j ∈ active
  · simp only [backAlong, onLine, ite_eq_left h]
    omega
  · simp [backAlong, onLine, h]

private def linePosition {m : Nat} (active : Finset (Fin m)) (nonempty : active.Nonempty)
    (x : Fin m → Nat) : Nat :=
  (active.image x).min' (nonempty.image x)

private theorem linePosition_onLine {m : Nat} (active : Finset (Fin m)) (nonempty : active.Nonempty)
    {root : Fin m → Nat} (start : StartsLine active root) (p : Nat) :
    linePosition active nonempty (onLine active root p) = p := by
  let images := active.image (onLine active root p)
  obtain ⟨j, hj, zero⟩ := start
  have member : p ∈ images :=
    Finset.mem_image.mpr ⟨j, hj, by simp [onLine, hj, zero]⟩
  apply Nat.le_antisymm (Finset.min'_le _ _ member)
  apply Finset.le_min'
  intro s hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  simp [onLine, hi]

private theorem backAlong_root {m : Nat} (active : Finset (Fin m)) (nonempty : active.Nonempty)
    {root : Fin m → Nat} (start : StartsLine active root) (p : Nat) :
    backAlong active (onLine active root p) (linePosition active nonempty (onLine active root p)) =
      root := by
  rw [linePosition_onLine active nonempty start, backAlong_onLine _ _ _ _ le_rfl, Nat.sub_self]
  funext j
  simp [onLine]

private theorem reaches_dual (z : Int) (value : Option Int) :
    (∃ h, value = some h ∧ z ≤ h) ↔
      ¬ Bounds (1 - z) (value.map Neg.neg) := by
  cases value with
  | none => simp [Bounds]
  | some v =>
    constructor
    · rintro ⟨h, eqn, bound⟩ applies
      have equal : v = h := Option.some.inj eqn
      have lower := applies (-v) rfl
      omega
    · intro bound
      refine ⟨v, rfl, ?_⟩
      by_contra! hz
      apply bound
      intro y eqn
      change some (-v) = some y at eqn
      have equal : -v = y := Option.some.inj eqn
      omega

private theorem existing_clipped_max_spec {w : Nat} (hw : 0 < w)
    (x : Nat → Option Int) (n e : Nat) (he : e < n) (z : Int) :
    (∃ h, ((clippedWindow w n (fun i => (x i).map Neg.neg))[e]?).join.map Neg.neg =
      some h ∧ z ≤ h) ↔
      ∃ i : Nat, e + 1 - w ≤ i ∧ i ≤ e ∧ ∃ h, x i = some h ∧ z ≤ h := by
  let value := ((clippedWindow w n (fun i => (x i).map Neg.neg))[e]?).join
  have hcancel : (value.map Neg.neg).map Neg.neg = value := by
    cases value <;> simp
  change (∃ h, value.map Neg.neg = some h ∧ z ≤ h) ↔ _
  rw [reaches_dual, hcancel, clippedWindow_bounds hw _ n e he (1 - z)]
  push Not
  simp only [reaches_dual]

private def stepHeightLine (cap n : Nat) (height : Nat → Option Int) : Array (Option Int) :=
  let minima := clippedWindow (cap + 1) n (fun i => (height i).map (fun h => (i : Int) - h))
  Array.ofFn fun pos : Fin n =>
    (minima[pos.val]?).join.map (fun a => (pos.val : Int) - a)

private theorem stepHeightLine_threshold (cap n : Nat) (height : Nat → Option Int)
    (e : Nat) (he : e < n) (z : Int) :
    (∃ h, ((stepHeightLine cap n height)[e]?).join = some h ∧ z ≤ h) ↔
      ∃ t : Nat, t ≤ cap ∧ t ≤ e ∧
        ∃ h, height (e - t) = some h ∧ z ≤ h + t := by
  let inWeighted : Nat → Option Int := fun i => (height i).map (fun h => h - (i : Int))
  have hin (i : Nat) : (inWeighted i).map Neg.neg = (height i).map (fun h => (i : Int) - h) := by
    unfold inWeighted
    cases height i <;> simp [Option.map, neg_sub]
  have hinput := funext hin
  let result := ((clippedWindow (cap + 1) n (fun i => (inWeighted i).map Neg.neg))[e]?).join
  have hsize : e < (stepHeightLine cap n height).size := by simpa [stepHeightLine] using he
  rw [Array.getElem?_eq_getElem hsize, Option.join_some]
  simp only [stepHeightLine, Array.getElem_ofFn, ← hinput]
  change (∃ h, result.map (fun a => (e : Int) - a) = some h ∧ z ≤ h) ↔ _
  have readout :
      (∃ h, result.map (fun a => (e : Int) - a) = some h ∧ z ≤ h) ↔
        ∃ a, result.map Neg.neg = some a ∧ z - e ≤ a := by
    cases result with
    | none => simp
    | some r =>
      constructor
      · rintro ⟨h, eqn, bound⟩
        have hfixed : (e : Int) - r = h := Option.some.inj eqn
        exact ⟨-r, rfl, by omega⟩
      · rintro ⟨a, eqn, bound⟩
        have afixed : -r = a := Option.some.inj eqn
        exact ⟨(e : Int) - r, rfl, by omega⟩
  rw [readout, existing_clipped_max_spec (Nat.succ_pos _) inWeighted n e he (z - e)]
  constructor
  · rintro ⟨i, lo, hi, value, hit, score⟩
    have hmax : e - i ≤ cap := by omega
    have hcast : ((e - i : Nat) : Int) = (e : Int) - i := Int.ofNat_sub hi
    refine ⟨e - i, hmax, Nat.sub_le _ _, ?_⟩
    rw [Nat.sub_sub_self hi]
    obtain ⟨h, found, eqn⟩ := Option.map_eq_some_iff.mp hit
    change h - (i : Int) = value at eqn
    exact ⟨h, found, by omega⟩
  · rintro ⟨t, ht, he', h, hit, score⟩
    have hcast : ((e - t : Nat) : Int) = (e : Int) - t := Int.ofNat_sub he'
    refine ⟨e - t, by omega, Nat.sub_le _ _, h - (e - t : Nat), ?_, by omega⟩
    simp [inWeighted, hit]

private abbrev Box (m Q : Nat) := Fin m → Fin (Q + 1)

private def heightsOnLine {m Q : Nat} (active : Finset (Fin m))
    (nonempty : active.Nonempty) (root : Box m Q)
    (height : Box m Q → Option Int) (p : Nat) : Option Int :=
  let r := fun j => (root j).val
  if hp : p ≤ endPosition active nonempty Q r then
    let bound (j : Fin m) : r j ≤ Q := Nat.le_of_lt_succ (root j).isLt
    height (fun j => ⟨onLine active r p j, Nat.lt_succ_of_le
      ((onLine_in_box active nonempty Q r bound p).mpr hp j)⟩)
  else none

private def lineArrays {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1)^m))
    (active : Finset (Fin m)) (nonempty : active.Nonempty) (cap : Nat)
    (height : Box m Q → Option Int) : Array (Array (Option Int)) :=
  Array.ofFn fun i : Fin ((Q + 1)^m) =>
    let root := index.symm i
    let r := fun j => (root j).val
    if (List.finRange m).any (fun j => decide (j ∈ active ∧ r j = 0)) then
      stepHeightLine cap (endPosition active nonempty Q r + 1) (heightsOnLine active nonempty root height)
    else #[]

private def boxLinePosition {m Q : Nat} (active : Finset (Fin m))
    (nonempty : active.Nonempty) (x : Box m Q) : Nat :=
  linePosition active nonempty (fun j => (x j).val)

private def boxRoot {m Q : Nat} (active : Finset (Fin m)) (nonempty : active.Nonempty)
    (x : Box m Q) : Box m Q := fun j =>
  ⟨backAlong active (fun i => (x i).val) (boxLinePosition active nonempty x) j, by
    by_cases h : j ∈ active
    · simp only [backAlong, ite_eq_left h]
      exact (Nat.sub_le _ _).trans_lt (x j).isLt
    · simpa [backAlong, h] using (x j).isLt⟩

private def stepHeights {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1) ^ m))
    (active : Finset (Fin m)) (cap : Nat) (height : Box m Q → Option Int) :
    Box m Q → Option Int :=
  if h : active.Nonempty then
    let tables := lineArrays index active h cap height
    fun x => ((tables[(index (boxRoot active h x)).val]?).bind
      (fun table => table[boxLinePosition active h x]?)).join
  else fun x => (height x).map (fun h => h + cap)

private theorem boxLinePosition_onLine {m Q : Nat} (active : Finset (Fin m))
    (nonempty : active.Nonempty) (root : Box m Q) (p : Nat) (x : Box m Q)
    (start : StartsLine active (fun j => (root j).val))
    (line : onLine active (fun j => (root j).val) p = fun j => (x j).val) :
    boxLinePosition active nonempty x = p := by
  unfold boxLinePosition
  rw [← line, linePosition_onLine active nonempty start]

private theorem boxRoot_onLine {m Q : Nat} (active : Finset (Fin m))
    (nonempty : active.Nonempty) (root : Box m Q) (p : Nat) (x : Box m Q)
    (start : StartsLine active (fun j => (root j).val))
    (line : onLine active (fun j => (root j).val) p = fun j => (x j).val) :
    boxRoot active nonempty x = root := by
  funext j
  apply Fin.ext
  change backAlong active (fun i => (x i).val) (boxLinePosition active nonempty x) j = _
  unfold boxLinePosition
  rw [← line, backAlong_root active nonempty start]

private theorem stepHeights_lookup_line {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1)^m))
    (active : Finset (Fin m)) (nonempty : active.Nonempty) (cap : Nat)
    (height : Box m Q → Option Int) (root x : Box m Q) (p : Nat)
    (start : StartsLine active (fun j => (root j).val))
    (line : onLine active (fun j => (root j).val) p = fun j => (x j).val) :
    stepHeights index active cap height x =
      ((stepHeightLine cap (endPosition active nonempty Q (fun j => (root j).val) + 1)
        (heightsOnLine active nonempty root height))[p]?).join := by
  unfold stepHeights
  rw [dite_eq_left nonempty, boxLinePosition_onLine active nonempty root p x start line,
    boxRoot_onLine active nonempty root p x start line]
  have size : (index root).val < (lineArrays index active nonempty cap height).size := by
    simp [lineArrays]
  rw [Array.getElem?_eq_getElem size]
  have hstart : ((List.finRange m).any (fun j => decide (j ∈ active ∧ (root j).val = 0))) = true := by
    obtain ⟨j, hj, hz⟩ := start
    exact List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true ⟨hj, hz⟩⟩
  simp only [lineArrays, Array.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, hstart, ite_true, Option.bind_some]

private def boxBack {m Q : Nat} (active : Finset (Fin m)) (x : Box m Q) (steps : Nat) : Box m Q :=
  fun j => ⟨backAlong active (fun i => (x i).val) steps j, by
    by_cases h : j ∈ active
    · simp only [backAlong, ite_eq_left h]
      exact (Nat.sub_le _ _).trans_lt (x j).isLt
    · simpa [backAlong, h] using (x j).isLt⟩

private theorem stepHeights_threshold {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1)^m))
    (active : Finset (Fin m)) (cap : Nat) (height : Box m Q → Option Int) (x : Box m Q) (z : Int) :
    (∃ h, stepHeights index active cap height x = some h ∧ z ≤ h) ↔
      ∃ t : Nat, t ≤ cap ∧ backsUpAlong active (fun j => (x j).val) t ∧
        ∃ h, height (boxBack active x t) = some h ∧ z ≤ h + t := by
  by_cases hn : active.Nonempty
  · let point : Fin m → Nat := fun j => (x j).val
    have hx : ∀ j, point j ≤ Q := fun j => Nat.le_of_lt_succ (x j).isLt
    obtain ⟨r, p, starts, hr, _, line⟩ := line_coordinates_exist active hn point Q hx
    let root : Box m Q := fun j => ⟨r j, Nat.lt_succ_of_le (hr j)⟩
    have pBound : p ≤ endPosition active hn Q r :=
      (onLine_in_box active hn Q r hr p).mp (line ▸ hx)
    change (∃ h, stepHeights index active cap height x = some h ∧ z ≤ h) ↔
      ∃ t : Nat, t ≤ cap ∧ backsUpAlong active point t ∧
        ∃ h, height (boxBack active x t) = some h ∧ z ≤ h + t
    rw [stepHeights_lookup_line index active hn cap height root x p starts line,
      stepHeightLine_threshold _ _ _ _ (Nat.lt_succ_of_le pBound) z]
    have inLine (t : Nat) : backsUpAlong active point t ↔ t ≤ p :=
      line ▸ backsUpAlong_onLine active starts p t
    have sameHeight (t : Nat) (ht : t ≤ p) :
        heightsOnLine active hn root height (p-t) = height (boxBack active x t) := by
      have hprev : p - t ≤ endPosition active hn Q r := (Nat.sub_le _ _).trans pBound
      unfold heightsOnLine
      rw [dite_eq_left hprev]
      congr 1
      funext j
      apply Fin.ext
      exact (congrFun (line ▸ backAlong_onLine active r p t ht) j).symm
    constructor
    · rintro ⟨t, small, prev, h, value, score⟩
      exact ⟨t, small, (inLine t).mpr prev, h, (sameHeight t prev) ▸ value, score⟩
    · rintro ⟨t, small, prev, h, value, score⟩
      have hp := (inLine t).mp prev
      exact ⟨t, small, hp, h, (sameHeight t hp).symm ▸ value, score⟩
  · have empty : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst active
    have hb (t : Nat) : boxBack ∅ x t = x := by
      funext j
      apply Fin.ext
      simp [boxBack, backAlong]
    simp only [stepHeights, Finset.not_nonempty_empty, dite_false, hb, backsUpAlong,
      Finset.notMem_empty, false_implies]
    constructor
    · rintro ⟨h, result, score⟩
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp result
      exact ⟨cap, le_rfl, fun _ => trivial, u, hu, score⟩
    · rintro ⟨t, small, _, h, result, score⟩
      exact ⟨h + cap, by simp [result], by omega⟩

private structure DifferenceColumn (m : Nat) where
  active : Finset (Fin m)
  cap : Nat

private def differenceSums {m Q : Nat} : List (DifferenceColumn m) → Box m Q → Int → Prop
  | [], x, h => (∀ j, (x j).val = 0) ∧ h = 0
  | c :: rest, x, h => ∃ t : Nat, t ≤ c.cap ∧ backsUpAlong c.active (fun j => (x j).val) t ∧
      ∃ prior : Int, differenceSums rest (boxBack c.active x t) prior ∧ h = prior + t

private def allHeights {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1) ^ m)) :
    List (DifferenceColumn m) → Box m Q → Option Int
  | [], x => if (List.finRange m).all (fun j => decide ((x j).val = 0)) then some 0 else none
  | c :: rest, x => stepHeights index c.active c.cap (allHeights index rest) x

private theorem allHeights_exact {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1) ^ m))
    (cols : List (DifferenceColumn m)) (x : Box m Q) (z : Int) :
    (∃ h, allHeights index cols x = some h ∧ z ≤ h) ↔
      ∃ h, differenceSums cols x h ∧ z ≤ h := by
  induction cols generalizing x z with
  | nil =>
    have zero_iff : ((List.finRange m).all (fun j => decide ((x j).val = 0))) = true ↔
        ∀ j, (x j).val = 0 := by
      simp
    by_cases h : ∀ j, (x j).val = 0
    · simp [allHeights, differenceSums, h]
    · simp [allHeights, differenceSums]
  | cons c rest ih =>
    simp only [allHeights, differenceSums]
    rw [stepHeights_threshold]
    constructor
    · rintro ⟨t, ht, legal, h, result, hz⟩
      have below : z - (t : Int) ≤ h := by omega
      obtain ⟨best, hsums, hbest⟩ := (ih _ _).mp ⟨h, result, below⟩
      exact ⟨best + t, ⟨t, ht, legal, best, hsums, rfl⟩, by omega⟩
    · rintro ⟨_, ⟨t, ht, legal, prev, sums, rfl⟩, hz⟩
      have below : z - (t : Int) ≤ prev := by omega
      obtain ⟨h, result, hbest⟩ := (ih _ _).mpr ⟨prev, sums, below⟩
      exact ⟨t, ht, legal, h, result, by omega⟩

private def stepHeightTable {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1) ^ m))
    (active : Finset (Fin m)) (cap : Nat) (height : Box m Q → Option Int) :
    Vector (Option Int) ((Q + 1) ^ m) :=
  if h : active.Nonempty then
    let tables := lineArrays index active h cap height
    Vector.ofFn fun i =>
      let x := index.symm i
      ((tables[(index (boxRoot active h x)).val]?).bind
        (fun table => table[boxLinePosition active h x]?)).join
  else Vector.ofFn fun i => (height (index.symm i)).map (fun h => h + cap)

private theorem readOfFn {a : Type} {n : Nat} (f : Fin n → a) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

private theorem stepHeightTable_get {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1) ^ m))
    (active : Finset (Fin m)) (cap : Nat) (height : Box m Q → Option Int) (x : Box m Q) :
    (stepHeightTable index active cap height).get (index x) = stepHeights index active cap height x := by
  by_cases h : active.Nonempty <;>
    simp [stepHeightTable, stepHeights, h, readOfFn]

private def allHeightTable {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1) ^ m)) :
    List (DifferenceColumn m) → Vector (Option Int) ((Q + 1) ^ m)
  | [] => Vector.ofFn fun i => allHeights index [] (index.symm i)
  | c :: rest =>
    let old := allHeightTable index rest
    stepHeightTable index c.active c.cap (fun x => old.get (index x))

private theorem allHeightTable_get {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1) ^ m))
    (cols : List (DifferenceColumn m)) (x : Box m Q) :
    (allHeightTable index cols).get (index x) = allHeights index cols x := by
  induction cols generalizing x with
  | nil => simp [allHeightTable, readOfFn]
  | cons c rest ih =>
    simp only [allHeightTable, stepHeightTable_get, allHeights]
    rw [funext ih]

private def normalizedColumn {m : Nat} (c : DifferenceColumn m) : Fin (m + 1) → Int :=
  Fin.cases 1 (fun j => if j ∈ c.active then -1 else 1)

private def normalizedReachable {m : Nat} : List (DifferenceColumn m) → (Fin (m + 1) → Int) → Prop
  | [], score => score = 0
  | c :: rest, score => ∃ t : Nat, t ≤ c.cap ∧ normalizedReachable rest
      (fun j => score j - (t : Int) * normalizedColumn c j)

private def restoreScores {m Q : Nat} (d : Box m Q) (height : Int) : Fin (m + 1) → Int :=
  Fin.cases height (fun j => height - 2 * (d j).val)

private theorem normalized_first_largest {m : Nat} (cols : List (DifferenceColumn m))
    (score : Fin (m + 1) → Int) (h : normalizedReachable cols score) (j : Fin m) :
    score j.succ ≤ score 0 := by
  induction cols generalizing score with
  | nil =>
    change score = 0 at h
    rw [h]
    rfl
  | cons c rest ih =>
    obtain ⟨t, _, htail⟩ := h
    have before := ih _ htail
    by_cases active : j ∈ c.active <;> simp [normalizedColumn, active] at before <;> omega

private theorem normalized_predecessor_legal {m Q : Nat} (c : DifferenceColumn m)
    (cols : List (DifferenceColumn m)) (d : Box m Q) (height : Int) (t : Nat)
    (h : normalizedReachable cols (fun j => restoreScores d height j - (t : Int) * normalizedColumn c j)) :
    backsUpAlong c.active (fun j => (d j).val) t := by
  intro j active
  change t ≤ (d j).val
  have before := normalized_first_largest _ _ h j
  simp [restoreScores, normalizedColumn, active] at before
  omega

private theorem restore_predecessor {m Q : Nat} (c : DifferenceColumn m) (d : Box m Q)
    (h : Int) (t : Nat) (legal : backsUpAlong c.active (fun j => (d j).val) t) :
    (fun j => restoreScores d h j - (t : Int) * normalizedColumn c j) =
      restoreScores (boxBack c.active d t) (h - t) := by
  funext j
  refine Fin.cases (by simp [restoreScores, normalizedColumn]) (fun j => ?_) j
  by_cases active : j ∈ c.active
  · have cast : (((d j).val - t : Nat) : Int) = (d j).val - (t : Int) :=
      Int.ofNat_sub (legal j active)
    simp only [restoreScores, normalizedColumn, boxBack, Fin.cases_succ, ite_eq_left active,
      backAlong, cast]
    omega
  · simp [restoreScores, normalizedColumn, boxBack, backAlong, active]
    omega

private theorem differenceSums_normalized {m Q : Nat} (cols : List (DifferenceColumn m))
    (d : Box m Q) (h : Int) :
    differenceSums cols d h ↔ normalizedReachable cols (restoreScores d h) := by
  induction cols generalizing d h with
  | nil =>
    change ((∀ j, (d j).val = 0) ∧ h = 0) ↔ restoreScores d h = 0
    constructor
    · rintro ⟨hd, rfl⟩
      funext j
      exact Fin.cases (by simp [restoreScores]) (fun i => by simp [restoreScores, hd i]) j
    · intro eqn
      have zz : h = 0 := by simpa [restoreScores] using congrFun eqn 0
      refine ⟨fun j => ?_, zz⟩
      have c := congrFun eqn j.succ
      rw [zz] at c
      change (0 : Int) - 2 * ((d j).val : Int) = 0 at c
      omega
  | cons c rest ih =>
    change
      (∃ t : Nat, t ≤ c.cap ∧ backsUpAlong c.active (fun j => (d j).val) t ∧
        ∃ prior, differenceSums rest (boxBack c.active d t) prior ∧ h = prior + t) ↔
      ∃ t : Nat, t ≤ c.cap ∧ normalizedReachable rest
        (fun j => restoreScores d h j - (t : Int) * normalizedColumn c j)
    constructor
    · rintro ⟨t, ht, legal, prior, hyp, rfl⟩
      refine ⟨t, ht, ?_⟩
      rw [restore_predecessor c d _ t legal, Int.add_sub_cancel]
      exact (ih _ _).mp hyp
    · rintro ⟨t, ht, prev⟩
      have legal := normalized_predecessor_legal c rest d h t prev
      rw [restore_predecessor c d h t legal] at prev
      exact ⟨t, ht, legal, h-t, (ih _ _).mpr prev, by omega⟩

private def totalCapacity {m : Nat} (cols : List (DifferenceColumn m)) : Nat :=
  (cols.map DifferenceColumn.cap).sum

private theorem differences_bounded {m : Nat} (cols : List (DifferenceColumn m))
    (y : Fin (m + 1) → Int) (h : normalizedReachable cols y) (j : Fin m) :
    ∃ d : Nat, d ≤ totalCapacity cols ∧ y 0 - y j.succ = 2 * (d : Int) := by
  induction cols generalizing y with
  | nil =>
    change y = 0 at h
    subst y
    exact ⟨0, Nat.zero_le _, by simp⟩
  | cons c rest ih =>
    obtain ⟨t, tBound, prev⟩ := h
    obtain ⟨d, dBound, hdiff⟩ := ih _ prev
    by_cases hj : j ∈ c.active
    · simp [normalizedColumn, hj] at hdiff
      refine ⟨d + t, ?_, by omega⟩
      exact Nat.add_comm d t ▸ Nat.add_le_add tBound dBound
    · simp [normalizedColumn, hj] at hdiff
      refine ⟨d, ?_, by omega⟩
      exact dBound.trans (Nat.le_add_left _ _)

private theorem normalized_in_box {m Q : Nat} (cols : List (DifferenceColumn m))
    (room : totalCapacity cols ≤ Q) (y : Fin (m + 1) → Int)
    (hy : normalizedReachable cols y) : ∃ d : Box m Q, restoreScores d (y 0) = y := by
  classical
  let d : Box m Q := fun j =>
    ⟨(differences_bounded cols y hy j).choose,
      Nat.lt_succ_of_le ((differences_bounded cols y hy j).choose_spec.1.trans room)⟩
  refine ⟨d, funext fun j => Fin.cases (by simp [restoreScores]) (fun i => ?_) j⟩
  change y 0 - 2 * (((differences_bounded cols y hy i).choose : Nat) : Int) = y i.succ
  have hx := (differences_bounded cols y hy i).choose_spec.2
  omega

private theorem restore_height_monotone {m Q : Nat} (d : Box m Q) {a b : Int} (le : a ≤ b)
    (j : Fin (m + 1)) : restoreScores d a j ≤ restoreScores d b j := by
  refine Fin.cases le (fun i => ?_) j
  simp only [restoreScores, Fin.cases_succ]
  omega

private theorem optimal_threshold {m Q : Nat} (cols : List (DifferenceColumn m))
    (room : totalCapacity cols ≤ Q) (index : Box m Q ≃ Fin ((Q + 1)^m))
    (offset : Fin (m + 1) → Int) (z : Int) :
    (∃ d : Box m Q, ∃ h, allHeights index cols d = some h ∧
      ∀ j, z ≤ offset j + 2 * restoreScores d h j) ↔
      ∃ y, normalizedReachable cols y ∧ ∀ j, z ≤ offset j + 2 * y j := by
  constructor
  · rintro ⟨d, h, hit, hs⟩
    obtain ⟨b, possible, hb⟩ := (allHeights_exact index cols d h).mp ⟨h, hit, le_rfl⟩
    exact ⟨restoreScores d b, (differenceSums_normalized cols d b).mp possible, fun j => by
      have hi := restore_height_monotone d hb j
      have hj := hs j
      omega⟩
  · rintro ⟨y, possible, hs⟩
    obtain ⟨d, reconstruct⟩ := normalized_in_box cols room y possible
    rw [← reconstruct] at possible hs
    obtain ⟨h, got, above⟩ := (allHeights_exact index cols d (y 0)).mpr
      ⟨y 0, (differenceSums_normalized cols d (y 0)).mpr possible, le_rfl⟩
    exact ⟨d, h, got, fun j => by
      have hi := restore_height_monotone d above j
      have hj := hs j
      omega⟩

private structure SignedColumn (m : Nat) where
  value : Fin (m + 1) → Int
  cap : Nat
  sign : ∀ j, value j = 1 ∨ value j = -1

private def SignedColumn.orient {m : Nat} (c : SignedColumn m) : DifferenceColumn m where
  active := Finset.univ.filter (fun j => c.value j.succ ≠ c.value 0)
  cap := c.cap

private def SignedColumn.shift {m : Nat} (c : SignedColumn m) (j : Fin (m + 1)) : Int :=
  if c.value 0 = 1 then 0 else (c.cap : Int) * c.value j

private def orientationOffset {m : Nat} : List (SignedColumn m) → Fin (m + 1) → Int
  | [] => 0
  | c :: rest => fun j => c.shift j + orientationOffset rest j

private def originalReachable {m : Nat} : List (SignedColumn m) → (Fin (m + 1) → Int) → Prop
  | [], y => y = 0
  | c :: rest, y => ∃ t : Nat, t ≤ c.cap ∧ originalReachable rest
    (fun j => y j - (t : Int) * c.value j)

private theorem normal_value_positive {m : Nat} (c : SignedColumn m) (h : c.value 0 = 1) :
    normalizedColumn c.orient = c.value := by
  funext j
  refine Fin.cases (by simp [normalizedColumn, h]) (fun j => ?_) j
  rcases c.sign j.succ with hj | hj <;> simp [normalizedColumn, SignedColumn.orient, h, hj]

private theorem normal_value_negative {m : Nat} (c : SignedColumn m) (h : c.value 0 = -1) :
    normalizedColumn c.orient = fun j => -c.value j := by
  funext j
  refine Fin.cases (by simp [normalizedColumn, h]) (fun j => ?_) j
  rcases c.sign j.succ with hj | hj <;> simp [normalizedColumn, SignedColumn.orient, h, hj]

private def SignedColumn.orientCount {m : Nat} (c : SignedColumn m) (k : Nat) : Nat :=
  if c.value 0 = 1 then k else c.cap - k

private theorem orientCount_bound {m : Nat} (c : SignedColumn m) {k : Nat} (bound : k ≤ c.cap) :
    c.orientCount k ≤ c.cap := by
  unfold SignedColumn.orientCount
  split <;> omega

private theorem orientCount_involution {m : Nat} (c : SignedColumn m) {k : Nat} (bound : k ≤ c.cap) :
    c.orientCount (c.orientCount k) = k := by
  by_cases h : c.value 0 = 1 <;> simp [SignedColumn.orientCount, h, Nat.sub_sub_self bound]

private theorem orientCount_contribution {m : Nat} (c : SignedColumn m) {k : Nat} (bound : k ≤ c.cap)
    (j : Fin (m + 1)) :
    c.shift j + (c.orientCount k : Int) * normalizedColumn c.orient j = (k : Int) * c.value j := by
  rcases c.sign 0 with h | h
  · simp [SignedColumn.shift, SignedColumn.orientCount, h, normal_value_positive c h]
  · have hnot : c.value 0 ≠ 1 := by omega
    simp only [SignedColumn.shift, SignedColumn.orientCount, ite_eq_right hnot,
      normal_value_negative c h, Int.ofNat_sub bound]
    ring

private theorem orientation_exact {m : Nat} (cols : List (SignedColumn m))
    (y : Fin (m + 1) → Int) :
    originalReachable cols y ↔
      normalizedReachable (cols.map SignedColumn.orient) (fun j => y j - orientationOffset cols j) := by
  induction cols generalizing y with
  | nil => simp [originalReachable, normalizedReachable, orientationOffset]
  | cons c rest ih =>
    constructor
    · rintro ⟨k, hk, before⟩
      refine ⟨c.orientCount k, orientCount_bound c hk, ?_⟩
      have got := (ih _).mp before
      convert got using 1
      funext j
      have step := orientCount_contribution c hk j
      dsimp [orientationOffset]
      omega
    · rintro ⟨u, hu, before⟩
      change u ≤ c.cap at hu
      have hk := orientCount_bound c hu
      refine ⟨c.orientCount u, hk, (ih _).mpr ?_⟩
      convert before using 1
      funext j
      have step := orientCount_contribution c hk j
      rw [orientCount_involution c hu] at step
      dsimp [orientationOffset]
      omega

private def asSigned {m : Nat} (c : ScoreColumn m) : SignedColumn m :=
  ⟨c.vector, c.cap, c.isSign⟩

private theorem same_reachable {m : Nat} (cs : List (ScoreColumn m))
    (x : Fin (m + 1) → Int) :
    originalReachable (cs.map asSigned) x ↔ reachable cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c rest ih =>
    have conversion (t : Nat) : x - t • c.vector = fun j => x j - (t : Int) * c.vector j := by
      funext j
      simp [Pi.sub_apply, nsmul_eq_mul]
    constructor
    · rintro ⟨t, ht, hx⟩
      refine ⟨⟨t, Nat.lt_succ_of_le ht⟩, (ih _).mp ?_⟩
      rw [conversion]
      exact hx
    · rintro ⟨t, hx⟩
      refine ⟨t.val, Nat.le_of_lt_succ t.isLt, (ih _).mpr ?_⟩
      change reachable rest (fun j => x j - (t.val : Int) * c.vector j)
      rwa [← conversion]

private theorem signed_capacity_eq {m : Nat} (columns : List (ScoreColumn m)) :
    totalCapacity ((columns.map asSigned).map SignedColumn.orient) = capacity columns := by
  induction columns with
  | nil => rfl
  | cons c cs ih =>
    change c.cap + totalCapacity ((cs.map asSigned).map SignedColumn.orient) =
      c.cap + capacity cs
    rw [ih]

private def heightCandidate {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1)^m))
    (table : Vector (Option Int) ((Q + 1)^m)) (off : Fin (m+1) → Int)
    (i : Fin ((Q + 1)^m)) : Option Int :=
  (table.get i).map (fun h => rowMinimum (fun j => off j + 2 * restoreScores (index.symm i) h j))

private theorem heightCandidate_spec {m Q : Nat} (index : Box m Q ≃ Fin ((Q + 1)^m))
    (cols : List (DifferenceColumn m)) (off : Fin (m+1) → Int) (z : Int) :
    achieves (best ((List.finRange ((Q + 1)^m)).map
      (heightCandidate index (allHeightTable index cols) off))) z ↔
    ∃ d : Box m Q, ∃ h, allHeights index cols d = some h ∧
      ∀ j, z ≤ off j + 2 * restoreScores d h j := by
  rw [achieves_best]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, value, eqn, hvalue⟩
    obtain ⟨h, haveHeight, rfl⟩ := Option.map_eq_some_iff.mp eqn
    refine ⟨index.symm i, h, ?_, (le_rowMinimum _ _).mp hvalue⟩
    rw [← allHeightTable_get, Equiv.apply_symm_apply]
    exact haveHeight
  · rintro ⟨d, h, hit, bound⟩
    refine ⟨_, ⟨index d, List.mem_finRange _, rfl⟩,
      rowMinimum (fun j => off j + 2 * restoreScores d h j), ?_, (le_rowMinimum _ _).mpr bound⟩
    simp [heightCandidate, allHeightTable_get, hit]

private def compactBest {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → ↥M) : Option Int :=
  let Q := k * (r / 2)
  let row := fun j => (rows j).val
  let columns := ((groupList M).map (groupColumn M r row)).map asSigned
  let normalized := columns.map SignedColumn.orient
  let index := cubeIndex (Q + 1) m
  let table := allHeightTable index normalized
  let offset := fun j => rowOffset M r row j + 2 * orientationOffset columns j
  best ((List.finRange ((Q + 1)^m)).map (heightCandidate index table offset))

private theorem compactBest_spec {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (z : Int) :
    achieves (compactBest M r rows) z ↔ achieves (groupedBest M r rows) z := by
  rw [groupedBest_correct M r rows complete, grouped_scores_iff M r rows complete]
  let row := fun j => (rows j).val
  let columns := (groupList M).map (groupColumn M r row)
  let signed := columns.map asSigned
  let off := fun j => rowOffset M r row j + 2 * orientationOffset signed j
  have cap : totalCapacity (signed.map SignedColumn.orient) ≤ k * (r / 2) :=
    ((signed_capacity_eq columns).trans (group_capacity M r row)).le
  change achieves (best ((List.finRange ((k * (r/2) + 1)^m)).map
      (heightCandidate (cubeIndex (k * (r/2) + 1) m)
        (allHeightTable (cubeIndex (k * (r/2) + 1) m) (signed.map SignedColumn.orient)) off))) z ↔ _
  rw [heightCandidate_spec, optimal_threshold _ cap]
  constructor
  · rintro ⟨x, hf, hs⟩
    let y := fun j => x j + orientationOffset signed j
    have hh : (fun j => y j - orientationOffset signed j) = x := by
      funext j
      simp [y]
    refine ⟨y, (same_reachable columns y).mp ((orientation_exact signed y).mpr (hh.symm ▸ hf)), ?_⟩
    intro j
    have hj := hs j
    dsimp [y, off, row] at *
    omega
  · rintro ⟨y, hf, hs⟩
    refine ⟨fun j => y j - orientationOffset signed j, ?_, ?_⟩
    · exact (orientation_exact signed y).mp ((same_reachable columns y).mpr hf)
    · intro j
      have hj := hs j
      dsimp [off, row] at *
      omega

private theorem option_eq_of_achieves {x y : Option Int}
    (h : ∀ z, achieves x z ↔ achieves y z) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => simpa [achieves] using (h b).mpr ⟨b, rfl, le_rfl⟩
  | some a =>
    obtain ⟨b, rfl, ab⟩ := (h a).mp ⟨a, rfl, le_rfl⟩
    obtain ⟨d, eqn, bd⟩ := (h b).mpr ⟨b, rfl, le_rfl⟩
    have eqn' : a = d := Option.some.inj eqn
    congr 1
    omega

def compactRectangleTick {k m : Nat} (D r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) : Option Nat :=
  (compactBest M r rows).map
    (fun level => ((2 * (r + 1) * D - (k : Int) * r + level) / 2).toNat)

private theorem compact_rectangle_tick_eq {k m : Nat} (D r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) :
    compactRectangleTick D r M rows = rectangleTick D r M rows := by
  unfold compactRectangleTick rectangleTick
  rw [option_eq_of_achieves (compactBest_spec M r rows complete)]

open Classical in
private noncomputable def columnVisitBudget {m : Nat} (Q : Nat)
    (active : Finset (Fin m)) : Nat :=
  if nonempty : active.Nonempty then
    2 * (Q + 1) ^ m +
      4 * ∑ root : Roots Q active, (endPosition active nonempty Q (fun j => (root.val j).val) + 1)
  else (Q + 1) ^ m

open Classical in
private theorem columnVisitBudget_le {m : Nat} (Q : Nat) (active : Finset (Fin m)) :
    columnVisitBudget Q active ≤ 6 * (Q + 1) ^ m := by
  unfold columnVisitBudget
  split
  · rename_i nonempty
    rw [box_line_count Q active nonempty]
    omega
  · omega

private theorem sumColumnVisitBudget_le {m : Nat} (Q : Nat) (cols : List (DifferenceColumn m)) :
    (cols.map (fun c => columnVisitBudget Q c.active)).sum ≤ 6 * cols.length * (Q + 1) ^ m := by
  induction cols with
  | nil => simp
  | cons c rest ih =>
    have one := columnVisitBudget_le Q c.active
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.add_mul, Nat.add_comm (6 * rest.length * (Q + 1) ^ m)]
    omega

/-- Count table initialization, each group's directory and output entries, four passes
over each nonzero group's lines, and one final read of each height. For a zero direction,
count its one update pass. Group construction, index generation, candidate collection and
reduction, coordinate work, and arithmetic bit costs are outside this budget. -/
noncomputable def compactVisitBudget {k m : Nat} (r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) : Nat :=
  let Q := k * (r / 2)
  let cols := (((groupList M).map (groupColumn M r (fun j => (rows j).val))).map asSigned).map
    SignedColumn.orient
  2 * (Q + 1) ^ m + (cols.map (fun c => columnVisitBudget Q c.active)).sum

/-- The smaller table returns the reference tick. The bound applies to the passes
specified by `compactVisitBudget` at radius `r`, for `m + 1` enumerated rows. -/
theorem compact_rectangle_tick_spec {k m : Nat} (D r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) :
    compactRectangleTick D r M rows = rectangleTick D r M rows ∧
      compactVisitBudget r M rows ≤ (6 * (groupList M).length + 2) * (k * (r / 2) + 1) ^ m := by
  refine ⟨compact_rectangle_tick_eq D r M rows complete, ?_⟩
  unfold compactVisitBudget
  dsimp only
  have bound := sumColumnVisitBudget_le (k * (r / 2))
    ((((groupList M).map (groupColumn M r (fun j => (rows j).val))).map asSigned).map SignedColumn.orient)
  simp only [List.length_map] at bound
  rw [Nat.add_mul]
  omega

/-- The compressed evaluator agrees with the exact four-singleton fixture. -/
theorem four_singletons_tick_two :
    compactRectangleTick 5 1 _ (listedRows fourSingletons) = some 7 := by decide +kernel


end D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
