/- GID: D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/TreeGroupedFillTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick.tree_rectangle_tick_spec; instance=D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick.path_rectangle
   digest: Tree-edge differences and signed line scans retain exact fill ticks. -/

import D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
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

namespace SignedLines

private abbrev Box {n : Nat} (width : Fin n → Nat) := (j : Fin n) → Fin (width j + 1)

private def reflect {n : Nat} (neg : Finset (Fin n)) (width : Fin n → Nat)
    (x : Box width) : Box width := fun j =>
  if j ∈ neg then ⟨width j - (x j).val, by omega⟩ else x j

private theorem reflect_twice {n : Nat} (neg : Finset (Fin n)) (width : Fin n → Nat)
    (x : Box width) :
    reflect neg width (reflect neg width x) = x := by
  funext j
  apply Fin.ext
  by_cases h : j ∈ neg
  · simp only [reflect, ite_eq_left h]
    have hx := (x j).isLt
    omega
  · simp [reflect, h]

private def step {n : Nat} (pos neg : Finset (Fin n)) (j : Fin n) : Int :=
  if j ∈ neg then -1 else if j ∈ pos then 1 else 0

private theorem reflected_transition {n : Nat} (pos neg : Finset (Fin n))
    (width : Fin n → Nat) (x y : Box width) (t : Nat) :
    (∀ j, ((y j).val : Int) = (x j).val + (t : Int) * step pos neg j) ↔
      ∀ j, (reflect neg width y j).val =
        (reflect neg width x j).val + if j ∈ pos ∪ neg then t else 0 := by
  have point (j : Fin n) :
      ((y j).val : Int) = (x j).val + (t : Int) * step pos neg j ↔
        (reflect neg width y j).val =
        (reflect neg width x j).val + if j ∈ pos ∪ neg then t else 0 := by
    have hx := (x j).isLt
    have hy := (y j).isLt
    by_cases hneg : j ∈ neg
    · simp only [step, reflect, hneg, ite_true, Finset.mem_union, or_true, mul_neg,
        mul_one]
      omega
    · by_cases hpos : j ∈ pos
      · simp only [step, reflect, hneg, hpos, ite_false, ite_true, Finset.mem_union, true_or,
          mul_one]
        omega
      · simp only [step, reflect, hneg, hpos, ite_false, Finset.mem_union, or_self,
          mul_zero, add_zero]
        omega
  exact ⟨fun h j => (point j).mp (h j), fun h j => (point j).mpr (h j)⟩

private def position {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) (x : Box width) : Nat :=
  (active.image (fun j => (x j).val)).min' (ha.image _)

private def root {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) (x : Box width) : Box width :=
  fun j => if j ∈ active then ⟨(x j).val - position active ha x, by
    have hx := (x j).isLt
    omega⟩ else x j

private def start {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (x : Box width) : Prop :=
  ∃ j ∈ active, (x j).val = 0

instance {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n)) :
    DecidablePred (start (width := width) active) :=
  fun x => inferInstanceAs (Decidable (∃ j ∈ active, (x j).val = 0))

private def last {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) (root : Box width) : Nat :=
  (active.image (fun j => width j - (root j).val)).min' (ha.image _)

private theorem last_spec {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) (r : Box width) (p : Nat) :
    p ≤ last active ha r ↔ ∀ j ∈ active, (r j).val + p ≤ width j := by
  unfold last
  rw [Finset.le_min'_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor <;> intro h j hj
  · have hsub := h j hj
    have hr := (r j).isLt
    omega
  · have hsum := h j hj
    omega

private def entry {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) (r : Box width) (p : Fin (last active ha r + 1)) :
    Box width := fun j =>
  if hj : j ∈ active then ⟨(r j).val + p.val,
    Nat.lt_succ_of_le ((last_spec active ha r _).mp (Nat.le_of_lt_succ p.isLt) j hj)⟩
  else r j

private def lineIndex {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) (x : Box width) :
    Σ r : {x : Box width // start active x}, Fin (last active ha r.val + 1) := by
  let p := position active ha x
  let r := root active ha x
  have hstart : start active r := by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (active.image (fun j => (x j).val)) (ha.image _))
    exact ⟨j, hj, by simp [r, root, hj, position, heq]⟩
  have hp : p ≤ last active ha r := (last_spec active ha r _).mpr (by
    intro j hj
    have hx := (x j).isLt
    have hlower : p ≤ (x j).val := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
    simp only [r, root, ite_eq_left hj]
    omega)
  exact ⟨⟨r, hstart⟩, ⟨p, Nat.lt_succ_of_le hp⟩⟩

private theorem lineIndex_point {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) (x : Box width) :
    entry active ha (lineIndex active ha x).1.val (lineIndex active ha x).2 = x := by
  funext j
  apply Fin.ext
  by_cases hj : j ∈ active
  · simp only [lineIndex, entry, root, dite_eq_left hj, ite_eq_left hj]
    exact Nat.sub_add_cancel (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj))
  · simp [lineIndex, entry, root, hj]

private theorem line_transition {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) {r s : Box width} (hr : start active r) (hs : start active s)
    (p : Fin (last active ha r + 1)) (q : Fin (last active ha s + 1)) (t : Nat) :
    (∀ j, (entry active ha s q j).val =
      (entry active ha r p j).val + if j ∈ active then t else 0) ↔
      r = s ∧ q.val = p.val + t := by
  constructor
  · intro h
    obtain ⟨u, hu, ru⟩ := hr
    obtain ⟨v, hv, sv⟩ := hs
    have hu' := h u
    have hv' := h v
    simp only [entry, dite_eq_left hu, ite_eq_left hu, ru, Nat.zero_add] at hu'
    simp only [entry, dite_eq_left hv, ite_eq_left hv, sv, Nat.zero_add] at hv'
    have ht : q.val = p.val + t := by omega
    refine ⟨?_, ht⟩
    funext j
    apply Fin.ext
    have hj := h j
    by_cases hactive : j ∈ active
    · simp only [entry, dite_eq_left hactive, ite_eq_left hactive] at hj
      omega
    · simpa [entry, hactive] using hj.symm
  · rintro ⟨rfl, ht⟩ j
    by_cases hj : j ∈ active
    · simp only [entry, dite_eq_left hj, ite_eq_left hj, ht, Nat.add_assoc]
    · simp [entry, hj]

private def boxByLines {n : Nat} {width : Fin n → Nat} (active : Finset (Fin n))
    (ha : active.Nonempty) :
    (Σ r : {x : Box width // start active x},
      Fin (last active ha r.val + 1)) ≃ Box width := by
  let encode (x : Σ r : {x : Box width // start active x}, Fin (last active ha r.val + 1)) :=
    entry active ha x.1.val x.2
  refine ⟨encode, lineIndex active ha, ?_, lineIndex_point active ha⟩
  have unique : Function.Injective encode := by
    rintro ⟨⟨r, hr⟩, p⟩ ⟨⟨s, hs⟩, q⟩ h
    change entry active ha r p = entry active ha s q at h
    have ht := (line_transition active ha hr hs p q 0).mp (fun j => by
      simpa using congrArg Fin.val (congrFun h.symm j))
    obtain ⟨rfl, ht⟩ := ht
    have hpos : q = p := Fin.ext (by simpa using ht)
    subst q
    rfl
  intro rp
  exact unique (lineIndex_point active ha (encode rp))

private def signedLines {n : Nat} (pos neg : Finset (Fin n)) (width : Fin n → Nat)
    (h : (pos ∪ neg).Nonempty) :
    (Σ r : {x : Box width // start (pos ∪ neg) x},
      Fin (last (pos ∪ neg) h r.val + 1)) ≃ Box width :=
  (boxByLines (pos ∪ neg) h).trans
    { toFun := reflect neg width
      invFun := reflect neg width
      left_inv := reflect_twice neg width
      right_inv := reflect_twice neg width }

private theorem signed_line_visits {n : Nat} {width : Fin n → Nat}
    (pos neg : Finset (Fin n)) (h : (pos ∪ neg).Nonempty) :
    ∑ r : {x : Box width // start (pos ∪ neg) x}, (last (pos ∪ neg) h r.val + 1) =
      ∏ j : Fin n, (width j + 1) := by
  classical
  simpa only [Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_congr (signedLines pos neg width h)

private theorem signed_line_transition {n : Nat} {width : Fin n → Nat}
    (pos neg : Finset (Fin n)) (h : (pos ∪ neg).Nonempty)
    {r s : Box width} (hr : start (pos ∪ neg) r) (hs : start (pos ∪ neg) s)
    (p : Fin (last (pos ∪ neg) h r + 1)) (q : Fin (last (pos ∪ neg) h s + 1))
    (t : Nat) :
    (∀ j, ((signedLines pos neg width h ⟨⟨s, hs⟩, q⟩ j).val : Int) =
      (signedLines pos neg width h ⟨⟨r, hr⟩, p⟩ j).val + (t : Int) * step pos neg j) ↔
      r = s ∧ q.val = p.val + t := by
  rw [reflected_transition]
  change (∀ j, (reflect neg width (reflect neg width (entry (pos ∪ neg) h s q)) j).val =
    (reflect neg width (reflect neg width (entry (pos ∪ neg) h r p)) j).val +
      if j ∈ pos ∪ neg then t else 0) ↔ _
  simp only [reflect_twice]
  exact line_transition (pos ∪ neg) h hr hs p q t

private def predecessorPosition {length : Nat} (p : Fin length) (t : Nat) : Fin length :=
  ⟨p.val - t, lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩

private theorem signed_predecessor {n : Nat} {width : Fin n → Nat}
    (pos neg : Finset (Fin n)) (h : (pos ∪ neg).Nonempty)
    (s : {x : Box width // start (pos ∪ neg) x}) (q : Fin (last (pos ∪ neg) h s.val + 1))
    (x : Box width) (t : Nat) :
    (∀ j, ((signedLines pos neg width h ⟨s, q⟩ j).val : Int) =
      (x j).val + (t : Int) * step pos neg j) ↔
    t ≤ q.val ∧ x = signedLines pos neg width h ⟨s, predecessorPosition q t⟩ := by
  let lines := signedLines pos neg width h
  constructor
  · intro hx
    let rp := lines.symm x
    have hit : x = lines rp := (Equiv.apply_symm_apply lines x).symm
    obtain ⟨⟨r, hr⟩, p⟩ := rp
    rw [hit] at hx
    obtain ⟨hr', hp⟩ := (signed_line_transition pos neg h hr s.property p q t).mp hx
    refine ⟨by omega, ?_⟩
    subst r
    have hp' : p = predecessorPosition q t := Fin.ext (by
      dsimp [predecessorPosition]
      omega)
    exact hp' ▸ hit
  · rintro ⟨ht, rfl⟩
    apply (signed_line_transition pos neg h s.property s.property _ _ _).mpr
    exact ⟨rfl, by simpa [predecessorPosition] using (Nat.sub_add_cancel ht).symm⟩

private theorem signed_window_transfer {n : Nat} {width : Fin n → Nat}
    (pos neg : Finset (Fin n)) (h : (pos ∪ neg).Nonempty)
    (s : {x : Box width // start (pos ∪ neg) x}) (q : Fin (last (pos ∪ neg) h s.val + 1))
    (height : Box width → Option Int) (cap : Nat) (z : Int) :
    (∃ (t : Nat), t ≤ cap ∧ t ≤ q.val ∧ ∃ old,
      height (signedLines pos neg width h ⟨s, predecessorPosition q t⟩) = some old ∧
        z ≤ old + t) ↔
    ∃ (t : Nat), t ≤ cap ∧ ∃ (x : Box width) (old : Int),
      (∀ j, ((signedLines pos neg width h ⟨s, q⟩ j).val : Int) =
        (x j).val + (t : Int) * step pos neg j) ∧
      height x = some old ∧ z ≤ old + t := by
  constructor
  · rintro ⟨t, hcap, hq, old, hheight, hz⟩
    exact ⟨t, hcap, _, old, (signed_predecessor pos neg h s q _ t).mpr ⟨hq, rfl⟩,
      hheight, hz⟩
  · rintro ⟨t, hcap, x, old, arrows, hheight, hz⟩
    obtain ⟨hq, rfl⟩ := (signed_predecessor pos neg h s q x t).mp arrows
    exact ⟨t, hcap, hq, old, hheight, hz⟩

private structure Column (n : Nat) where
  positive : Finset (Fin n)
  negative : Finset (Fin n)
  capacity : Nat

private def Column.moves {n : Nat} {width : Fin n → Nat} (c : Column n)
    (x y : Box width) (t : Nat) : Prop :=
  ∀ j, ((y j).val : Int) = (x j).val + (t : Int) * step c.positive c.negative j

private def update {n : Nat} {width : Fin n → Nat} (c : Column n)
    (height : Box width → Option Int) (y : Box width) : Option Int :=
  if active : (c.positive ∪ c.negative).Nonempty then
    let lines := signedLines c.positive c.negative width active
    let idx := lines.symm y
    let length := last (c.positive ∪ c.negative) active idx.1.val + 1
    let input (i : Nat) :=
      if hi : i < length then height (lines ⟨idx.1, ⟨i, hi⟩⟩) else none
    ((stepHeightLine c.capacity length input)[idx.2.val]?).join
  else (height y).map fun h => h + c.capacity

private theorem update_threshold {n : Nat} {width : Fin n → Nat} (c : Column n)
    (height : Box width → Option Int) (y : Box width) (z : Int) :
    (∃ h, update c height y = some h ∧ z ≤ h) ↔
    ∃ (t : Nat), t ≤ c.capacity ∧ ∃ (x : Box width) (old : Int),
      c.moves x y t ∧ height x = some old ∧ z ≤ old + t := by
  classical
  unfold update
  split
  · rename_i active
    let lines := signedLines c.positive c.negative width active
    let idx := lines.symm y
    let length := last (c.positive ∪ c.negative) active idx.1.val + 1
    let input (i : Nat) :=
      if hi : i < length then height (lines ⟨idx.1, ⟨i, hi⟩⟩) else none
    change (∃ h, ((stepHeightLine c.capacity length input)[idx.2.val]?).join = some h ∧
      z ≤ h) ↔ _
    rw [stepHeightLine_threshold c.capacity length input idx.2.val idx.2.isLt z]
    have inputEq (t : Nat) :
        input (idx.2.val - t) = height (lines ⟨idx.1, predecessorPosition idx.2 t⟩) := by
      unfold input predecessorPosition
      rw [dite_eq_left (lt_of_le_of_lt (Nat.sub_le _ _) idx.2.isLt)]
    simp only [inputEq]
    have transfer :=
      signed_window_transfer c.positive c.negative active idx.1 idx.2 height c.capacity z
    change (∃ t ≤ c.capacity, t ≤ idx.2.val ∧ ∃ old,
      height (signedLines c.positive c.negative width active
        ⟨idx.1, predecessorPosition idx.2 t⟩) = some old ∧ z ≤ old + t) ↔ _
    have yEq : signedLines c.positive c.negative width active ⟨idx.1, idx.2⟩ = y :=
      lines.apply_symm_apply y
    rwa [yEq] at transfer
  · rename_i active
    have neg (j : Fin n) : j ∉ c.negative := by
      intro hj
      exact active ⟨j, Finset.mem_union.mpr (Or.inr hj)⟩
    have pos (j : Fin n) : j ∉ c.positive := by
      intro hj
      exact active ⟨j, Finset.mem_union.mpr (Or.inl hj)⟩
    have same (x : Box width) (t : Nat) : c.moves x y t ↔ x = y := by
      simp only [Column.moves, step, neg, pos, ite_false, mul_zero, add_zero,
        Int.natCast_inj]
      constructor
      · intro h
        exact funext fun j => Fin.ext (h j).symm
      · rintro rfl j
        rfl
    constructor
    · rintro ⟨_, hit, hz⟩
      obtain ⟨old, hOld, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨c.capacity, le_rfl, y, old, (same _ _).mpr rfl, hOld, hz⟩
    · rintro ⟨t, ht, x, old, move, hOld, hz⟩
      obtain rfl := (same x t).mp move
      exact ⟨old + c.capacity, by simp [hOld], by omega⟩

private def reachable {n : Nat} {width : Fin n → Nat} (initial : Box width)
    : List (Column n) → Box width → Int → Prop
  | [], x, h => x = initial ∧ h = 0
  | c :: cs, y, h => ∃ (t : Nat), t ≤ c.capacity ∧
    ∃ x old, c.moves x y t ∧ reachable initial cs x old ∧ h = old + t

private def heightTable {n : Nat} {width : Fin n → Nat} (initial : Box width)
    : List (Column n) → Box width → Option Int
  | [], x => if x = initial then some 0 else none
  | c :: cs, y => update c (heightTable initial cs) y

private theorem heightTable_threshold {n : Nat} {width : Fin n → Nat} (initial : Box width)
    (cols : List (Column n)) (y : Box width) (z : Int) :
    (∃ h, heightTable initial cols y = some h ∧ z ≤ h) ↔
    ∃ old, reachable initial cols y old ∧ z ≤ old := by
  induction cols generalizing y z with
  | nil =>
    by_cases same : y = initial <;> simp [heightTable, reachable, same]
  | cons c cs ih =>
    simp only [heightTable, update_threshold, reachable]
    constructor
    · rintro ⟨t, ht, x, h, move, hhit, hscore⟩
      obtain ⟨old, oldReachable, oldLarge⟩ := (ih x (z - t)).mp ⟨h, hhit, by omega⟩
      exact ⟨old + t, ⟨t, ht, x, old, move, oldReachable, rfl⟩, by omega⟩
    · rintro ⟨_, ⟨t, ht, x, old, move, oldReachable, rfl⟩, hz⟩
      obtain ⟨best, bestHit, bestLarge⟩ := (ih x (z - t)).mpr ⟨old, oldReachable, by omega⟩
      exact ⟨t, ht, x, best, move, bestHit, by omega⟩

private def boxCard {n : Nat} (width : Fin n → Nat) : Nat :=
  ∏ j, (width j + 1)

private def boxIndex : {n : Nat} → (width : Fin n → Nat) → Box width ≃ Fin (boxCard width)
  | 0, width =>
    { toFun := fun _ => ⟨0, by simp [boxCard]⟩
      invFun := fun _ j => j.elim0
      left_inv := fun x => funext fun j => j.elim0
      right_inv := fun y => Fin.ext (by
        have bound : y.val < 1 := by simpa [boxCard] using y.isLt
        change 0 = y.val
        omega) }
  | n + 1, width =>
    (Fin.consEquiv (fun j => Fin (width j + 1))).symm.trans
      (((Equiv.refl (Fin (width 0 + 1))).prodCongr (boxIndex (fun j => width j.succ))).trans
        (finProdFinEquiv.trans (finCongr (by simp [boxCard, Fin.prod_univ_succ]))))

private def lineArray {n : Nat} {width : Fin n → Nat} (c : Column n)
    (active : (c.positive ∪ c.negative).Nonempty)
    (height : Box width → Option Int)
    (r : {x : Box width // start (c.positive ∪ c.negative) x}) :
    Array (Option Int) :=
  let lines := signedLines c.positive c.negative width active
  let n := last (c.positive ∪ c.negative) active r.val + 1
  stepHeightLine c.capacity n fun i =>
    if hi : i < n then height (lines ⟨r, ⟨i, hi⟩⟩) else none

private def directory {n : Nat} {width : Fin n → Nat} (c : Column n)
    (active : (c.positive ∪ c.negative).Nonempty) (height : Box width → Option Int) :
    Array (Array (Option Int)) :=
  Array.ofFn fun i : Fin (boxCard width) =>
    let r := (boxIndex width).symm i
    if hs : start (c.positive ∪ c.negative) r then lineArray c active height ⟨r, hs⟩ else #[]

private def readLine (table : Array (Array (Option Int))) (row position : Nat) : Option Int :=
  ((table[row]?).bind (·[position]?)).join

private def tableUpdate {n : Nat} {width : Fin n → Nat} (c : Column n)
    (height : Box width → Option Int) : Vector (Option Int) (boxCard width) :=
  if active : (c.positive ∪ c.negative).Nonempty then
    let table := directory c active height
    let lines := signedLines c.positive c.negative width active
    Vector.ofFn fun i =>
      let r := lines.symm ((boxIndex width).symm i)
      readLine table (boxIndex width r.1.val).val r.2.val
  else Vector.ofFn fun i => (height ((boxIndex width).symm i)).map (· + c.capacity)

private theorem tableUpdate_get {n : Nat} {width : Fin n → Nat} (c : Column n)
    (height : Box width → Option Int) (x : Box width) :
    (tableUpdate c height).get (boxIndex width x) = update c height x := by
  have getOfFn (f : Fin (boxCard width) → Option Int) (i : Fin (boxCard width)) :
      (Vector.ofFn f).get i = f i := by
    change (Vector.ofFn f)[i.val] = _
    rw [Vector.getElem_ofFn]
  by_cases active : (c.positive ∪ c.negative).Nonempty
  · simp only [tableUpdate, update, active, dite_true, getOfFn, Equiv.symm_apply_apply]
    let lines := signedLines c.positive c.negative width active
    let r := lines.symm x
    have hi : (boxIndex width r.1.val).val < (directory c active height).size := by
      simp [directory]
    rw [(boxIndex width).symm_apply_apply x]
    change readLine (directory c active height) (boxIndex width r.1.val).val r.2.val = _
    unfold readLine
    rw [Array.getElem?_eq_getElem hi]
    have rd (i : Fin (boxCard width)) : (directory c active height)[i.val]'(by simp [directory]) =
        (if hr : start (c.positive ∪ c.negative) ((boxIndex width).symm i) then
          lineArray c active height ⟨(boxIndex width).symm i, hr⟩ else #[]) := by
      simp [directory]
    rw [rd]
    rw [(boxIndex width).symm_apply_apply r.1.val]
    rw [dite_eq_left r.1.property]
    rfl
  · simp [tableUpdate, update, active, getOfFn]

private def allHeightTables {n : Nat} {width : Fin n → Nat} (initial : Box width) :
    List (Column n) → Vector (Option Int) (boxCard width)
  | [] => Vector.ofFn fun i => if (boxIndex width).symm i = initial then some 0 else none
  | c :: cs =>
    let previous := allHeightTables initial cs
    tableUpdate c (fun x => previous.get (boxIndex width x))

private theorem allHeightTables_get {n : Nat} {width : Fin n → Nat} (initial : Box width)
    (cols : List (Column n)) (x : Box width) :
    (allHeightTables initial cols).get (boxIndex width x) = heightTable initial cols x := by
  induction cols generalizing x with
  | nil =>
    change (Vector.ofFn fun i => if (boxIndex width).symm i = initial then some (0 : Int) else
      none)[(boxIndex width x).val] = _
    simp [heightTable]
  | cons c cs ih =>
    simp only [allHeightTables, heightTable, tableUpdate_get]
    rw [funext ih]

private def rawReach {n : Nat} : List (Column n) → (Fin n → Int) → Int → Prop
  | [], d, h => d = 0 ∧ h = 0
  | c :: cs, d, h => ∃ (t : Nat), t ≤ c.capacity ∧ ∃ old,
    rawReach cs (fun j => d j - (t : Int) * step c.positive c.negative j) old ∧
      h = old + t

private def negativeCapacity {n : Nat} (j : Fin n) (cols : List (Column n)) : Nat :=
  (cols.map fun c => if j ∈ c.negative then c.capacity else 0).sum

private def positiveCapacity {n : Nat} (j : Fin n) (cols : List (Column n)) : Nat :=
  (cols.map fun c => if j ∈ c.positive ∧ j ∉ c.negative then c.capacity else 0).sum

private theorem rawReach_bounds {n : Nat} (cols : List (Column n)) (d : Fin n → Int) (h : Int)
    (reach : rawReach cols d h) (j : Fin n) :
    -(negativeCapacity j cols : Int) ≤ d j ∧ d j ≤ positiveCapacity j cols := by
  induction cols generalizing d h with
  | nil =>
    obtain ⟨rfl, _⟩ := reach
    simp [negativeCapacity, positiveCapacity]
  | cons c cs ih =>
    obtain ⟨t, ht, old, smaller, _⟩ := reach
    have bound := ih _ _ smaller
    change -(negativeCapacity j cs : Int) ≤ d j - (t : Int) * step c.positive c.negative j ∧
      d j - (t : Int) * step c.positive c.negative j ≤ positiveCapacity j cs at bound
    simp only [negativeCapacity, positiveCapacity, List.map_cons, List.sum_cons, Int.natCast_add]
    by_cases neg : j ∈ c.negative
    · simp [step, neg] at bound
      simp only [neg, ite_true, not_true_eq_false, and_false, ite_false, Int.natCast_zero, zero_add]
      unfold negativeCapacity positiveCapacity at bound
      omega
    · by_cases pos : j ∈ c.positive
      · simp [step, neg, pos] at bound
        simp only [neg, pos, not_false_eq_true, true_and, ite_true, ite_false, Int.natCast_zero,
          zero_add]
        unfold negativeCapacity positiveCapacity at bound
        omega
      · simpa [step, neg, pos, negativeCapacity, positiveCapacity] using bound

private def delta {n : Nat} {width : Fin n → Nat} (initial x : Box width) (j : Fin n) : Int :=
  (x j).val - (initial j).val

private theorem boxed_reachable_iff {n : Nat} {width : Fin n → Nat} (initial : Box width)
    (cols : List (Column n))
    (lo : ∀ j, negativeCapacity j cols ≤ (initial j).val)
    (hi : ∀ j, (initial j).val + positiveCapacity j cols ≤ width j)
    (x : Box width) (h : Int) :
    reachable initial cols x h ↔ rawReach cols (delta initial x) h := by
  induction cols generalizing x h with
  | nil =>
    simp only [reachable, rawReach]
    have equal : x = initial ↔ delta initial x = 0 := by
      constructor
      · rintro rfl
        funext j
        simp [delta]
      · intro hs
        funext j
        apply Fin.ext
        have hj := congrFun hs j
        simp [delta] at hj
        omega
    rw [equal]
  | cons c cs ih =>
    have smallerLo (j : Fin n) : negativeCapacity j cs ≤ (initial j).val :=
      (Nat.le_add_left _ _).trans (lo j)
    have smallerHi (j : Fin n) : (initial j).val + positiveCapacity j cs ≤ width j :=
      (Nat.add_le_add_left (Nat.le_add_left _ _) _).trans (hi j)
    simp only [reachable, rawReach]
    constructor
    · rintro ⟨t, ht, y, old, move, oldReach, rfl⟩
      have del : delta initial y = fun j =>
        delta initial x j - (t : Int) * step c.positive c.negative j := by
        funext j
        have hj := move j
        unfold delta
        omega
      exact ⟨t, ht, old, del ▸ (ih smallerLo smallerHi y old).mp oldReach, rfl⟩
    · rintro ⟨t, ht, old, oldReach, rfl⟩
      let prev j := delta initial x j - (t : Int) * step c.positive c.negative j
      have fit (j : Fin n) : 0 ≤ prev j + (initial j).val ∧
          prev j + (initial j).val ≤ width j := by
        obtain ⟨hlo, hhi⟩ := rawReach_bounds cs prev old oldReach j
        have initLo := smallerLo j
        have initHi := smallerHi j
        omega
      let y : Box width := fun j => ⟨(prev j + (initial j).val).toNat, by
        obtain ⟨_, hup⟩ := fit j
        omega⟩
      have yval (j : Fin n) : ((y j).val : Int) = prev j + (initial j).val :=
        Int.toNat_of_nonneg (fit j).1
      have transition : c.moves y x t := by
        intro j
        rw [yval j]
        dsimp [prev, delta]
        omega
      have delEq : delta initial y = prev := by
        funext j
        unfold delta
        rw [yval j]
        omega
      refine ⟨t, ht, y, old, transition, (ih smallerLo smallerHi y old).mpr ?_, rfl⟩
      rw [delEq]
      exact oldReach

end SignedLines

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

open SignedLines TreeCoordinates

private def asColumn {m : Nat} (tree : Tree m) (c : ScoreColumn m) : Column m where
  positive := Finset.univ.filter (fun j => edgeStep tree c j = 1)
  negative := Finset.univ.filter (fun j => edgeStep tree c j = -1)
  capacity := c.cap

private theorem asColumn_step {m : Nat} (tree : Tree m) (c : ScoreColumn m) (j : Fin m) :
    step (asColumn tree c).positive (asColumn tree c).negative j = edgeStep tree c j := by
  rcases (edge_step_exact tree c j).2 with h | h | h <;> simp [step, asColumn, h]

private theorem restore_zero {m : Nat} (tree : Tree m) : restore tree 0 0 = 0 := by
  exact funext (restore_exact tree 0 0 (by simp))

private theorem restore_edge {m : Nat} (tree : Tree m) (diff : Fin m → Int) (h : Int)
    (j : Fin m) :
    restore tree diff h (tree.parent j) - restore tree diff h j.succ = 2 * diff j := by
  rw [restore_child]
  omega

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
    rw [allHeightTables_get, heightTable_threshold]
    have fitsLow (j) : negativeCapacity j columns ≤ (initial j).val := le_rfl
    have fitsHigh (j) : (initial j).val + positiveCapacity j columns ≤ width tree cols j := le_rfl
    simp only [boxed_reachable_iff initial columns fitsLow fitsHigh]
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
      obtain ⟨hl, hu⟩ := rawReach_bounds columns d h ha j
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

open Classical in
def visits {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) : Nat :=
  let b := width tree cols
  let work c := if h : (c.positive ∪ c.negative).Nonempty then
    2 * boxCard b +
      4 * ∑ root : {x : Box b // start (c.positive ∪ c.negative) x},
        (last (c.positive ∪ c.negative) h root.val + 1)
    else boxCard b
  2 * boxCard b + ((cols.map (asColumn tree)).map work).sum

private theorem visits_bound {m : Nat} (tree : Tree m) (cols : List (ScoreColumn m)) :
    visits tree cols ≤ (6 * cols.length + 2) * boxCard (width tree cols) := by
  classical
  let b := width tree cols
  let work (c : Column m) := if h : (c.positive ∪ c.negative).Nonempty then
    2 * boxCard b +
      4 * ∑ root : {x : Box b // start (c.positive ∪ c.negative) x},
        (last (c.positive ∪ c.negative) h root.val + 1)
    else boxCard b
  have one (c : Column m) : work c ≤ 6 * boxCard b := by
    unfold work boxCard
    split
    · rename_i h
      rw [signed_line_visits c.positive c.negative h]
      omega
    · omega
  have all (cs : List (Column m)) : (cs.map work).sum ≤ 6 * cs.length * boxCard b := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
        Nat.add_mul]
      have first := one c
      omega
  have total := all (cols.map (asColumn tree))
  simp only [List.length_map] at total
  change 2 * boxCard b + (List.map work (cols.map (asColumn tree))).sum ≤ _
  rw [Nat.add_mul]
  change _ ≤ 6 * cols.length * boxCard b + 2 * boxCard b
  omega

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
