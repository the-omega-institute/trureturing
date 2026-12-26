/- GID: D5/S3/Combinatorics/Polycubes/SignedBoxHeightScan
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/SignedBoxHeightScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick.tree_rectangle_tick_spec; instance=D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick.path_rectangle
   digest: Signed rectangular line scans preserve reachable height thresholds. -/

import D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-! Along each signed direction a rectangular box partitions into clipped lines. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan

open scoped BigOperators
open CompactGroupedFillTick

abbrev Box {n : Nat} (width : Fin n → Nat) := (j : Fin n) → Fin (width j + 1)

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

def step {n : Nat} (pos neg : Finset (Fin n)) (j : Fin n) : Int :=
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

structure Column (n : Nat) where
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

def boxCard {n : Nat} (width : Fin n → Nat) : Nat :=
  ∏ j, (width j + 1)

def boxIndex : {n : Nat} → (width : Fin n → Nat) → Box width ≃ Fin (boxCard width)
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

def allHeightTables {n : Nat} {width : Fin n → Nat} (initial : Box width) :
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

def rawReach {n : Nat} : List (Column n) → (Fin n → Int) → Int → Prop
  | [], d, h => d = 0 ∧ h = 0
  | c :: cs, d, h => ∃ (t : Nat), t ≤ c.capacity ∧ ∃ old,
    rawReach cs (fun j => d j - (t : Int) * step c.positive c.negative j) old ∧
      h = old + t

def negativeCapacity {n : Nat} (j : Fin n) (cols : List (Column n)) : Nat :=
  (cols.map fun c => if j ∈ c.negative then c.capacity else 0).sum

def positiveCapacity {n : Nat} (j : Fin n) (cols : List (Column n)) : Nat :=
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

def delta {n : Nat} {width : Fin n → Nat} (initial x : Box width) (j : Fin n) : Int :=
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

open Classical in
def visitBudget {n : Nat} (width : Fin n → Nat) (cols : List (Column n)) : Nat :=
  let work c := if h : (c.positive ∪ c.negative).Nonempty then
    2 * boxCard width +
      4 * ∑ root : {x : Box width // start (c.positive ∪ c.negative) x},
        (last (c.positive ∪ c.negative) h root.val + 1)
    else boxCard width
  2 * boxCard width + (cols.map work).sum

private theorem visitBudget_bound {n : Nat} (width : Fin n → Nat) (cols : List (Column n)) :
    visitBudget width cols ≤ (6 * cols.length + 2) * boxCard width := by
  classical
  let work (c : Column n) := if h : (c.positive ∪ c.negative).Nonempty then
    2 * boxCard width +
      4 * ∑ root : {x : Box width // start (c.positive ∪ c.negative) x},
        (last (c.positive ∪ c.negative) h root.val + 1)
    else boxCard width
  have one (c : Column n) : work c ≤ 6 * boxCard width := by
    unfold work boxCard
    split
    · rename_i h
      rw [signed_line_visits c.positive c.negative h]
      omega
    · omega
  have all (cs : List (Column n)) : (cs.map work).sum ≤ 6 * cs.length * boxCard width := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
        Nat.add_mul]
      have first := one c
      omega
  have bound := all cols
  change 2 * boxCard width + (List.map work cols).sum ≤ _
  rw [Nat.add_mul]
  omega

/-- The shared table preserves joint height thresholds and bounds the specified passes. -/
theorem height_table_spec {n : Nat} (width : Fin n → Nat) (cols : List (Column n)) (z : Int) :
    (∀ (initial : Box width) (_lo : ∀ j, negativeCapacity j cols ≤ (initial j).val)
      (_hi : ∀ j, (initial j).val + positiveCapacity j cols ≤ width j) (x : Box width),
      (∃ h, (allHeightTables initial cols).get (boxIndex width x) = some h ∧ z ≤ h) ↔
        ∃ h, rawReach cols (delta initial x) h ∧ z ≤ h) ∧
    (∀ (d : Fin n → Int) (h : Int) (j : Fin n), rawReach cols d h →
      -(negativeCapacity j cols : Int) ≤ d j ∧ d j ≤ positiveCapacity j cols) ∧
    visitBudget width cols ≤ (6 * cols.length + 2) * boxCard width := by
  refine ⟨?_, fun d h j reached => rawReach_bounds cols d h reached j, visitBudget_bound width cols⟩
  intro initial lo hi x
  rw [allHeightTables_get, heightTable_threshold]
  simp only [boxed_reachable_iff initial cols lo hi]

end D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan
