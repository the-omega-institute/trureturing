/- GID: D5/S3/Combinatorics/MeshPattern/MeshD006D016D020
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/MeshD006D016D020
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.MeshPattern.MeshD004]
   utility: none
   digest: Three explicit count-preserving bijections on 132-avoiding permutations. -/

/- admission_basis: escape-witness
   escape_witness: The three explicit literal count transports in result.
   Preregistration: https://github.com/the-omega-institute/trureturing/issues/40552
   The transport uses the maximum-split count recurrences in mask_rows.
   Four-slot audit: https://github.com/the-omega-institute/trureturing/issues/40561 -/

import D5.S3.Combinatorics.MeshPattern.MeshD004
import Mathlib.Logic.Equiv.Basic

namespace D5.Combinatorics.MeshPattern.MeshD006D016D020

open MeshD004

/-- Sum a score over positions with the unselected lists before and after the position. -/
private def atPositions (f : List Nat → Nat → List Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f [] x xs + atPositions (fun p y s => f (x :: p) y s) xs

/-- Sum a score over pairs of strictly increasing positions, retaining all three gaps. -/
private def atPairs (f : List Nat → Nat → List Nat → Nat → List Nat → Nat) (word : List Nat) :
    Nat :=
  atPositions (fun p x tail => atPositions (fun m y s => f p x m y s) tail) word

private def clear (mask col x y : Nat) (word : List Nat) : Bool :=
  word.all fun z => !mask.testBit (3 * col + (if decide (x < z) then 1 else 0) + (if decide (y < z) then 1 else 0))

private def pairScore (increasing : Bool) (mask : Nat)
    (pre : List Nat) (x : Nat) (mid : List Nat) (y : Nat) (post : List Nat) : Nat :=
  if (if increasing then decide (x < y) else decide (y < x)) &&
      clear mask 0 x y pre && clear mask 1 x y mid && clear mask 2 x y post
  then 1 else 0

/-- Literal mesh occurrence count with the position coordinate first. -/
def occ (increasing : Bool) (mask : Nat) (word : List Nat) : Nat :=
  atPairs (pairScore increasing mask) word

private theorem atPositions_append (f : List Nat → Nat → List Nat → Nat)
    (left right : List Nat) :
    atPositions f (left ++ right) =
      atPositions (fun p x s => f p x (s ++ right)) left +
      atPositions (fun p x s => f (left ++ p) x s) right := by
  induction left generalizing f with
  | nil => simp [atPositions]
  | cons x xs ih =>
    simp only [List.cons_append, atPositions]
    rw [ih]
    exact (Nat.add_assoc ..).symm

private theorem atPositions_add (f g : List Nat → Nat → List Nat → Nat) (word : List Nat) :
    atPositions (fun p x s => f p x s + g p x s) word = atPositions f word + atPositions g word := by
  induction word generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [atPositions]
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_left_comm]

private theorem atPositions_eq (word : List Nat) (f g : List Nat → Nat → List Nat → Nat)
    (h : ∀ p x s, word = p ++ x :: s → f p x s = g p x s) :
    atPositions f word = atPositions g word := by
  induction word generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [atPositions]
    rw [h [] x xs rfl]
    congr 1
    apply ih
    intro p y s hs
    exact h (x :: p) y s (congrArg (x :: ·) hs)

private theorem atPositions_zero (word : List Nat) : atPositions (fun _ _ _ => 0) word = 0 := by
  induction word with
  | nil => rfl
  | cons x xs ih => simp [atPositions, ih]

private theorem atPairs_eq (word : List Nat)
    (f g : List Nat → Nat → List Nat → Nat → List Nat → Nat)
    (h : ∀ p x m y s, word = p ++ x :: (m ++ y :: s) → f p x m y s = g p x m y s) :
    atPairs f word = atPairs g word := by
  apply atPositions_eq
  intro p x tail hp
  apply atPositions_eq
  intro m y s hm
  exact h p x m y s (hp.trans (by rw [hm]))

/-- Partition the index pairs at a specified position into the five possible placements. -/
private theorem atPairs_split (f : List Nat → Nat → List Nat → Nat → List Nat → Nat)
    (left : List Nat) (root : Nat) (right : List Nat) :
    atPairs f (left ++ root :: right) =
      atPairs (fun p x m y s => f p x m y (s ++ root :: right)) left +
      atPairs (fun p x m y s => f (left ++ root :: p) x m y s) right +
      atPositions (fun p x s => f p x s root right) left +
      atPositions (fun p y s => f left root p y s) right +
      atPositions (fun p x s => atPositions (fun q y t => f p x (s ++ root :: q) y t) right) left := by
  unfold atPairs
  rw [atPositions_append]
  simp only [atPositions] at ⊢
  have h := atPositions_eq left
    (fun p x s => atPositions (fun m y t => f p x m y t) (s ++ root :: right))
    (fun p x s => atPositions (fun m y t => f p x m y (t ++ root :: right)) s +
      (f p x s root right +
        atPositions (fun q y t => f p x (s ++ root :: q) y t) right))
    (fun p x s _ => by simp only [atPositions_append, atPositions, List.append_nil])
  rw [h]
  simp only [atPositions_add, List.append_nil]
  ac_rfl

private theorem clear_append (mask c x y : Nat) (left right : List Nat) :
    clear mask c x y (left ++ right) = (clear mask c x y left && clear mask c x y right) :=
  List.all_append

private theorem clear_fixed (mask c x y : Nat) (word : List Nat) (lo hi : Bool)
    (hl : ∀ z ∈ word, decide (x < z) = lo) (hh : ∀ z ∈ word, decide (y < z) = hi) :
    clear mask c x y word =
      (!mask.testBit (3 * c + (if lo then 1 else 0) + (if hi then 1 else 0)) || word.isEmpty) := by
  unfold clear
  calc
    _ = word.all (fun _ => !mask.testBit (3 * c + (if lo then 1 else 0) +
          (if hi then 1 else 0))) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      apply forall_congr'
      intro z
      apply forall_congr'
      intro hz
      rw [hl z hz, hh z hz]
    _ = _ := by cases word <;> cases mask.testBit _ <;> simp

private theorem clear_local (mask c x root : Nat) (word : List Nat)
    (h : ∀ z ∈ word, z < root) :
    clear mask c x root word =
      word.all (fun z => if x < z then !mask.testBit (3 * c + 1) else !mask.testBit (3 * c)) := by
  unfold clear
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  have hr : ¬ root < z := by have := h z hz; omega
  by_cases hx : x < z <;> simp [hx, hr]

private theorem clear_comm (mask c x y : Nat) (word : List Nat) :
    clear mask c x y word = clear mask c y x word := by
  unfold clear
  apply List.all_congr rfl
  intro z
  congr 2
  omega

private inductive Pattern
  | a30 | d174 | a261 | d46 | a95 | d254

private def Pattern.increasing : Pattern → Bool
  | .a30 | .a261 | .a95 => true
  | .d174 | .d46 | .d254 => false

private def Pattern.mask : Pattern → Nat
  | .a30 => 30
  | .d174 => 174
  | .a261 => 261
  | .d46 => 46
  | .a95 => 95
  | .d254 => 254

private def Pattern.leftOK : Pattern → List Nat → Bool
  | .a261, _ => false
  | .a95, right | .d254, right => right.isEmpty
  | _, _ => true

private def Pattern.leftRoot : Pattern → List Nat → Nat → List Nat → List Nat → Nat
  | .a30, p, x, s, _ => if clearBelow x p && s.isEmpty then 1 else 0
  | .a261, p, x, _, _ => if clearBefore x p then 1 else 0
  | .a95, p, _, s, right => if right.isEmpty && (p.isEmpty && s.isEmpty) then 1 else 0
  | _, _, _, _, _ => 0

private def Pattern.rightRoot : Pattern → List Nat → List Nat → Nat → List Nat → Nat
  | .d174, left, p, y, s => if left.isEmpty && clearBefore y p && clearBelow y s then 1 else 0
  | .d46, left, p, y, _ => if left.isEmpty && clearBefore y p then 1 else 0
  | .d254, left, p, _, s => if left.isEmpty && p.isEmpty && s.isEmpty then 1 else 0
  | _, _, _, _, _ => 0

private theorem left_pair (k : Pattern) (p m s right : List Nat) (x y root : Nat)
    (hx : x < root) (hy : y < root) (hrx : ∀ z ∈ right, z < x) (hry : ∀ z ∈ right, z < y) :
    pairScore k.increasing k.mask p x m y (s ++ root :: right) =
      if k.leftOK right then pairScore k.increasing k.mask p x m y s else 0 := by
  have hr := clear_fixed k.mask 2 x y right false false
    (fun z hz => by have := hrx z hz; simp; omega)
    (fun z hz => by have := hry z hz; simp; omega)
  simp only [pairScore, clear_append]
  have hc : clear k.mask 2 x y (root :: right) = (!k.mask.testBit 8 && clear k.mask 2 x y right) := by
    simp [clear, hx, hy]
  rw [hc, hr]
  cases k <;> cases hr' : right.isEmpty <;>
    simp +decide [Pattern.leftOK, Pattern.mask, hr', Bool.and_assoc]

private theorem right_pair (k : Pattern) (left p m s : List Nat) (root x y : Nat)
    (hx : x < root) (hy : y < root) :
    pairScore k.increasing k.mask (left ++ root :: p) x m y s = 0 := by
  have h : clear k.mask 0 x y (root :: p) = false := by
    cases k <;> simp +decide [clear, Pattern.mask, hx, hy]
  simp [pairScore, clear_append, h]

private theorem across_pair (k : Pattern) (p s q t : List Nat) (x root y : Nat)
    (hx : x < root) (hy : y < root) (hyx : y < x) :
    pairScore k.increasing k.mask p x (s ++ root :: q) y t = 0 := by
  have h : ¬ x < y := by omega
  cases k <;> simp +decide [pairScore, Pattern.mask, clear, hx, hy, h]


private theorem prefix_lt_iff_le (p : List Nat) (x : Nat) (hne : x ∉ p) :
    (∀ z ∈ p, x < z) ↔ ∀ z ∈ p, x ≤ z := by
  constructor
  · intro h z hz
    exact Nat.le_of_lt (h z hz)
  · intro h z hz
    have hne' : x ≠ z := by rintro rfl; exact hne hz
    exact Nat.lt_of_le_of_ne (h z hz) hne'

private theorem before_root (k : Pattern) (p s right : List Nat) (x root : Nat)
    (hx : x < root) (hp : ∀ z ∈ p, z < root) (hs : ∀ z ∈ s, z < root)
    (hr : ∀ z ∈ right, z < x) (hne : x ∉ p) :
    pairScore k.increasing k.mask p x s root right = k.leftRoot p x s right := by
  have hr' := clear_fixed k.mask 2 x root right false false
    (fun z hz => by have := hr z hz; simp; omega)
    (fun z hz => by have := hr z hz; simp; omega)
  have hnx : ¬ root < x := by omega
  simp only [pairScore, clear_local _ _ _ _ _ hp, clear_local _ _ _ _ _ hs, hr', hx, hnx,
    decide_true, decide_false]
  cases k <;> simp +decide [Pattern.mask, Pattern.leftRoot,
    clearBefore, clearBelow, Nat.not_lt, Bool.and_assoc, apply_ite,
    prefix_lt_iff_le p x hne, List.eq_nil_iff_forall_not_mem]
  case a95 => simp [and_assoc, and_comm]

private theorem after_root (k : Pattern) (left p s : List Nat) (root y : Nat)
    (hy : y < root) (hp : ∀ z ∈ p, z < root) (hs : ∀ z ∈ s, z < root)
    (hly : ∀ z ∈ left, y < z) (hl : ∀ z ∈ left, z < root) (hne : y ∉ p) :
    pairScore k.increasing k.mask left root p y s = k.rightRoot left p y s := by
  have hl' := clear_fixed k.mask 0 root y left false true
    (fun z hz => by have := hl z hz; simp; omega)
    (fun z hz => by simp [hly z hz])
  have hny : ¬ root < y := by omega
  simp only [pairScore, hl', clear_comm k.mask 1 root y, clear_comm k.mask 2 root y,
    clear_local _ _ _ _ _ hp, clear_local _ _ _ _ _ hs, hy, hny, decide_true, decide_false]
  cases k <;> simp +decide [Pattern.mask, Pattern.rightRoot,
    clearBefore, clearBelow, Nat.not_lt, Bool.and_assoc, apply_ite,
    prefix_lt_iff_le p y hne, List.eq_nil_iff_forall_not_mem]
private theorem prefix_not_mem {p s : List Nat} {x : Nat} (h : (p ++ x :: s).Nodup) : x ∉ p := by
  intro hx
  exact (List.nodup_append.mp h).2.2 x hx x (by simp) rfl

/-- The five placements give the six mask recurrences on any ranked maximum split. -/
private theorem occ_split (k : Pattern) (left right : List Nat) (root : Nat)
    (hl : ∀ x ∈ left, x < root) (hr : ∀ y ∈ right, y < root)
    (habove : Above left right) (hln : left.Nodup) (hrn : right.Nodup) :
    occ k.increasing k.mask (left ++ root :: right) =
      (if k.leftOK right then occ k.increasing k.mask left else 0) +
      atPositions (fun p x s => k.leftRoot p x s right) left +
      atPositions (fun p y s => k.rightRoot left p y s) right := by
  unfold occ
  rw [atPairs_split]
  have hleft : atPairs (fun p x m y s => pairScore k.increasing k.mask p x m y
        (s ++ root :: right)) left =
      atPairs (fun p x m y s =>
        if k.leftOK right then pairScore k.increasing k.mask p x m y s else 0) left := by
    apply atPairs_eq
    intro p x m y s he
    have hx : x ∈ left := by simp [he]
    have hy : y ∈ left := by simp [he]
    exact left_pair k p m s right x y root (hl x hx) (hl y hy) (habove x hx) (habove y hy)
  have hright : atPairs (fun p x m y s => pairScore k.increasing k.mask
        (left ++ root :: p) x m y s) right = atPairs (fun _ _ _ _ _ => 0) right := by
    apply atPairs_eq
    intro p x m y s he
    exact right_pair k left p m s root x y (hr x (by simp [he])) (hr y (by simp [he]))
  have hbefore : atPositions (fun p x s => pairScore k.increasing k.mask p x s root right) left =
      atPositions (fun p x s => k.leftRoot p x s right) left := by
    apply atPositions_eq
    intro p x s he
    have hx : x ∈ left := by simp [he]
    exact before_root k p s right x root (hl x hx)
      (fun z hz => hl z (by simp [he, hz])) (fun z hz => hl z (by simp [he, hz]))
      (habove x hx) (prefix_not_mem (he ▸ hln))
  have hafter : atPositions (fun p y s => pairScore k.increasing k.mask left root p y s) right =
      atPositions (fun p y s => k.rightRoot left p y s) right := by
    apply atPositions_eq
    intro p y s he
    have hy : y ∈ right := by simp [he]
    exact after_root k left p s root y (hr y hy)
      (fun z hz => hr z (by simp [he, hz])) (fun z hz => hr z (by simp [he, hz]))
      (fun z hz => habove z hz y hy) hl (prefix_not_mem (he ▸ hrn))
  have hacross : atPositions (fun p x s =>
        atPositions (fun q y t => pairScore k.increasing k.mask p x (s ++ root :: q) y t) right)
        left = atPositions (fun _ _ _ => 0) left := by
    apply atPositions_eq
    intro p x s he
    rw [← atPositions_zero right]
    apply atPositions_eq
    intro q y t hf
    have hx : x ∈ left := by simp [he]
    have hy : y ∈ right := by simp [hf]
    exact across_pair k p s q t x root y (hl x hx) (hr y hy) (habove x hx y hy)
  rw [hleft, hright, hbefore, hafter, hacross]
  by_cases h : k.leftOK right <;> simp [h, atPairs, atPositions_zero]

private theorem encode_length (t : Tree) (offset : Nat) : (encode t offset).length = size t := by
  induction t generalizing offset with
  | empty => rfl
  | node l r ihl ihr => simp [encode, size, ihl, ihr]; omega

private theorem atPositions_guard (b : Bool) (f : List Nat → Nat → List Nat → Nat)
    (word : List Nat) :
    atPositions (fun p x s => if b then f p x s else 0) word =
      if b then atPositions f word else 0 := by
  cases b <;> simp [atPositions_zero]

private theorem atPositions_single (word : List Nat) :
    atPositions (fun p _ s => if p.isEmpty && s.isEmpty then 1 else 0) word =
      if word.length = 1 then 1 else 0 := by
  cases word with
  | nil => rfl
  | cons x xs =>
    simp only [atPositions, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      atPositions_zero, Nat.add_zero, List.length_cons]
    cases xs <;> simp

private theorem atPositions_rows (row : List Nat → Nat → List Nat → Nat)
    (pre word : List Nat) :
    atPositions (fun p x s => row (pre.reverse ++ p |>.reverse) x s) word =
      rows row pre word := by
  induction word generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [atPositions, rows, List.reverse_append, List.reverse_reverse,
      List.reverse_nil, List.nil_append, List.reverse_cons]
    have h := ih (x :: pre)
    simp only [List.reverse_append, List.reverse_reverse] at h
    rw [← h]
    apply congrArg (row pre x xs + ·)
    apply atPositions_eq
    intro p y s _
    simp [List.append_assoc]

private def endsMax : Tree → Nat
  | .empty => 0
  | .node _ r => emptyWeight r

private theorem max_ending (t : Tree) (offset : Nat) :
    atPositions (fun p x s => if clearBelow x p && s.isEmpty then 1 else 0)
      (encode t offset) = endsMax t := by
  cases t with
  | empty => rfl
  | node l r =>
    obtain ⟨hl, hr, _⟩ := encode_split_bounds l r offset
    let left := encode l (offset + size r)
    let right := encode r offset
    let root := offset + size (.node l r)
    change atPositions _ (left ++ root :: right) = emptyWeight r
    rw [atPositions_append]
    have hleft : atPositions
        (fun p x s => if clearBelow x p && (s ++ root :: right).isEmpty then 1 else 0) left = 0 := by
      refine (atPositions_eq left _ (fun _ _ _ => 0) ?_).trans (atPositions_zero left)
      intro p x s _
      cases s <;> simp
    have hright : atPositions
        (fun p x s => if clearBelow x (left ++ root :: p) && s.isEmpty then 1 else 0) right = 0 := by
      refine (atPositions_eq right _ (fun _ _ _ => 0) ?_).trans (atPositions_zero right)
      intro p x s he
      have hx : ¬root ≤ x := Nat.not_le.mpr (hr x (show x ∈ right from by rw [he]; simp))
      simp [clearBelow, List.all_append, hx]
    have hroot : clearBelow root left = true :=
      List.all_eq_true.mpr (fun x hx => decide_eq_true (Nat.le_of_lt (hl x hx)))
    simp only [hleft, atPositions, List.append_nil, hroot, Bool.true_and, hright,
      Nat.zero_add, Nat.add_zero]
    dsimp [right]
    rw [encode_ne_empty]
    cases r <;> rfl

private def minima : Tree → Nat
  | .empty => 0
  | .node l r => minima l + minima r + emptyWeight l

private theorem minima_word (t : Tree) (offset : Nat) :
    atPositions (fun p x _ => if clearBefore x p then 1 else 0) (encode t offset) = minima t := by
  induction t generalizing offset with
  | empty => rfl
  | node l r ihl ihr =>
    obtain ⟨hl, hr, habove⟩ := encode_split_bounds l r offset
    let left := encode l (offset + size r)
    let right := encode r offset
    let root := offset + size (.node l r)
    change atPositions _ (left ++ root :: right) = minima l + minima r + emptyWeight l
    rw [atPositions_append, atPositions]
    have hright : atPositions (fun p x _ => if clearBefore x (left ++ root :: p) then 1 else 0)
        right = minima r := by
      rw [← ihr offset]
      apply atPositions_eq
      intro p x s he
      have hx : x ∈ right := by simp [he]
      have hlx : clearBefore x left = true :=
        List.all_eq_true.mpr (fun z hz => decide_eq_true (Nat.le_of_lt (habove z hz x hx)))
      have hxr : x ≤ root := Nat.le_of_lt (hr x hx)
      simp [clearBefore, List.all_append, show left.all (fun y => x ≤ y) = true from hlx, hxr]
    have hroot : clearBefore root left = left.isEmpty := by
      unfold clearBefore
      rw [Bool.eq_iff_iff, List.all_eq_true, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
      exact ⟨fun h x hx => Nat.not_le.mpr (hl x hx) (of_decide_eq_true (h x hx)),
        fun h x hx => False.elim (h x hx)⟩
    have he : (if left.isEmpty then 1 else 0) = emptyWeight l := by
      dsimp [left]
      rw [encode_ne_empty]
      cases l <;> rfl
    simp only [List.append_nil, hright, hroot, he]
    rw [ihl]
    ac_rfl

private def singleton (t : Tree) : Nat := if size t = 1 then 1 else 0

private theorem mask_rows (t : Tree) (offset : Nat) :
    (occ true 30 (encode t offset), occ false 174 (encode t offset),
      occ true 261 (encode t offset), occ false 46 (encode t offset),
      occ true 95 (encode t offset), occ false 254 (encode t offset)) =
      match t with
      | .empty => (0, 0, 0, 0, 0, 0)
      | .node l r =>
        let left := encode l (offset + size r)
        (occ true 30 left + endsMax l,
          occ false 174 left + emptyWeight l * parseS r,
          minima l,
          occ false 46 left + emptyWeight l * minima r,
          emptyWeight r * (occ true 95 left + singleton l),
          emptyWeight r * occ false 254 left + emptyWeight l * singleton r) := by
  cases t with
  | empty => rfl
  | node l r =>
    obtain ⟨hl, hr, habove⟩ := encode_split_bounds l r offset
    let left := encode l (offset + size r)
    let right := encode r offset
    let root := offset + size (.node l r)
    have h (k : Pattern) := occ_split k left right root hl hr habove
      (encode_nodup l _) (encode_nodup r _)
    have hempty (t : Tree) (o v : Nat) :
        (if (encode t o).isEmpty then v else 0) = emptyWeight t * v := by
      rw [encode_ne_empty]
      cases t <;> simp [emptyWeight]
    have hs : atPositions (fun p x s => if clearBefore x p && clearBelow x s then 1 else 0)
        right = parseS r := by
      have hrows := atPositions_rows rowS [] right
      simpa [rowS, clearBefore, List.all_reverse, ← encode_s r offset, separators, right] using hrows
    have h30 := h .a30
    have h174 := h .d174
    have h261 := h .a261
    have h46 := h .d46
    have h95 := h .a95
    have h254 := h .d254
    simp only [Pattern.increasing, Pattern.mask, Pattern.leftOK, Pattern.leftRoot,
      Pattern.rightRoot, Bool.false_eq_true, ↓reduceIte, atPositions_zero,
      Nat.add_zero, Nat.zero_add] at h30 h174 h261 h46 h95 h254
    rw [max_ending] at h30
    rw [minima_word] at h261
    have hm := minima_word r offset
    simp only [Bool.and_assoc, Bool.and_eq_true, ite_and, atPositions_guard] at h174 h46 h254
    simp only [Bool.and_eq_true, ite_and] at hs
    rw [hs] at h174
    rw [show right = encode r offset from rfl, hm] at h46
    have hjl := atPositions_single left
    have hjr := atPositions_single right
    simp only [Bool.and_eq_true, ite_and] at hjl hjr
    rw [hjr] at h254
    simp only [Bool.and_eq_true, ite_and, atPositions_guard, hjl] at h95
    simp only [left, right, encode_length, hempty] at h174 h46 h95 h254
    simp only [encode]
    change (_, _, _, _, _, _) = _
    rw [h30, h174, h261, h46, h95, h254]
    cases r <;> simp [encode_ne_empty, emptyWeight, singleton] <;> rfl

private theorem count30 (l r : Tree) (o : Nat) :
    occ true 30 (encode (.node l r) o) = occ true 30 (encode l (o + size r)) + endsMax l :=
  congrArg Prod.fst (mask_rows (.node l r) o)

private theorem count174 (l r : Tree) (o : Nat) :
    occ false 174 (encode (.node l r) o) =
      occ false 174 (encode l (o + size r)) + emptyWeight l * parseS r :=
  congrArg (fun x => x.2.1) (mask_rows (.node l r) o)

private theorem count261 (l r : Tree) (o : Nat) :
    occ true 261 (encode (.node l r) o) = minima l :=
  congrArg (fun x => x.2.2.1) (mask_rows (.node l r) o)

private theorem count46 (l r : Tree) (o : Nat) :
    occ false 46 (encode (.node l r) o) =
      occ false 46 (encode l (o + size r)) + emptyWeight l * minima r :=
  congrArg (fun x => x.2.2.2.1) (mask_rows (.node l r) o)

private theorem count95 (l r : Tree) (o : Nat) :
    occ true 95 (encode (.node l r) o) =
      emptyWeight r * (occ true 95 (encode l (o + size r)) + singleton l) :=
  congrArg (fun x => x.2.2.2.2.1) (mask_rows (.node l r) o)

private theorem count254 (l r : Tree) (o : Nat) :
    occ false 254 (encode (.node l r) o) =
      emptyWeight r * occ false 254 (encode l (o + size r)) + emptyWeight l * singleton r :=
  congrArg (fun x => x.2.2.2.2.2) (mask_rows (.node l r) o)

/-- Attach a subtree as the right child of a new node at the end of a left spine. -/
private def insert (s : Tree) : Tree → Tree
  | .empty => .node .empty s
  | .node l r => .node (insert s l) r

/-- Remove the end of a nonempty left spine, giving its right child and the remainder. -/
private def cut : Tree → Tree → Tree × Tree
  | .empty, r => (r, .empty)
  | .node l r, u =>
    let (s, rest) := cut l r
    (s, .node rest u)

private theorem cut_insert (s u : Tree) :
    (match insert s u with
    | .empty => (Tree.empty, Tree.empty)
    | .node l r => cut l r) = (s, u) := by
  induction u with
  | empty => rfl
  | node l r ih =>
    cases l <;> simp_all [insert, cut]

private theorem insert_cut (l r : Tree) : insert (cut l r).1 (cut l r).2 = .node l r := by
  induction l generalizing r with
  | empty => rfl
  | node a b ih =>
    have h := ih b
    cases hc : cut a b with
    | mk s u => simp [hc, cut, insert] at h ⊢; exact h

private theorem size_insert (s u : Tree) : size (insert s u) = size s + size u + 1 := by
  induction u with
  | empty => simp [insert, size]
  | node l r ih _ => simp [insert, size, ih]; omega

private def pushRoot (reflect : Tree → Tree) : Tree → Tree
  | .empty => .empty
  | .node l r => insert (reflect l) r

private def pullRoot (reflect : Tree → Tree) : Tree → Tree
  | .empty => .empty
  | .node l r =>
    let (s, u) := cut l r
    .node (reflect s) u

private def spineEquiv (reflect : Tree → Tree) (hr : Function.Involutive reflect) : Tree ≃ Tree where
  toFun := pushRoot reflect
  invFun := pullRoot reflect
  left_inv := by
    intro t
    cases t with
    | empty => rfl
    | node l r =>
      change pullRoot reflect (insert (reflect l) r) = _
      have h := cut_insert (reflect l) r
      cases r <;> simp_all [insert, pullRoot, hr l]
  right_inv := by
    intro t
    cases t with
    | empty => rfl
    | node l r =>
      have h := insert_cut l r
      cases hc : cut l r with
      | mk s u => simpa [pullRoot, pushRoot, hc, hr s] using h

private theorem size_pushRoot (reflect : Tree → Tree) (hr : ∀ t, size (reflect t) = size t)
    (t : Tree) : size (pushRoot reflect t) = size t := by
  cases t with
  | empty => rfl
  | node l r => simp [pushRoot, size_insert, size, hr]

private theorem descending_insert (mask : Nat) (g : Tree → Nat)
    (recurrence : ∀ l r o,
      occ false mask (encode (.node l r) o) =
        occ false mask (encode l (o + size r)) + emptyWeight l * g r)
    (s u : Tree) (offset : Nat) :
    occ false mask (encode (insert s u) offset) = g s := by
  induction u generalizing offset with
  | empty =>
    rw [insert, recurrence]
    simp [emptyWeight, show occ false mask (encode .empty (offset + size s)) = 0 from rfl]
  | node l r ih _ =>
    rw [insert, recurrence, ih]
    cases l <;> simp [insert, emptyWeight]

private theorem mirror_records (t : Tree) (offset : Nat) :
    parseS (mirror t) = occ true 30 (encode t offset) + endsMax t := by
  induction t generalizing offset with
  | empty => rfl
  | node l r ih _ =>
    rw [count30, mirror, parseS, ih]
    have h : emptyWeight (mirror r) = emptyWeight r := by cases r <;> rfl
    rw [h, endsMax]

private theorem d006_tree (t : Tree) :
    occ false 174 (encode (pushRoot mirror t) 0) = occ true 30 (encode t 0) := by
  cases t with
  | empty => rfl
  | node l r =>
    rw [pushRoot, descending_insert 174 parseS count174, count30, mirror_records l (0 + size r)]

private theorem d016_tree (t : Tree) :
    occ false 46 (encode (pushRoot id t) 0) = occ true 261 (encode t 0) := by
  cases t with
  | empty => rfl
  | node l r => rw [pushRoot, descending_insert 46 minima count46, count261]; rfl

private def leaf : Tree := .node .empty .empty

private theorem size_one {t : Tree} (h : size t = 1) : t = leaf := by
  cases t with
  | empty => simp [size] at h
  | node l r => cases l <;> cases r <;> simp [leaf, size] at h ⊢

/-- Follow terminal maxima, exchanging the two trees of size two at the base. -/
private def exchange : Tree → Tree
  | .empty => .empty
  | .node l .empty =>
    if size l = 1 then .node .empty leaf else .node (exchange l) .empty
  | .node .empty (.node a b) =>
    if size (.node a b) = 1 then .node leaf .empty else .node .empty (.node a b)
  | .node (.node a b) (.node c d) => .node (.node a b) (.node c d)

private theorem exchange_laws (t : Tree) :
    size (exchange t) = size t ∧ exchange (exchange t) = t := by
  induction t with
  | empty => exact ⟨rfl, rfl⟩
  | node l r ih _ =>
    cases r with
    | empty =>
      by_cases h : size l = 1
      · rw [size_one h]
        decide
      · rw [exchange, ite_eq_right h]
        simp [exchange, h, size, ih.1, ih.2]
    | node a b =>
      cases l with
      | empty =>
        by_cases h : size (.node a b) = 1
        · have he : Tree.node a b = leaf := size_one h
          rw [he]
          decide
        · simp [exchange, h]
      | node c d => exact ⟨rfl, rfl⟩

private theorem d020_tree (t : Tree) (o : Nat) :
    occ false 254 (encode (exchange t) o) = occ true 95 (encode t o) := by
  induction t generalizing o with
  | empty => rfl
  | node l r ih _ =>
    cases r with
    | empty =>
      by_cases h : size l = 1
      · rw [size_one h]; rfl
      · rw [exchange, ite_eq_right h, count254, count95]
        simpa [emptyWeight, singleton, size, h] using ih o
    | node a b =>
      cases l with
      | empty =>
        by_cases h : size (.node a b) = 1
        · have he : Tree.node a b = leaf := size_one h
          rw [he]; rfl
        · simp [exchange, h, count254, count95, singleton, emptyWeight]
      | node c d => simp [exchange, count254, count95, emptyWeight]

private def treeEquiv (n : Nat) : Av132 n ≃ {t : Tree // size t = n} where
  toFun := fun p => ⟨parse n p.val, (parse_av n p).1⟩
  invFun := fun t => toAv t.val n t.property
  left_inv := fun p => Subtype.ext (parse_av n p).2
  right_inv := fun t => Subtype.ext (parse_encode t.val 0 n (Nat.le_of_eq t.property))

private def lift (n : Nat) (f : Tree ≃ Tree) (hf : ∀ t, size (f t) = size t) :
    Av132 n ≃ Av132 n :=
  (treeEquiv n).trans ((f.subtypeEquiv fun t => by rw [hf t]).trans (treeEquiv n).symm)

/-- D006 inserts the reflected left subtree as the new leftmost node's right child. -/
def d006 (n : Nat) : Av132 n ≃ Av132 n :=
  lift n (spineEquiv mirror mirror_mirror) (size_pushRoot mirror size_mirror)

/-- D016 inserts the left subtree as the new leftmost node's right child. -/
def d016 (n : Nat) : Av132 n ≃ Av132 n :=
  lift n (spineEquiv id (fun _ => rfl)) (size_pushRoot id (fun _ => rfl))

/-- D020 exchanges the increasing word and the word with its first two entries reversed. -/
def d020 (n : Nat) : Av132 n ≃ Av132 n :=
  lift n (Function.Involutive.toPerm exchange (fun t => (exchange_laws t).2))
    (fun t => (exchange_laws t).1)

/-- For each size, the three explicit equivalences carry the increasing count to the decreasing count. -/
theorem result (n : Nat) (p : Av132 n) :
    occ false 174 (d006 n p).val = occ true 30 p.val ∧
    occ false 46 (d016 n p).val = occ true 261 p.val ∧
    occ false 254 (d020 n p).val = occ true 95 p.val := by
  have hp := (parse_av n p).2
  have h6 := d006_tree (parse n p.val)
  have h16 := d016_tree (parse n p.val)
  have h20 := d020_tree (parse n p.val) 0
  rw [hp] at h6 h16 h20
  exact ⟨h6, h16, h20⟩

end D5.Combinatorics.MeshPattern.MeshD006D016D020
