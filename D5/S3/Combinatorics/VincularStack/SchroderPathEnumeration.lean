/- GID: D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration
   generality: G
   mirror-B: D5/B/S3/Combinatorics/VincularStack/SchroderPathEnumeration
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DyckWord]
   utility: none
   digest: A generating tree and diagonal insertion enumerate Schroeder paths. -/

import Mathlib.Data.Bool.Count
import Mathlib.Data.List.TakeWhile
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Enumerative.DyckWord
import D5.S3.Combinatorics.VincularStack.VincularStackSort

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration



open DyckStep

/-- `none` is a diagonal step. The other steps are those of a Dyck word. -/
abbrev PathStep := Option DyckStep

def nondown : PathStep → Bool
  | some D => false
  | _ => true

def eraseDiagonal (w : List PathStep) : List DyckStep := w.filterMap id

def pathSize (w : List PathStep) : ℕ := w.count (some U) + w.count none

def Valid (w : List PathStep) : Prop :=
  w.count (some U) = w.count (some D) ∧
    ∀ i, (w.take i).count (some D) ≤ (w.take i).count (some U)

def Paths (n : ℕ) := {w : List PathStep // Valid w ∧ pathSize w = n}

private theorem count_eraseDiagonal (w : List PathStep) (d : DyckStep) :
    (eraseDiagonal w).count d = w.count (some d) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [eraseDiagonal, List.count_cons, ← ih]

private theorem eraseDiagonal_take (w : List PathStep) (i : ℕ) :
    eraseDiagonal (w.take i) = (eraseDiagonal w).take (eraseDiagonal (w.take i)).length := by
  induction w generalizing i with
  | nil => simp [eraseDiagonal]
  | cons x w ih =>
    cases i with
    | zero => simp [eraseDiagonal]
    | succ i =>
      have h := ih i
      cases x <;> simpa [eraseDiagonal, List.take_succ_cons] using h

private theorem take_eraseDiagonal (w : List PathStep) (i : ℕ) :
    ∃ j, (eraseDiagonal w).take i = eraseDiagonal (w.take j) := by
  induction w generalizing i with
  | nil => exact ⟨0, by simp [eraseDiagonal]⟩
  | cons x w ih =>
    cases i with
    | zero => exact ⟨0, rfl⟩
    | succ i =>
      cases x with
      | none =>
        obtain ⟨j, hj⟩ := ih (i + 1)
        exact ⟨j + 1, by simpa [eraseDiagonal] using hj⟩
      | some x =>
        obtain ⟨j, hj⟩ := ih i
        exact ⟨j + 1, by simpa [eraseDiagonal] using congrArg (x :: ·) hj⟩

private theorem valid_iff_dyck (w : List PathStep) :
    Valid w ↔ ∃ p : DyckWord, p.toList = eraseDiagonal w := by
  constructor
  · intro h
    refine ⟨⟨eraseDiagonal w, by simpa only [count_eraseDiagonal] using h.1, ?_⟩, rfl⟩
    intro i
    obtain ⟨j, hj⟩ := take_eraseDiagonal w i
    rw [hj, count_eraseDiagonal, count_eraseDiagonal]
    exact h.2 j
  · rintro ⟨p, hp⟩
    exact ⟨by simpa only [hp, count_eraseDiagonal] using p.count_U_eq_count_D, fun i => by
      have he := p.count_D_le_count_U (eraseDiagonal (w.take i)).length
      rwa [hp, ← eraseDiagonal_take, count_eraseDiagonal, count_eraseDiagonal] at he⟩

private theorem prepend_diagonal_valid (w : List PathStep) :
    Valid (none :: w) ↔ Valid w := by
  rw [valid_iff_dyck, valid_iff_dyck]
  rfl

private theorem countD_zero_of_nondown (w : List PathStep) (h : ∀ s ∈ w, nondown s) :
    w.count (some D) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  exact Bool.false_ne_true (h _ hm)

private theorem prefix_nondown {w : List PathStep} {i : ℕ}
    (hi : i ≤ (w.takeWhile nondown).length) : ∀ x ∈ w.take i, nondown x := by
  intro x hx
  have eq : (w.takeWhile nondown).take i = w.take i := by
    obtain ⟨tail, he⟩ := List.takeWhile_prefix (p := nondown) (l := w)
    conv_rhs => rw [← he, List.take_append_of_le_length hi]
  rw [← eq] at hx
  exact List.mem_takeWhile_imp ((List.take_sublist i _).mem hx)

private theorem valid_wrap_prefix (u v : List PathStep) (no_down : ∀ x ∈ u, nondown x) :
    Valid (some U :: (u ++ some D :: v)) ↔ Valid (u ++ v) := by
  have hprefix (i : ℕ) : (u.take i).count (some D) = 0 :=
    countD_zero_of_nondown _ (fun x hx => no_down x ((List.take_sublist i _).mem hx))
  have hbalance :
      (some U :: (u ++ some D :: v)).count (some U) =
        (some U :: (u ++ some D :: v)).count (some D) ↔
      (u ++ v).count (some U) = (u ++ v).count (some D) := by
    simp [List.count_append]
    omega
  rw [Valid, Valid, hbalance]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    by_cases hi : i ≤ u.length
    · rw [List.take_append_of_le_length hi, hprefix]
      omega
    · have he : (some U :: (u ++ some D :: v)).take (i + 2) =
          some U :: (u ++ some D :: v.take (i - u.length)) := by
        rw [List.take_succ_cons, List.take_append, List.take_of_length_le (by omega)]
        rw [show i + 1 - u.length = i - u.length + 1 by omega, List.take_succ_cons]
      have hn := h (i + 2)
      rw [he] at hn
      rw [List.take_append, List.take_of_length_le (by omega)]
      simp [List.count_append] at hn ⊢
      omega
  · intro h i
    cases i with
    | zero => simp
    | succ i =>
      by_cases hi : i ≤ u.length
      · rw [List.take_succ_cons, List.take_append_of_le_length hi, List.count_cons, hprefix]
        simp
      · rw [List.take_succ_cons, List.take_append, List.take_of_length_le (by omega)]
        have hn := h (i - 1)
        rw [List.take_append, List.take_of_length_le (by omega)] at hn
        rw [show i - u.length = (i - 1 - u.length) + 1 by omega, List.take_succ_cons]
        simp [List.count_append] at hn ⊢
        omega

/-- The label counts the diagonal child and every place for the first down step. -/
def pathLabel (w : List PathStep) : ℕ := (w.takeWhile nondown).length + 2

private theorem takeWhile_before_down {u : List PathStep} (v : List PathStep)
    (h : ∀ x ∈ u, nondown x) : (u ++ some D :: v).takeWhile nondown = u := by
  induction u with
  | nil => simp [nondown]
  | cons a u ih =>
    have ha := h a List.mem_cons_self
    have hu : ∀ x ∈ u, nondown x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [ha, ih hu]

private theorem starts_of_path {w : List PathStep} (h : Valid w) :
    w = [] ∨ (∃ v, w = none :: v) ∨ ∃ v, w = some U :: v := by
  cases w with
  | nil => simp
  | cons a w =>
    cases a with
    | none => exact Or.inr (Or.inl ⟨_, rfl⟩)
    | some a =>
      cases a with
      | U => exact Or.inr (Or.inr ⟨_, rfl⟩)
      | D =>
        have bad := h.2 1
        simp at bad

def childWord (w : List PathStep) (k : ℕ) : List PathStep :=
  if k = 0 then none :: w else some U :: (w.take (k - 1) ++ some D :: w.drop (k - 1))

private theorem child_valid {w : List PathStep} (h : Valid w) {k : ℕ} (hk : k < pathLabel w) :
    Valid (childWord w k) := by
  by_cases hz : k = 0
  · simpa [childWord, hz, prepend_diagonal_valid] using h
  · have hi : k - 1 ≤ (w.takeWhile nondown).length := by unfold pathLabel at hk; omega
    rw [childWord, ite_eq_right hz, valid_wrap_prefix _ _ (prefix_nondown hi), List.take_append_drop]
    exact h

private theorem child_size (w : List PathStep) (k : ℕ) : pathSize (childWord w k) = pathSize w + 1 := by
  unfold childWord
  split_ifs
  · simp [pathSize, Nat.add_assoc]
  · have ha := congrArg (fun l : List PathStep => l.count (some U))
      (List.take_append_drop (k - 1) w)
    have hb := congrArg (fun l : List PathStep => l.count none)
      (List.take_append_drop (k - 1) w)
    change ((w.take (k - 1) ++ w.drop (k - 1)).count (some U)) = w.count (some U) at ha
    change ((w.take (k - 1) ++ w.drop (k - 1)).count none) = w.count none at hb
    simp only [List.count_append] at ha hb
    simp [pathSize, List.count_append]
    omega

private theorem child_label {w : List PathStep} {k : ℕ} (hk : k < pathLabel w) :
    pathLabel (childWord w k) = if k = 0 then pathLabel w + 1 else k + 2 := by
  by_cases hz : k = 0
  · simp [childWord, hz, pathLabel, List.takeWhile_cons, nondown, Nat.add_right_comm]
  · have hi : k - 1 ≤ (w.takeWhile nondown).length := by unfold pathLabel at hk; omega
    have hj : k - 1 ≤ w.length := hi.trans ((List.takeWhile_prefix nondown).length_le)
    rw [childWord, ite_eq_right hz, ite_eq_right hz, pathLabel]
    simp only [List.takeWhile_cons, nondown, ite_true,
      takeWhile_before_down _ (prefix_nondown hi), List.length_cons, List.length_take_of_le hj]
    omega

private theorem split_first_down (u v : List PathStep) (h : ∀ x ∈ u, nondown x) :
    (u ++ some D :: v).dropWhile nondown = some D :: v := by
  induction u with
  | nil => simp [nondown]
  | cons x u ih =>
    simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem child_decode (w : List PathStep) {k : ℕ} (hk : k < pathLabel w) :
    (match childWord w k with
    | [] => ([], 0)
    | none :: v => (v, 0)
    | some U :: v => ((v.takeWhile nondown) ++ (v.dropWhile nondown).tail,
        (v.takeWhile nondown).length + 1)
    | some D :: v => (v, 0)) = (w, k) := by
  by_cases hz : k = 0
  · simp [childWord, hz]
  · have hi : k - 1 ≤ (w.takeWhile nondown).length := by unfold pathLabel at hk; omega
    have hj : k - 1 ≤ w.length := hi.trans ((List.takeWhile_prefix nondown).length_le)
    have hn := prefix_nondown hi
    simp only [childWord, ite_eq_right hz, takeWhile_before_down _ hn, split_first_down _ _ hn,
      List.tail_cons, List.take_append_drop, List.length_take_of_le hj, Prod.mk.injEq, true_and]
    omega

private theorem prefix_takeWhile_append (u tail : List PathStep)
    (h : ∀ x ∈ u, nondown x) : u <+: (u ++ tail).takeWhile nondown := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha := h a List.mem_cons_self
    simp [ha, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem exists_childWord {n : ℕ} (p : Paths (n + 1)) :
    ∃ w : Paths n, ∃ k : Fin (pathLabel w.val), childWord w.val k.val = p.val := by
  have hv := p.property.1
  have hs := p.property.2
  rcases starts_of_path hv with he | ⟨v, he⟩ | ⟨v, he⟩
  · simp [he, pathSize] at hs
  · have hmem : Valid v := prepend_diagonal_valid v |>.mp (he ▸ hv)
    have hsize : pathSize v = n := by
      rw [he, show none :: v = childWord v 0 by simp [childWord], child_size] at hs
      omega
    have hk : 0 < pathLabel v := by simp [pathLabel]
    exact ⟨⟨v, hmem, hsize⟩, ⟨0, hk⟩, by simp [childWord, he]⟩
  · let u := v.takeWhile nondown
    let rest := v.dropWhile nondown
    have hsplit : u ++ rest = v := List.takeWhile_append_dropWhile
    have hnu : ∀ x ∈ u, nondown x := fun _ hx => List.mem_takeWhile_imp hx
    cases hrest : rest with
    | nil =>
      have hcount := hv.1
      rw [he, ← hsplit, hrest, List.append_nil] at hcount
      simp [countD_zero_of_nondown u hnu] at hcount
    | cons x tail =>
      have hdrop : v.dropWhile nondown = x :: tail := hrest
      have hn := List.dropWhile_get_zero_not nondown v (by rw [hdrop]; simp)
      have hx : x = some D := by
        cases x with
        | none => simp [hdrop, nondown] at hn
        | some x => cases x <;> simp_all [nondown]
      subst x
      have hw : p.val = some U :: (u ++ some D :: tail) := by rw [he, ← hsplit, hrest]
      have hold : Valid (u ++ tail) := (valid_wrap_prefix u tail hnu).mp (hw ▸ hv)
      have hu : (u ++ tail).take u.length = u := List.take_append_length
      have ht : (u ++ tail).drop u.length = tail := List.drop_append_length
      have heq : childWord (u ++ tail) (u.length + 1) = p.val := by
        rw [childWord, ite_eq_right (by omega), Nat.add_sub_cancel, hu, ht, hw]
      have hsize := child_size (u ++ tail) (u.length + 1)
      rw [heq, hs] at hsize
      have hlen := (prefix_takeWhile_append u tail hnu).length_le
      have hindex : u.length + 1 < pathLabel (u ++ tail) := by unfold pathLabel; omega
      exact ⟨⟨u ++ tail, hold, by omega⟩, ⟨u.length + 1, hindex⟩, heq⟩

noncomputable def pathChildren (n : ℕ) :
    (Σ w : Paths n, Fin (pathLabel w.val)) ≃ Paths (n + 1) := by
  let forward (pair : Σ w : Paths n, Fin (pathLabel w.val)) : Paths (n + 1) :=
    ⟨childWord pair.1.val pair.2.val, child_valid pair.1.property.1 pair.2.isLt,
      (child_size _ _).trans (congrArg (· + 1) pair.1.property.2)⟩
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · rintro ⟨w, k⟩ ⟨v, j⟩ he
    have hw : childWord w.val k.val = childWord v.val j.val := congrArg Subtype.val he
    have hpair := (child_decode w.val k.isLt).symm.trans (hw ▸ child_decode v.val j.isLt)
    have hvw : w = v := Subtype.ext (Prod.mk.inj hpair).1
    subst v
    have hkj := Fin.ext (Prod.mk.inj hpair).2
    subst j
    rfl
  · intro p
    obtain ⟨w, k, h⟩ := exists_childWord p
    exact ⟨⟨w, k⟩, Subtype.ext h⟩

open DyckStep
open D5.S3.Combinatorics.VincularStack.VincularStackCounting

private theorem zero_path (w : Paths 0) : w.val = [] := by
  have h := w.property.2
  have hbal := w.property.1.1
  have hs : w.val.count (some U) = 0 ∧ w.val.count none = 0 := by
    unfold pathSize at h
    omega
  have hd : w.val.count (some D) = 0 := by omega
  cases he : w.val with
  | nil => rfl
  | cons a rest =>
    rw [he] at hs hd
    rcases a with _ | a
    · simp at hs
    · cases a <;> simp_all

theorem paths_level (depth : ℕ) :
    ∃ e : Paths depth ≃ (labelledLevel depth).1,
      ∀ w, pathLabel w.val = (labelledLevel depth).2 (e w) := by
  induction depth with
  | zero =>
    let empty : Paths 0 := ⟨[], by simp [Valid], by simp [pathSize]⟩
    let equiv : Paths 0 ≃ PUnit :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => empty
        left_inv := fun w => Subtype.ext (zero_path w).symm
        right_inv := fun _ => rfl }
    exact ⟨equiv, fun w => by rw [zero_path w]; rfl⟩
  | succ depth ih =>
    obtain ⟨old, hlabel⟩ := ih
    let parents := pathChildren depth
    let edges (w : Paths depth) := finCongr (hlabel w)
    let equiv := (parents.symm.trans (Equiv.sigmaCongrRight edges)).trans
      (Equiv.sigmaCongrLeft (β := fun node : (labelledLevel depth).1 =>
        Fin ((labelledLevel depth).2 node)) old)
    refine ⟨equiv, ?_⟩
    intro w
    let pair := parents.symm w
    have hw : w.val = childWord pair.1.val pair.2.val :=
      (congrArg Subtype.val (parents.apply_symm_apply w)).symm
    rw [hw, child_label pair.2.isLt]
    change (if pair.2.val = 0 then pathLabel pair.1.val + 1 else pair.2.val + 2) =
      if pair.2.val = 0 then (labelledLevel depth).2 (old pair.1) + 1 else pair.2.val + 2
    split_ifs
    · exact congrArg (· + 1) (hlabel pair.1)
    · rfl

open DyckStep

/-- The list marking the diagonal steps. -/
def diagonalMask (w : List PathStep) : List Bool := w.map Option.isNone

def restoreDiagonals : List Bool → List DyckStep → List PathStep
  | [], _ => []
  | true :: mask, d => none :: restoreDiagonals mask d
  | false :: _, [] => []
  | false :: mask, a :: d => some a :: restoreDiagonals mask d

private theorem mask_diagonal_count (w : List PathStep) :
    (diagonalMask w).count true = w.count none := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [diagonalMask, ← ih]

private theorem mask_nondiagonal_count (w : List PathStep) :
    (diagonalMask w).count false = (eraseDiagonal w).length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [diagonalMask, eraseDiagonal] at ih ⊢ <;> omega

private theorem restore_own_mask (w : List PathStep) :
    restoreDiagonals (diagonalMask w) (eraseDiagonal w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [diagonalMask, eraseDiagonal, restoreDiagonals] at ih ⊢ <;> exact ih

private theorem restore_output (mask : List Bool) (d : List DyckStep)
    (matchLength : mask.count false = d.length) :
    diagonalMask (restoreDiagonals mask d) = mask ∧
      eraseDiagonal (restoreDiagonals mask d) = d := by
  induction mask generalizing d with
  | nil =>
    obtain rfl : d = [] := List.length_eq_zero_iff.mp (by simpa using matchLength.symm)
    simp [restoreDiagonals, diagonalMask, eraseDiagonal]
  | cons mark mask ih =>
    cases mark with
    | false =>
      cases d with
      | nil => simp at matchLength
      | cons step d =>
        have he := ih d (by simpa using matchLength)
        simpa [restoreDiagonals, diagonalMask, eraseDiagonal] using he
    | true =>
      have he := ih d (by simpa using matchLength)
      simpa [restoreDiagonals, diagonalMask, eraseDiagonal] using he

def Masks (length down : ℕ) :=
  {mask : List Bool // mask.length = length ∧ mask.count false = down}

private theorem mask_false_le_length (mask : List Bool) : mask.count false ≤ mask.length := by
  have h := List.count_false_add_count_true mask
  omega

private theorem masks_finite (length down : ℕ) : Finite (Masks length down) := by
  let toList (f : Fin length → Bool) : {mask : List Bool // mask.length = length} :=
    ⟨List.ofFn f, List.length_ofFn⟩
  let e : {mask : List Bool // mask.length = length} ≃ (Fin length → Bool) :=
    (Equiv.ofBijective toList ⟨fun _ _ h => List.ofFn_injective (congrArg Subtype.val h), by
      intro l
      refine ⟨fun i => l.val[i.val]'(l.property.symm ▸ i.isLt), ?_⟩
      apply Subtype.ext
      change List.ofFn (fun i : Fin length => l.val[i.val]'(l.property.symm ▸ i.isLt)) = l.val
      apply List.ext_getElem
      · simp [l.property]
      · intro i hi hj
        simp⟩).symm
  let _ := Finite.of_equiv _ e.symm
  exact Finite.of_injective (fun m : Masks length down => (⟨m.val, m.property.1⟩ :
    {mask : List Bool // mask.length = length}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {mask : List Bool // mask.length = length} =>
      x.val) h))

private def prependMask (length down : ℕ) (b : Bool) (m : Masks length down) :
    Masks (length + 1) (down + (if b = false then 1 else 0)) := by
  refine ⟨b :: m.val, by simp [m.property.1], ?_⟩
  cases b <;> simp [m.property.2]

private theorem masks_succ_card (length down : ℕ) :
    Nat.card (Masks (length + 1) (down + 1)) =
      Nat.card (Masks length down) + Nat.card (Masks length (down + 1)) := by
  let f : Masks length down ⊕ Masks length (down + 1) → Masks (length + 1) (down + 1)
    | .inl m => prependMask length down false m
    | .inr m => prependMask length (down + 1) true m
  let e := Equiv.ofBijective f ⟨by
    rintro (a | a) (b | b) h
    all_goals
      have hv := congrArg Subtype.val h
      simp only [f, prependMask, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
        false_and, true_and] at hv
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact congrArg Sum.inr (Subtype.ext hv),
    by
      intro m
      obtain ⟨m, hlen, hcount⟩ := m
      cases m with
      | nil => simp at hlen
      | cons b m =>
        cases b with
        | false =>
          have hl : m.length = length := by simpa using hlen
          have hc : m.count false = down := by simpa using hcount
          exact ⟨.inl ⟨m, hl, hc⟩, rfl⟩
        | true =>
          have hl : m.length = length := by simpa using hlen
          have hc : m.count false = down + 1 := by simpa using hcount
          exact ⟨.inr ⟨m, hl, hc⟩, rfl⟩⟩
  let _ := masks_finite length down
  let _ := masks_finite length (down + 1)
  rw [← Nat.card_congr e, Nat.card_sum]

private theorem masks_zero_count (length : ℕ) : Nat.card (Masks length 0) = 1 := by
  have unique_mask (m : Masks length 0) : m.val = List.replicate length true := by
    have ha : ∀ a ∈ m.val, a = true := by
      intro a hm
      cases a with
      | true => rfl
      | false => exact ((List.count_pos_iff.mpr hm).ne' m.property.2).elim
    exact (List.eq_replicate_of_mem ha).trans (congrArg (List.replicate · true) m.property.1)
  let e : Masks length 0 ≃ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨List.replicate length true, by simp, by
        apply List.count_eq_zero_of_not_mem
        simp⟩
      left_inv := fun m => Subtype.ext (unique_mask m).symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp)

private theorem masks_card (length down : ℕ) : Nat.card (Masks length down) = length.choose down := by
  induction length generalizing down with
  | zero =>
    cases down with
    | zero => simp [masks_zero_count]
    | succ down =>
      have : IsEmpty (Masks 0 (down + 1)) := ⟨fun m => by
        have h := (mask_false_le_length m.val).trans_eq m.property.1
        rw [m.property.2] at h
        omega⟩
      simp
  | succ length ih =>
    cases down with
    | zero => simp [masks_zero_count]
    | succ down =>
      rw [masks_succ_card, ih, ih, Nat.choose_succ_succ, add_comm]

private theorem erased_count (w : List PathStep) (d : DyckStep) :
    (eraseDiagonal w).count d = w.count (some d) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [eraseDiagonal, List.count_cons, ← ih]

private def eraseAsDyck (w : List PathStep) (h : Valid w) : DyckWord :=
  ⟨eraseDiagonal w,
    by simpa only [erased_count] using h.1,
    fun i => by
      obtain ⟨p, hp⟩ := (valid_iff_dyck w).mp h
      simpa only [hp] using p.count_D_le_count_U i⟩

private theorem pathSize_eq_mask (w : List PathStep) (d : DyckWord)
    (he : d.toList = eraseDiagonal w) :
    pathSize w = d.semilength + (diagonalMask w).count true := by
  rw [pathSize, mask_diagonal_count, DyckWord.semilength, he, erased_count]

private theorem encode_path_length (w : List PathStep) (d : DyckWord)
    (he : d.toList = eraseDiagonal w) :
    (diagonalMask w).length = pathSize w + d.semilength := by
  have hd := d.two_mul_semilength_eq_length
  have hb := List.count_false_add_count_true (diagonalMask w)
  rw [mask_nondiagonal_count, ← he, ← hd] at hb
  have hs := pathSize_eq_mask w d he
  omega

private noncomputable def pathObjects (n : ℕ) :
    Paths n ≃ Σ k : Fin (n + 1), {d : DyckWord // d.semilength = k.val} ×
      Masks (n + k.val) (2 * k.val) := by
  let forward (w : Paths n) :
      Σ k : Fin (n + 1), {d : DyckWord // d.semilength = k.val} ×
        Masks (n + k.val) (2 * k.val) := by
    let d := eraseAsDyck w.val w.property.1
    have he : d.toList = eraseDiagonal w.val := rfl
    have hs := pathSize_eq_mask w.val d he
    have hn := w.property.2
    have hk : d.semilength < n + 1 := by omega
    refine ⟨⟨d.semilength, hk⟩, ⟨d, rfl⟩, ⟨diagonalMask w.val, ?_, ?_⟩⟩
    · exact (encode_path_length w.val d he).trans (congrArg (· + d.semilength) hn)
    · rw [mask_nondiagonal_count, ← he, ← d.two_mul_semilength_eq_length]
  let backward (data : Σ k : Fin (n + 1), {d : DyckWord // d.semilength = k.val} ×
        Masks (n + k.val) (2 * k.val)) : Paths n := by
    obtain ⟨k, d, m⟩ := data
    let w := restoreDiagonals m.val d.val.toList
    have hm : m.val.count false = d.val.toList.length := by
      rw [m.property.2, ← d.val.two_mul_semilength_eq_length, d.property]
    have split := restore_output m.val d.val.toList hm
    have hs := pathSize_eq_mask w d.val split.2.symm
    have hn := List.count_false_add_count_true m.val
    rw [m.property.1, m.property.2] at hn
    have hsize : pathSize w = n := by
      rw [d.property, split.1] at hs
      omega
    exact ⟨w, (valid_iff_dyck w).mpr ⟨d.val, split.2.symm⟩, hsize⟩
  refine { toFun := forward, invFun := backward, left_inv := ?_, right_inv := ?_ }
  · intro w
    apply Subtype.ext
    exact restore_own_mask w.val
  · rintro ⟨k, d, m⟩
    have hm : m.val.count false = d.val.toList.length := by
      rw [m.property.2, ← d.val.two_mul_semilength_eq_length, d.property]
    let w := backward ⟨k, d, m⟩
    have split := restore_output m.val d.val.toList hm
    have hd : eraseAsDyck w.val w.property.1 = d.val := DyckWord.ext split.2
    have hk : (forward w).1 = k := Fin.ext (congrArg DyckWord.semilength hd |>.trans d.property)
    have hd' : (forward w).2.1.val = d.val := hd
    have hm' : (forward w).2.2.val = m.val := split.1
    change forward w = ⟨k, d, m⟩
    generalize forward w = out at hk hd' hm' ⊢
    obtain ⟨j, d', m'⟩ := out
    change j = k at hk
    subst j
    have he : d' = d := Subtype.ext hd'
    have he' : m' = m := Subtype.ext hm'
    rw [he, he']

theorem path_count_binomial (n : ℕ) :
    Nat.card (Paths n) = ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k := by
  classical
  rw [Nat.card_congr (pathObjects n)]
  let _ (k : Fin (n + 1)) : Finite (Masks (n + k.val) (2 * k.val)) := masks_finite _ _
  rw [Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.card_prod, masks_card, Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan,
    mul_comm]

end D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
