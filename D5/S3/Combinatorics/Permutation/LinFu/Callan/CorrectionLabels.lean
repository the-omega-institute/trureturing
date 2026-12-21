/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/CorrectionLabels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/CorrectionLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Defs]
   utility: none
   digest: The threshold correction and its inverse have exact label and slot bounds. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.ThresholdCorrection
import Mathlib.Logic.Equiv.Defs

/-! The threshold correction and its inverse have exact label and slot bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- Replace the selected ordered slot by slots whose parent is the current label. -/
def fill (parents : List Nat) (a : Op) (label : Nat) : List Nat :=
  parents.take (a.slot - 1) ++ List.replicate a.degree label ++ parents.drop a.slot

private theorem fill_length {parents : List Nat} {a : Op} (h : Fits parents.length a) (label : Nat) :
    ((fill parents a label).length : Int) = next parents.length a := by
  obtain ⟨hpos, hle, _⟩ := h
  have ht : a.slot - 1 ≤ parents.length := by omega
  simp [fill, next, Nat.min_eq_left ht]
  omega

def rightmost (w : Int) (a : Op) : Prop := a.degree ≠ 0 ∧ w = (a.slot : Int)
instance (w : Int) (a : Op) : Decidable (rightmost w a) := inferInstanceAs (Decidable (_ ∧ _))

private theorem fill_last {parents : List Nat} {a : Op} {label : Nat}
    (h : Fits parents.length a) (hnext : 1 ≤ next parents.length a) :
    (fill parents a label).getLast? =
      if rightmost parents.length a then some label else parents.getLast? := by
  obtain ⟨_, hle, hleaf⟩ := h
  by_cases hslot : a.slot = parents.length
  · have hdeg : a.degree ≠ 0 := by
      intro hd
      have h1 := hleaf hd
      simp [next, hd, ← hslot, h1] at hnext
    simp [fill, List.getLast?_replicate, rightmost, hslot, hdeg]
  · have hlt : a.slot < parents.length := by omega
    have hdiff : (parents.length : Int) ≠ (a.slot : Int) := by omega
    simp [fill, List.getLast?_drop, Nat.not_le_of_lt hlt, rightmost, hdiff]
    cases ht : parents.getLast? with
    | none =>
      have he := List.getLast?_eq_none_iff.mp ht
      simp [he] at hlt
    | some x => rfl

private theorem final_fit {w : Int} {a : Op} (hf : Fits w a) (he : next w a = 0) :
    a = F ∧ w = 1 := by
  obtain ⟨hp, hw, hl⟩ := hf
  have hd : a.degree = 0 := by simp [next] at he; omega
  have hi := hl hd
  refine ⟨by cases a; simp_all [F], ?_⟩
  simp [next, hd] at he
  omega

def lastRight : Nat → Nat → Int → List Op → Nat
  | parent, _, _, [] => parent
  | parent, label, w, a :: xs =>
    lastRight (if rightmost w a then label else parent) (label + 1) (next w a) xs

/-- The parent actually present on the slot consumed by the last operation. -/
def finalParent : Nat → List Nat → List Op → Option Nat
  | _, _, [] => none
  | _, parents, [a] => parents[a.slot - 1]?
  | label, parents, a :: b :: xs => finalParent (label + 1) (fill parents a label) (b :: xs)

private theorem finalParent_eq_lastRight {xs : List Op} {parents : List Nat}
    {label parent : Nat} (hn : xs ≠ []) (hp : parents.getLast? = some parent)
    (ht : Trace parents.length xs) (he : width parents.length xs = 0) :
    finalParent label parents xs = some (lastRight parent label parents.length xs) := by
  induction xs generalizing parents label parent with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil =>
      obtain ⟨rfl, hw⟩ := final_fit ht.1 he
      have hlen : parents.length = 1 := by omega
      obtain ⟨v, tail, rfl⟩ := List.exists_cons_of_ne_nil (l := parents)
        (by intro h; simp [h] at hlen)
      have : tail = [] := by simpa using hlen
      subst tail
      simp [finalParent, lastRight, F, rightmost] at hp ⊢
      exact hp
    | cons b xs =>
      have hb := ht.2.1.1
      have hb' := ht.2.1.2.1
      have hw : 1 ≤ next parents.length a := by omega
      have hlen := fill_length ht.1 label
      have hp' := fill_last (label := label) ht.1 hw
      rw [hp] at hp'
      change finalParent (label + 1) (fill parents a label) (b :: xs) =
        some (lastRight (if rightmost (parents.length : Int) a then label else parent)
          (label + 1) (next parents.length a) (b :: xs))
      rw [← hlen]
      have hf : (fill parents a label).getLast? =
          some (if rightmost (parents.length : Int) a then label else parent) := by
        split <;> simp [*] at hp' ⊢
      exact ih (by simp) hf (hlen.symm ▸ ht.2) (hlen.symm ▸ he)

private theorem lastRight_append (parent label : Nat) (w : Int) (xs ys : List Op) :
    lastRight parent label w (xs ++ ys) =
      lastRight (lastRight parent label w xs) (label + xs.length) (width w xs) ys := by
  induction xs generalizing parent label w with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, lastRight, ih]
    simp only [lastRight, width, List.length_cons]
    congr 1
    omega

private theorem lastRight_lt {parent label : Nat} (hp : parent < label) (w : Int) (xs : List Op) :
    lastRight parent label w xs < label + xs.length := by
  induction xs generalizing parent label w with
  | nil => exact hp
  | cons a xs ih =>
    have hnext : (if rightmost w a then label else parent) < label + 1 := by
      split <;> omega
    have h := ih hnext (next w a)
    simp only [lastRight, List.length_cons]
    omega

private theorem lastRight_ge_iff {parent label t : Nat} (ht : t ≤ label) (w : Int) (xs : List Op) :
    t ≤ lastRight parent label w xs ↔ t ≤ parent ∨ 0 ∈ slacks w xs := by
  induction xs generalizing parent label w with
  | nil => simp [lastRight, slacks]
  | cons a xs ih =>
    rw [lastRight, ih (by omega)]
    by_cases hd : a.degree = 0
    · simp [slacks, rightmost, hd]
    · by_cases hs : w = (a.slot : Int)
      · simp [slacks, rightmost, hd, hs, ht]
      · have hsub : (0 : Int) ≠ w - (a.slot : Int) := by omega
        simp [slacks, rightmost, hd, hs, hsub]

def firstLeaf (x : Word) : Nat := if x.ops.isEmpty then 0 else x.ops.findIdx isLeaf + 1

def parentPlusOne (x : Word) : Nat :=
  ((finalParent 1 (List.replicate x.root 0) x.ops).getD 0) + 1

theorem parentPlusOne_eq {x : Word} (h : Legal x) (hn : x.ops ≠ []) :
    parentPlusOne x = lastRight 0 1 x.root x.ops + 1 := by
  have hp := legal_root_pos h hn
  have hr : (List.replicate x.root 0).getLast? = some 0 := by
    simp [List.getLast?_replicate, show x.root ≠ 0 by omega]
  have ht : Trace (List.replicate x.root (0 : Nat)).length x.ops := by simpa using h.1
  have he : width (List.replicate x.root (0 : Nat)).length x.ops = 0 := by simpa using h.2
  have eq := finalParent_eq_lastRight (label := 1) hn hr ht he
  simp [parentPlusOne, eq]

private theorem parentPlusOne_gt_iff {x : Word} {p : Nat} (h : Legal x) (hp : p < x.ops.length) :
    p + 1 < parentPlusOne x ↔
      0 ∈ slacks (width x.root (x.ops.take p)) (x.ops.drop p) := by
  have hne : x.ops ≠ [] := by intro eq; simp [eq] at hp
  rw [parentPlusOne_eq h hne, Nat.add_lt_add_iff_right]
  have ht : (x.ops.take p).length = p := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
  have hsplit := lastRight_append 0 1 x.root (x.ops.take p) (x.ops.drop p)
  rw [List.take_append_drop, ht] at hsplit
  have hb := lastRight_lt (by decide : 0 < 1) (x.root : Int) (x.ops.take p)
  rw [ht] at hb
  rw [hsplit, show 1 + p = p + 1 by omega]
  change p + 1 ≤ lastRight (lastRight 0 1 x.root (x.ops.take p)) (p + 1)
    (width x.root (x.ops.take p)) (x.ops.drop p) ↔ _
  rw [lastRight_ge_iff (Nat.le_refl _), or_iff_right (by omega)]

private theorem internalPrefix_iff_findIdx {x : Word} (h : Legal x) {k : Nat} (hk : k ≤ x.ops.length) :
    InternalPrefix k x.ops ↔ k ≤ x.ops.findIdx isLeaf := by
  have hf := trace_wellFormed h.1
  constructor
  · intro hi
    by_contra! hl
    have hidx : x.ops.findIdx isLeaf < x.ops.length := hl.trans_le hk
    have hleaf : x.ops[x.ops.findIdx isLeaf] = F := by
      have := List.findIdx_getElem (p := isLeaf) (w := hidx)
      simpa [isLeaf] using this
    have hm : x.ops[x.ops.findIdx isLeaf] ∈ x.ops.take k :=
      List.mem_take_iff_getElem.mpr ⟨_, by simpa [Nat.min_eq_left hk] using hl, rfl⟩
    exact internal_ne_F (hi _ hm) hleaf
  · intro hidx a ha
    obtain ⟨j, hj, eq⟩ := List.mem_take_iff_getElem.mp ha
    have hjk : j < k := by simpa [List.length_take, Nat.min_eq_left hk] using hj
    have hidx' := List.not_of_lt_findIdx (hjk.trans_le hidx)
    by_contra! hz
    have hdegree : a.degree = 0 := by omega
    have hslot := (hf a (List.take_subset _ _ ha)).2 hdegree
    have he : a = F := by cases a; simp_all [F]
    simp [isLeaf, eq, he] at hidx'

private theorem source_labels {m p : Nat} {x : Word} (hp : p + 1 < m) :
    A m p x ↔ Legal x ∧ x.ops.length = m ∧ p + 1 ≤ firstLeaf x ∧ p + 1 < parentPlusOne x := by
  by_cases h : Legal x
  · by_cases hm : x.ops.length = m
    · have hlen : p < x.ops.length := by omega
      have hne : x.ops.isEmpty = false := by
        cases e : x.ops with
        | nil => simp [e] at hm; omega
        | cons _ _ => simp
      simp only [A, h, hm, true_and, firstLeaf, hne, Bool.false_eq_true, ite_false,
        internalPrefix_iff_findIdx h (by omega : p ≤ x.ops.length),
        Nat.add_le_add_iff_right, parentPlusOne_gt_iff h hlen]
    · simp [A, hm]
  · simp [A, h]

private theorem target_labels {m p : Nat} {x : Word} (hp : p + 1 < m) :
    Target m p x ↔ Legal x ∧ x.ops.length = m ∧ p + 1 < firstLeaf x := by
  by_cases h : Legal x
  · by_cases hm : x.ops.length = m
    · have hne : x.ops.isEmpty = false := by
        cases e : x.ops with
        | nil => simp [e] at hm; omega
        | cons _ _ => simp
      simp only [Target, h, hm, true_and, firstLeaf, hne, Bool.false_eq_true, ite_false,
        internalPrefix_iff_findIdx h (by omega : p + 1 ≤ x.ops.length),
        Nat.add_lt_add_iff_right, show p < m by omega]
      omega
    · simp [Target, hm]
  · simp [Target, h]

theorem trace_last_leaf {w : Int} {xs : List Op} (hn : xs ≠ [])
    (ht : Trace w xs) (he : width w xs = 0) : xs.getLast? = some F := by
  induction xs generalizing w with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => exact congrArg some (final_fit ht.1 he).1
    | cons b ys => exact ih (by simp) ht.2 he

theorem firstLeaf_bounds {x : Word} (h : Legal x) (hn : x.ops ≠ []) :
    0 < firstLeaf x ∧ firstLeaf x ≤ x.ops.length := by
  have hm : F ∈ x.ops := List.mem_of_getLast? (trace_last_leaf hn h.1 h.2)
  have hpos : x.ops.findIdx isLeaf < x.ops.length :=
    List.findIdx_lt_length_of_exists ⟨F, hm, by decide⟩
  have hne : x.ops.isEmpty = false := by cases e : x.ops <;> simp_all
  simpa [firstLeaf, hne, Nat.succ_le_iff] using hpos

/-- Source domain in one-based leaf and parent labels. -/
def ThresholdSource (m s : Nat) (x : Word) : Prop :=
  Legal x ∧ x.ops.length = m ∧ s ≤ firstLeaf x ∧ s < parentPlusOne x

def ThresholdTarget (m s : Nat) (x : Word) : Prop :=
  Legal x ∧ x.ops.length = m ∧ s < firstLeaf x

def thresholdEquiv (m s : Nat) (hs : s < m) :
    {x : Word // ThresholdSource m s x} ≃ {x : Word // ThresholdTarget m s x} := by
  cases s with
  | zero =>
    have src_zero : ∀ x : Word, ThresholdSource m 0 x ↔ Legal x ∧ x.ops.length = m := by
      intro x
      simp [ThresholdSource, parentPlusOne]
    have tgt_zero : ∀ x : Word, ThresholdTarget m 0 x ↔ Legal x ∧ x.ops.length = m := by
      intro x
      constructor
      · exact fun h => ⟨h.1, h.2.1⟩
      · intro ⟨h, hm⟩
        have hn : x.ops ≠ [] := by intro eq; simp [eq] at hm; omega
        exact ⟨h, hm, (firstLeaf_bounds h hn).1⟩
    exact
      { toFun := fun x => ⟨x, (tgt_zero x).mpr ((src_zero x).mp x.property)⟩
        invFun := fun x => ⟨x, (src_zero x).mpr ((tgt_zero x).mp x.property)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  | succ p =>
    exact
      { toFun := fun x => ⟨correction (p + 1) x,
          (target_labels hs).mp (correction_target ((source_labels hs).mpr x.property))⟩
        invFun := fun x => ⟨inverse (p + 1) x,
          (source_labels hs).mp (inverse_source ((target_labels hs).mpr x.property))⟩
        left_inv := fun x => Subtype.ext (inverse_correction ((source_labels hs).mpr x.property))
        right_inv := fun x => Subtype.ext (correction_inverse ((target_labels hs).mpr x.property)) }

theorem thresholdEquiv_apply {m s : Nat} (hs : s < m)
    (x : {x : Word // ThresholdSource m s x}) :
    (thresholdEquiv m s hs x).val = correction s x.val := by
  cases s <;> rfl

theorem threshold_stat {m s : Nat} (hs : s < m)
    (x : {x : Word // ThresholdSource m s x}) :
    D s (thresholdEquiv m s hs x).val = C s x.val := by
  rw [thresholdEquiv_apply]
  cases s with
  | zero =>
    have hlen := x.property.2.1
    apply correction_zero_stat x.property.1
    intro eq
    simp [eq] at hlen
    omega
  | succ p => exact correction_stat ((source_labels hs).mpr x.property)

theorem threshold_leaves {m s : Nat} (hs : s < m)
    (x : {x : Word // ThresholdSource m s x}) :
    leaves (thresholdEquiv m s hs x).val.ops = leaves x.val.ops := by
  rw [thresholdEquiv_apply]
  cases s with
  | zero => rfl
  | succ p => exact correction_leaves ((source_labels hs).mpr x.property)

theorem empty_word {x : Word} (h : Legal x) (hm : x.ops.length = 0) :
    x = ⟨0, []⟩ ∧ firstLeaf x = 0 ∧ C 0 x = 0 := by
  obtain ⟨k, xs⟩ := x
  have hx : xs = [] := List.length_eq_zero_iff.mp hm
  subst xs
  have hk : (k : Int) = 0 := h.2
  have : k = 0 := by omega
  subst k
  exact ⟨rfl, rfl, rfl⟩

end D5.S3.Combinatorics.Permutation.LinFu.Callan
