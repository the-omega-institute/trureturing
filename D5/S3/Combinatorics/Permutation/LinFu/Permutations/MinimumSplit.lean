/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/MinimumSplit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/MinimumSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cutting at one gives invertible ordered factors and the constraints on their two alphabets. -/

import D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization

/-! Cutting at one gives invertible ordered factors and the constraints on their two alphabets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

def upperLabels (n : ℕ) : Finset ℕ := (List.range' 2 n).toFinset

@[simp] theorem mem_upperLabels {x n : ℕ} : x ∈ upperLabels n ↔ 1 < x ∧ x ≤ n + 1 := by
  simp only [upperLabels, List.mem_toFinset, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hx
    exact ⟨x - 2, by omega, by omega⟩

private theorem perm_splice_iff {n : ℕ} {L R : List ℕ} :
    (Splice L R).Perm (alphabet (n + 1)) ↔ (L ++ R).Perm (List.range' 2 n) := by
  have he : alphabet (n + 1) = 1 :: List.range' 2 n := by rfl
  rw [he]
  exact ⟨fun h => (List.perm_middle.symm.trans h).cons_inv,
    fun h => List.perm_middle.trans (h.cons 1)⟩

private theorem spliceLabels {n : ℕ} {L R : List ℕ} (p : (L ++ R).Perm (List.range' 2 n)) :
    L.Nodup ∧ R.Nodup ∧ L.Disjoint R ∧ L.toFinset ∪ R.toFinset = upperLabels n := by
  have hn := p.nodup_iff.mpr (List.nodup_range' (s := 2) (n := n))
  refine ⟨(List.nodup_append.mp hn).1, (List.nodup_append.mp hn).2.1, ?_, ?_⟩
  · exact List.disjoint_left.mpr fun {_} hx hy => (List.nodup_append.mp hn).2.2 _ hx _ hy rfl
  · ext x
    simpa [upperLabels] using (p.mem_iff (a := x))

private theorem entries_gt_one {n : ℕ} {L R : List ℕ} (p : (L ++ R).Perm (List.range' 2 n)) :
    (∀ x ∈ L, 1 < x) ∧ (∀ x ∈ R, 1 < x) := by
  have labels := (spliceLabels p).2.2.2
  constructor
  · intro x hx
    exact (mem_upperLabels.mp (labels ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hx))).1
  · intro x hx
    exact (mem_upperLabels.mp (labels ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hx))).1

def leftAtMin (w : List ℕ) : List ℕ := w.take (w.idxOf 1)
def rightAtMin (w : List ℕ) : List ℕ := w.drop (w.idxOf 1 + 1)

private theorem cuts_splice {L R : List ℕ} (h : 1 ∉ L) :
    leftAtMin (Splice L R) = L ∧ rightAtMin (Splice L R) = R := by
  have hi : (Splice L R).idxOf 1 = L.length := by
    simp [Splice, List.idxOf_append_of_notMem h]
  constructor
  · rw [leftAtMin, hi]
    exact List.take_left
  · rw [rightAtMin, hi, Splice, List.drop_append, List.drop_eq_nil_of_le (by omega),
      show L.length + 1 - L.length = 1 by omega]
    rfl

private theorem splice_cuts {n : ℕ} (w : Standard (n + 1)) :
    Splice (leftAtMin w.val) (rightAtMin w.val) = w.val := by
  have hm : 1 ∈ w.val := w.property.mem_iff.mpr (mem_alphabet.mpr ⟨by omega, by omega⟩)
  obtain ⟨L, R, h⟩ := List.append_of_mem hm
  have he : Splice L R = w.val := h.symm
  have p := perm_splice_iff.mp (he ▸ w.property)
  have hn : 1 ∉ L := fun hm => by have := (entries_gt_one p).1 1 hm; omega
  rw [← he, (cuts_splice (R := R) hn).1, (cuts_splice (R := R) hn).2]

@[ext] structure RawSplit (n : ℕ) where
  left : List ℕ
  right : List ℕ
  perm : (left ++ right).Perm (List.range' 2 n)
  avoidLeft : Avoid2314 left
  avoidRight : Avoid2314 right
  shuffle : ShuffleBound left right

def splitRaw {n : ℕ} (w : Avoiders (n + 1)) : RawSplit n := by
  have p := perm_splice_iff.mp ((splice_cuts w.val).symm ▸ w.val.property)
  have ha := (avoid_splice_iff (entries_gt_one p).1 (entries_gt_one p).2
    (spliceLabels p).2.2.1).mp ((splice_cuts w.val).symm ▸ w.property)
  exact ⟨leftAtMin w.val.val, rightAtMin w.val.val, p, ha.1, ha.2.1, ha.2.2⟩

def joinRaw {n : ℕ} (p : RawSplit n) : Avoiders (n + 1) :=
  ⟨⟨Splice p.left p.right, perm_splice_iff.mpr p.perm⟩,
    (avoid_splice_iff (entries_gt_one p.perm).1 (entries_gt_one p.perm).2
      (spliceLabels p.perm).2.2.1).mpr ⟨p.avoidLeft, p.avoidRight, p.shuffle⟩⟩

@[simp] private theorem joinRaw_splitRaw {n : ℕ} (w : Avoiders (n + 1)) : joinRaw (splitRaw w) = w :=
  Subtype.ext (Subtype.ext (splice_cuts w.val))

@[simp] private theorem splitRaw_joinRaw {n : ℕ} (p : RawSplit n) : splitRaw (joinRaw p) = p := by
  have hn : 1 ∉ p.left := fun hm => by have := (entries_gt_one p.perm).1 1 hm; omega
  exact RawSplit.ext (cuts_splice (R := p.right) hn).1 (cuts_splice (R := p.right) hn).2

/-- The two label sets partition the labels above 1. Both factors are independently
standardized to start at 1, and the shuffle bound is evaluated on the restored labels. -/
@[ext] structure MinSplit (n : ℕ) where
  leftLabels : Finset ℕ
  rightLabels : Finset ℕ
  left : Avoiders leftLabels.card
  right : Avoiders rightLabels.card
  disjoint : Disjoint leftLabels rightLabels
  union : leftLabels ∪ rightLabels = upperLabels n
  shuffle : ShuffleBound (restore leftLabels left.val).val (restore rightLabels right.val).val

def rankSplit {n : ℕ} (p : RawSplit n) : MinSplit n := by
  let L := onOwnLabels p.left (spliceLabels p.perm).1
  let R := onOwnLabels p.right (spliceLabels p.perm).2.1
  refine ⟨p.left.toFinset, p.right.toFinset, ⟨standardize L, (avoid_standardize_iff L).mpr p.avoidLeft⟩,
    ⟨standardize R, (avoid_standardize_iff R).mpr p.avoidRight⟩, ?_,
    (spliceLabels p.perm).2.2.2, ?_⟩
  · exact Finset.disjoint_left.mpr fun {_} hx hy =>
      List.disjoint_left.mp (spliceLabels p.perm).2.2.1
        (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  · change ShuffleBound (restore _ (standardize L)).val (restore _ (standardize R)).val
    rw [restore_standardize, restore_standardize]
    exact p.shuffle

def unrankSplit {n : ℕ} (p : MinSplit n) : RawSplit n := by
  let L := restore p.leftLabels p.left.val
  let R := restore p.rightLabels p.right.val
  refine ⟨L.val, R.val, ?_, ?_, ?_, p.shuffle⟩
  · have hn : (L.val ++ R.val).Nodup := (onLabels_nodup L).append (onLabels_nodup R)
      (List.disjoint_left.mpr fun {_} hx hy => Finset.disjoint_left.mp p.disjoint
        ((onLabels_mem L).mp hx) ((onLabels_mem R).mp hy))
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_range')).mpr
    intro x
    rw [List.mem_append, onLabels_mem L, onLabels_mem R, ← Finset.mem_union, p.union]
    exact List.mem_toFinset
  · exact (avoid_standardize_iff L).mp (by simpa only [L, standardize_restore] using p.left.property)
  · exact (avoid_standardize_iff R).mp (by simpa only [R, standardize_restore] using p.right.property)

@[simp] private theorem unrankSplit_rankSplit {n : ℕ} (p : RawSplit n) : unrankSplit (rankSplit p) = p := by
  apply RawSplit.ext
  · exact congrArg Subtype.val (restore_standardize (onOwnLabels p.left (spliceLabels p.perm).1))
  · exact congrArg Subtype.val (restore_standardize (onOwnLabels p.right (spliceLabels p.perm).2.1))

private theorem avoiders_heq {n m : ℕ} (h : n = m) (a : Avoiders n) (b : Avoiders m)
    (hw : a.val.val = b.val.val) : HEq a b := by
  subst m
  exact heq_of_eq (Subtype.ext (Subtype.ext hw))

@[simp] private theorem rankSplit_unrankSplit {n : ℕ} (p : MinSplit n) : rankSplit (unrankSplit p) = p := by
  apply MinSplit.ext
  · exact onLabels_toFinset (restore _ _)
  · exact onLabels_toFinset (restore _ _)
  · apply avoiders_heq (congrArg Finset.card (onLabels_toFinset (restore p.leftLabels p.left.val)))
    change (restore p.leftLabels p.left.val).val.map
      (rank (restore p.leftLabels p.left.val).val.toFinset) = p.left.val.val
    rw [onLabels_toFinset]
    exact congrArg Subtype.val (standardize_restore p.leftLabels p.left.val)
  · apply avoiders_heq (congrArg Finset.card (onLabels_toFinset (restore p.rightLabels p.right.val)))
    change (restore p.rightLabels p.right.val).val.map
      (rank (restore p.rightLabels p.right.val).val.toFinset) = p.right.val.val
    rw [onLabels_toFinset]
    exact congrArg Subtype.val (standardize_restore p.rightLabels p.right.val)

def splitMin {n : ℕ} (w : Avoiders (n + 1)) : MinSplit n := rankSplit (splitRaw w)

def joinMin {n : ℕ} (p : MinSplit n) : Avoiders (n + 1) := joinRaw (unrankSplit p)

@[simp] theorem joinMin_splitMin {n : ℕ} (w : Avoiders (n + 1)) : joinMin (splitMin w) = w := by
  simp [joinMin, splitMin]

@[simp] theorem splitMin_joinMin {n : ℕ} (p : MinSplit n) : splitMin (joinMin p) = p := by
  simp [joinMin, splitMin]

theorem joinMin_word {n : ℕ} (p : MinSplit n) :
    (joinMin p).val.val =
      Splice (restore p.leftLabels p.left.val).val (restore p.rightLabels p.right.val).val := rfl

theorem avoiders_zero_word (w : Avoiders 0) : w.val.val = [] :=
  List.perm_nil.mp w.val.property

theorem restored_labels_gt_one {n : ℕ} (p : MinSplit n) :
    (∀ x ∈ (restore p.leftLabels p.left.val).val, 1 < x) ∧
      (∀ x ∈ (restore p.rightLabels p.right.val).val, 1 < x) :=
  entries_gt_one (unrankSplit p).perm

end D5.S3.Combinatorics.Permutation.LinFu
