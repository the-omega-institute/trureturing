/- GID: D5/S1/Words/DoubleOccurrence/Reduction
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Reduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Deleting a maximal mate pair characterizes recurrence index two. -/

import D5.S1.Words.DoubleOccurrence.Structure
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

namespace DoubleOccurrence
namespace Mate

/-- A position at a given offset inside a half-open interval. -/
def position {len n : ℕ} (start : ℕ) (h : start + len ≤ n) (i : Fin len) : Fin n :=
  ⟨start + i.val, by have := i.isLt; omega⟩

@[simp] theorem position_val {len n : ℕ} (start : ℕ) (h : start + len ≤ n) (i : Fin len) :
    (position start h i).val = start + i.val := rfl

theorem joined_of_sameBlock_step {p : Mate n} {i j : Fin n}
    (h : p.SameBlock i j) (step : i.val + 1 = j.val) : p.Joined i j := by
  obtain ⟨a, b, ha, hb, hj⟩ := (sameBlock_iff_joinAt (mate := p)
    (i := i) (j := j) (by change i.val ≤ j.val; omega)).mp h i.val le_rfl (by omega)
  have ea : a = i := Fin.ext ha
  have eb : b = j := Fin.ext (hb.trans step)
  rwa [← ea, ← eb]

/-- On a run of consecutive joins, the mates follow a single affine progression. -/
theorem affine_of_joined (p : Mate n) {a width : ℕ} (ha : a + (width + 1) ≤ n)
    (hjoin : ∀ i j : Fin (width + 1), i.val + 1 = j.val →
      p.Joined (position a ha i) (position a ha j)) :
    ∃ start : ℕ, ∃ reverse : Bool,
      ∀ i : Fin (width + 1), (p (position a ha i)).val =
        start + (if reverse then width - i.val else i.val) := by
  let f (i : Fin (width + 1)) := p (position a ha i)
  let first : Fin (width + 1) := ⟨0, by omega⟩
  have steps : ∀ i j : Fin (width + 1), i.val + 1 = j.val →
      Adjacent (f i) (f j) := fun i j h => (hjoin i j h).2.1
  by_cases hw : width = 0
  · refine ⟨(f first).val, false, fun i => ?_⟩
    have hi : i = first := Fin.ext (by have := i.isLt; exact Nat.eq_zero_of_le_zero (by omega))
    subst i
    simp [first, f]
  · let second : Fin (width + 1) := ⟨1, by omega⟩
    have firstStep : Adjacent (f first) (f second) := steps first second rfl
    have consistent : ∀ k (hk : k < width),
        (f ⟨k, by omega⟩).val < (f ⟨k + 1, by omega⟩).val ↔
          (f first).val < (f second).val := by
      intro k
      induction k with
      | zero => intro; rfl
      | succ k ih =>
        intro hk
        let i : Fin (width + 1) := ⟨k, by omega⟩
        let j : Fin (width + 1) := ⟨k + 1, by omega⟩
        let l : Fin (width + 1) := ⟨k + 2, by omega⟩
        have ne : position a ha i ≠ position a ha l := by
          intro e
          have := congrArg Fin.val e
          simp [i, l] at this
        exact (joined_no_turn (hjoin i j rfl) (hjoin j l rfl) ne).symm.trans (ih (by omega))
    by_cases hd : (f first).val < (f second).val
    · refine ⟨(f first).val, false, fun i => ?_⟩
      have formula : ∀ k (hk : k ≤ width),
          (f ⟨k, by omega⟩).val = (f first).val + k := by
        intro k
        induction k with
        | zero => intro; simp [first, f]
        | succ k ih =>
          intro hk
          have step := steps ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl
          have inc := (consistent k (by omega)).mpr hd
          have prev := ih (by omega)
          unfold Adjacent at step
          omega
      exact formula i.val (by have := i.isLt; omega)
    · have formula : ∀ k (hk : k ≤ width),
          (f ⟨k, by omega⟩).val + k = (f first).val := by
        intro k
        induction k with
        | zero => intro; simp [first, f]
        | succ k ih =>
          intro hk
          have step := steps ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl
          have agree := consistent k (by omega)
          have dec : ¬ (f ⟨k, by omega⟩).val < (f ⟨k + 1, by omega⟩).val := hd ∘ agree.mp
          have prev := ih (by omega)
          unfold Adjacent at step
          omega
      refine ⟨(f first).val - width, true, fun i => ?_⟩
      have last := formula width le_rfl
      have hi := formula i.val (by have := i.isLt; omega)
      change (f i).val + i.val = (f first).val at hi
      change (f i).val = (f first).val - width + (width - i.val)
      omega

/-- The full interval of a joined component, specified by its two endpoints. -/
theorem exists_block_interval (p : Mate n) (i : Fin n) :
    ∃ a b : Fin n, a ≤ b ∧
      ∀ x : Fin n, p.SameBlock i x ↔ a ≤ x ∧ x ≤ b := by
  classical
  let block := Finset.univ.filter (p.SameBlock i)
  have mem : ∀ x, x ∈ block ↔ p.SameBlock i x := by intro x; simp [block]
  have hn : block.Nonempty := ⟨i, (mem i).mpr (Relation.EqvGen.refl _)⟩
  let a := block.min' hn
  let b := block.max' hn
  have ha := Finset.min'_mem block hn
  have hb := Finset.max'_mem block hn
  have ab : a ≤ b := Finset.min'_le block b hb
  refine ⟨a, b, ab, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact ⟨Finset.min'_le block x ((mem x).mpr hx), Finset.le_max' block x ((mem x).mpr hx)⟩
  · have ia := (mem a).mp ha
    have ib := (mem b).mp hb
    have hab := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ia) ib
    exact Relation.EqvGen.trans _ _ _ ia (sameBlock_convex hab hx.1 hx.2).1

/-- A pattern at two disjoint intervals of the same positive length.
The two starts are in word order. -/
structure Paired (p : Mate n) (a b len : ℕ) : Prop where
  positive : 0 < len
  separated : a + len ≤ b
  bounded : b + len ≤ n
  oriented : (∀ i : Fin len, (p (position a (by omega) i)).val = b + i.val) ∨
    (∀ i : Fin len, (p (position a (by omega) i)).val = b + (len - 1 - i.val))

/-- Both slices of a paired pattern lie inside their corresponding joined components. -/
theorem Paired.sameBlock {p : Mate n} {a b len} (h : p.Paired a b len)
    (i j : Fin len) :
    p.SameBlock (position a (by have := h.separated; have := h.bounded; omega) i)
      (position a (by have := h.separated; have := h.bounded; omega) j) := by
  have ha : a + len ≤ n := h.separated.trans (Nat.le_trans (Nat.le_add_right ..) h.bounded)
  have joins : ∀ k, a ≤ k → k + 1 < a + len → p.JoinAt k := by
    intro k hk hkl
    let l : Fin len := ⟨k - a, by omega⟩
    let r : Fin len := ⟨k + 1 - a, by omega⟩
    refine ⟨position a ha l, position a ha r, by simp [l]; omega,
      by simp [r]; omega, Or.inl (by simp [l, r]; omega), ?_, ?_⟩
    · rcases h.oriented with up | down
      · left
        rw [up l, up r]
        dsimp [l, r]
        omega
      · right
        rw [down l, down r]
        dsimp [l, r]
        omega
    · intro eq
      have equality := congrArg Fin.val eq
      change (p (position a ha l)).val = a + r.val at equality
      have hs := h.separated
      rcases h.oriented with up | down
      · rw [up l] at equality
        dsimp [l, r] at equality
        omega
      · rw [down l] at equality
        dsimp [l, r] at equality
        omega
  let x := position a ha i
  let y := position a ha j
  by_cases order : x ≤ y
  · apply (sameBlock_iff_joinAt order).mpr
    intro k hx hy
    change a + i.val ≤ k at hx
    change k < a + j.val at hy
    have := j.isLt
    exact joins k (by omega) (by omega)
  · have order' : y ≤ x := by change y.val ≤ x.val; change ¬ x.val ≤ y.val at order; omega
    apply Relation.EqvGen.symm
    apply (sameBlock_iff_joinAt order').mpr
    intro k hy hx
    change a + j.val ≤ k at hy
    change k < a + i.val at hx
    have := i.isLt
    exact joins k (by omega) (by omega)

/-- A maximal pair is a paired pattern whose first interval is an entire joined
component. The mate image then makes its second interval entire as well. -/
def MaximalPair (p : Mate n) (a b len : ℕ) : Prop :=
  ∃ h : p.Paired a b len, ∀ x : Fin n,
    p.SameBlock (⟨a, by have := h.separated; have := h.bounded; have := h.positive; omega⟩ : Fin n) x
      ↔ a ≤ x.val ∧ x.val < a + len

theorem Paired.mate_mem_iff {p : Mate n} {a b len} (h : p.Paired a b len) (x : Fin n) :
    (b ≤ (p x).val ∧ (p x).val < b + len) ↔ (a ≤ x.val ∧ x.val < a + len) := by
  have hs := h.separated
  have hb := h.bounded
  have ha : a + len ≤ n := by omega
  constructor
  · intro hx
    let j : Fin len := ⟨(p x).val - b, by omega⟩
    have image_eq (i : Fin len) (hi : (p (position a ha i)).val = b + j.val) :
        x = position a ha i := by
      apply p.involutive.injective
      apply Fin.ext
      rw [hi]
      dsimp [j]
      omega
    rcases h.oriented with inc | dec
    · rw [image_eq j (inc j)]
      simp only [position_val]
      have := j.isLt
      omega
    · let i : Fin len := ⟨len - 1 - j.val, by have := j.isLt; omega⟩
      have heq : (p (position a ha i)).val = b + j.val := by
        rw [dec i]
        dsimp [i]
        have := j.isLt
        omega
      rw [image_eq i heq]
      simp only [position_val]
      have := i.isLt
      omega
  · intro hx
    let i : Fin len := ⟨x.val - a, by omega⟩
    have ex : x = position a ha i := Fin.ext (by simp [i]; omega)
    rw [ex]
    have hi := i.isLt
    rcases h.oriented with inc | dec
    · rw [inc i]
      omega
    · rw [dec i]
      omega

theorem Paired.mate_mem_iff' {p : Mate n} {a b len} (h : p.Paired a b len) (x : Fin n) :
    (a ≤ (p x).val ∧ (p x).val < a + len) ↔ (b ≤ x.val ∧ x.val < b + len) := by
  simpa only [apply_apply] using (h.mate_mem_iff (p x)).symm

/-- A maximal pair contains a given position exactly when its component or its
mate component contains that position. -/
theorem MaximalPair.mem_iff {p : Mate n} {a b len} (h : p.MaximalPair a b len)
    (x : Fin n) :
    ∃ first : Fin n, first.val = a ∧
      ((a ≤ x.val ∧ x.val < a + len) ∨ (b ≤ x.val ∧ x.val < b + len) ↔
        p.SameBlock first x ∨ p.SameBlock (p first) x) := by
  obtain ⟨hp, hc⟩ := h
  refine ⟨⟨a, by have := hp.separated; have := hp.bounded; have := hp.positive; omega⟩, rfl, ?_⟩
  rw [← hc x, ← hp.mate_mem_iff' x, ← hc (p x)]
  let first : Fin n := ⟨a, by have := hp.separated; have := hp.bounded; have := hp.positive; omega⟩
  have equiv : p.SameBlock first (p x) ↔ p.SameBlock (p first) x := by
    simpa only [apply_apply] using
      (sameBlock_mate_iff (mate := p) (i := first) (j := p x)).symm
  change p.SameBlock first x ∨ p.SameBlock first (p x) ↔
    p.SameBlock first x ∨ p.SameBlock (p first) x
  rw [equiv]

/-- If a component lies before its mate component, it is the first interval of
a full paired pattern. -/
theorem exists_maximalPair_of_lt_mate (p : Mate n) (x : Fin n) (hx : x < p x) :
    ∃ a b len, p.MaximalPair a b len ∧ a ≤ x.val ∧ x.val < a + len := by
  obtain ⟨lo, hi, hle, block⟩ := exists_block_interval p x
  let width := hi.val - lo.val
  have startWidth : lo.val + width = hi.val := by
    change lo.val ≤ hi.val at hle
    dsimp [width]
    omega
  have hb : lo.val + (width + 1) ≤ n := by have := hi.isLt; omega
  have in_block (i : Fin (width + 1)) : p.SameBlock x (position lo.val hb i) := by
    apply (block _).mpr
    change lo.val ≤ lo.val + i.val ∧ lo.val + i.val ≤ hi.val
    have := i.isLt
    omega
  have join (i j : Fin (width + 1)) (hs : i.val + 1 = j.val) :
      p.Joined (position lo.val hb i) (position lo.val hb j) := by
    apply joined_of_sameBlock_step (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (in_block i)) (in_block j))
    simp; omega
  obtain ⟨b, rev, formula⟩ := affine_of_joined p hb join
  let last : Fin (width + 1) := ⟨width, by omega⟩
  let first : Fin (width + 1) := ⟨0, by omega⟩
  let i := if rev then last else first
  have low : (p (position lo.val hb i)).val = b := by cases rev <;> simp [formula, i, first, last]
  have up : b + (width + 1) ≤ n := by
    cases rev
    · have h := formula last
      have bound := (p (position lo.val hb last)).isLt
      change (p (position lo.val hb last)).val = b + width at h
      omega
    · have h := formula first
      have bound := (p (position lo.val hb first)).isLt
      change (p (position lo.val hb first)).val = b + (width - 0) at h
      omega
  have sep : lo.val + (width + 1) ≤ b := by
    have side := (sameBlock_same_side (in_block i)).mp hx
    change lo.val + i.val < (p (position lo.val hb i)).val at side
    rw [low] at side
    by_contra h
    have same := (block (p (position lo.val hb i))).mpr (by
      change lo.val ≤ (p (position lo.val hb i)).val ∧ (p (position lo.val hb i)).val ≤ hi.val
      rw [low]
      omega)
    exact p.not_sameBlock_mate _ (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (in_block i)) same)
  have paired : p.Paired lo.val b (width + 1) := by
    refine ⟨by omega, sep, up, ?_⟩
    cases rev
    · exact Or.inl formula
    · right
      intro j
      simpa using formula j
  have lo_in : p.SameBlock x lo := (block lo).mpr ⟨le_rfl, hle⟩
  have class_eq (y : Fin n) : p.SameBlock lo y ↔ p.SameBlock x y :=
    ⟨Relation.EqvGen.trans _ _ _ lo_in,
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ lo_in)⟩
  refine ⟨lo.val, b, width + 1, ⟨paired, fun y => ?_⟩, ?_⟩
  · rw [class_eq, block y]
    change lo.val ≤ y.val ∧ y.val ≤ hi.val ↔ lo.val ≤ y.val ∧ y.val < lo.val + (width + 1)
    omega
  · have h := (block x).mp (Relation.EqvGen.refl _)
    change lo.val ≤ x.val ∧ x.val ≤ hi.val at h
    omega

end Mate

/-- A contiguous sublist specified by a prefix length and a length. -/
def slice (word : List α) (start len : ℕ) : List α := (word.drop start).take len

theorem slice_length (word : List α) {a len : ℕ} (h : a + len ≤ word.length) :
    (slice word a len).length = len := by
  simp [slice, Nat.min_eq_left (show len ≤ word.length - a by omega)]

theorem slice_get (word : List α) {a len : ℕ} (h : a + len ≤ word.length) (i : Fin len) :
    (slice word a len).get ⟨i.val, by rw [slice_length word h]; exact i.isLt⟩ =
      word.get (Mate.position a h i) := by
  simp [List.get_eq_getElem, slice, Mate.position]

/-- Decomposition at two ordered, disjoint slices. -/
theorem split_two (word : List α) {a b len : ℕ} (ha : a + len ≤ b) :
    word = word.take a ++ slice word a len ++ slice word (a + len) (b - (a + len)) ++
      slice word b len ++ word.drop (b + len) := by
  have h₁ : word.take (a + len) = word.take a ++ slice word a len := List.take_add
  have h₂ : word.take b = word.take (a + len) ++ slice word (a + len) (b - (a + len)) := by
    unfold slice
    rw [← List.take_add (l := word) (i := a + len) (j := b - (a + len))]
    congr 1
    omega
  have h₃ : word.take (b + len) = word.take b ++ slice word b len := List.take_add
  calc
    word = word.take (b + len) ++ word.drop (b + len) := (List.take_append_drop _ _).symm
    _ = _ := by rw [h₃, h₂, h₁]

/-- These are exactly the two deleted factors in a list decomposition. -/
theorem slice_append_length (u first rest : List α) :
    slice (u ++ first ++ rest) u.length first.length = first := by
  simp [slice, List.append_assoc]

/-- The mate orientation determines the corresponding two list factors. -/
theorem paired_slice_orientation {word : List α} {p : Mate word.length} (real : p.Realizes word)
    {a b len} (h : p.Paired a b len) :
    slice word b len = slice word a len ∨ slice word b len = (slice word a len).reverse := by
  have ha : a + len ≤ word.length := by have := h.separated; have := h.bounded; omega
  have hb := h.bounded
  have la := slice_length word ha
  have lb := slice_length word hb
  rcases h.oriented with inc | dec
  · left
    apply List.ext_getElem (lb.trans la.symm)
    intro i hi₁ hi₂
    let j : Fin len := ⟨i, by omega⟩
    have hm : p (Mate.position a ha j) = Mate.position b hb j := Fin.ext (inc j)
    have he := (real _ _).mpr (Or.inr hm)
    change word.get (Mate.position a ha j) = word.get (Mate.position b hb j) at he
    rw [← slice_get word ha j, ← slice_get word hb j] at he
    exact he.symm
  · right
    apply List.ext_getElem (by simp [la, lb])
    intro i hi₁ hi₂
    let j : Fin len := ⟨len - 1 - i, by omega⟩
    let k : Fin len := ⟨i, by omega⟩
    have hm : p (Mate.position a ha j) = Mate.position b hb k := by
      apply Fin.ext
      rw [dec j, Mate.position_val]
      dsimp [j, k]
      omega
    have he := (real _ _).mpr (Or.inr hm)
    have ea := slice_get word ha j
    have eb := slice_get word hb k
    rw [List.getElem_reverse]
    change word.get (Mate.position a ha j) = word.get (Mate.position b hb k) at he
    rw [← eb, ← ea] at he
    simp only [List.get_eq_getElem] at he
    dsimp [j, k] at he
    simpa only [la] using he.symm

/-- A positional pattern in a realizing mate is a legal reduction of the word. -/
theorem paired_reduces {word : List α} {p : Mate word.length} (real : p.Realizes word)
    {a b len} (h : p.Paired a b len) :
    Reduces word (word.take a ++ slice word (a + len) (b - (a + len)) ++
      word.drop (b + len)) := by
  have ha : a + len ≤ word.length := by have := h.separated; have := h.bounded; omega
  have hn : slice word a len ≠ [] := by
    apply List.length_pos_iff.mp
    rw [slice_length _ ha]
    exact h.positive
  exact ⟨word.take a, slice word a len, slice word (a + len) (b - (a + len)),
    slice word b len, word.drop (b + len), hn, paired_slice_orientation real h,
    split_two word h.separated, rfl⟩

/-- A reduction factorization gives a positional pair of equal-length intervals. -/
theorem paired_of_factors {word u first v second z : List α} {p : Mate word.length}
    (real : p.Realizes word) (hn : first ≠ [])
    (hs : second = first ∨ second = first.reverse)
    (hw : word = u ++ first ++ v ++ second ++ z) :
    p.Paired u.length (u.length + first.length + v.length) first.length := by
  have hl : second.length = first.length := by rcases hs with rfl | rfl <;> simp
  have total : word.length = u.length + first.length + v.length + second.length + z.length := by
    rw [hw]; simp [Nat.add_assoc]
  have ha : u.length + first.length ≤ word.length := by omega
  have hb : u.length + first.length + v.length + first.length ≤ word.length := by omega
  have leftSlice : slice word u.length first.length = first := by
    rw [hw]
    simpa only [List.append_assoc] using slice_append_length u first (v ++ second ++ z)
  have rightSlice : slice word (u.length + first.length + v.length) first.length = second := by
    calc
      slice word (u.length + first.length + v.length) first.length =
        slice (u ++ first ++ v ++ second ++ z) (u ++ first ++ v).length second.length :=
          by rw [← hw]; simp only [List.length_append, hl]
      _ = second := slice_append_length (u ++ first ++ v) second z
  have leftGet (i : Fin first.length) :
      word.get (Mate.position u.length ha i) = first.get i := by
    have he := slice_get word ha i
    have eq := congrArg (fun xs : List α => xs[i.val]?) leftSlice
    rw [List.getElem?_eq_getElem (by rw [slice_length word ha]; exact i.isLt),
      List.getElem?_eq_getElem i.isLt] at eq
    exact he.symm.trans (Option.some.inj eq)
  have rightGet (i : Fin first.length) :
      word.get (Mate.position (u.length + first.length + v.length) hb i) =
        second.get ⟨i.val, by rw [hl]; exact i.isLt⟩ := by
    have he := slice_get word hb i
    have eq := congrArg (fun xs : List α => xs[i.val]?) rightSlice
    rw [List.getElem?_eq_getElem (by rw [slice_length word hb]; exact i.isLt),
      List.getElem?_eq_getElem (by rw [hl]; exact i.isLt)] at eq
    exact he.symm.trans (Option.some.inj eq)
  have mate_eq (i j : Fin first.length) (h : first.get i =
      second.get ⟨j.val, by rw [hl]; exact j.isLt⟩) :
      p (Mate.position u.length ha i) = Mate.position (u.length + first.length + v.length) hb j := by
    have eqword : word.get (Mate.position u.length ha i) =
        word.get (Mate.position (u.length + first.length + v.length) hb j) := by
      rw [leftGet, rightGet]; exact h
    refine ((real _ _).mp eqword).resolve_left ?_
    intro e
    have eq := congrArg Fin.val e
    simp only [Mate.position_val] at eq
    have := i.isLt
    omega
  refine ⟨List.length_pos_iff.mpr hn, by omega, hb, ?_⟩
  rcases hs with eq | eq
  · left
    intro i
    have h : first.get i = second.get ⟨i.val, by rw [hl]; exact i.isLt⟩ := by
      simp [eq]
    exact congrArg Fin.val (mate_eq i i h)
  · right
    intro i
    let j : Fin first.length := ⟨first.length - 1 - i.val, by have := i.isLt; omega⟩
    have h : first.get i = second.get ⟨j.val, by rw [hl]; exact j.isLt⟩ := by
      simp only [List.get_eq_getElem, eq, List.getElem_reverse]
      dsimp [j]
      congr 1
      have := i.isLt
      omega
    exact congrArg Fin.val (mate_eq i j h)

/-- The pair containing any legal slice extends it on both sides in the original word. -/
theorem Mate.Paired.contained_in_maximalPair {p : Mate n} {a b len} (h : p.Paired a b len) :
    ∃ A B L, p.MaximalPair A B L ∧ A ≤ a ∧ a + len ≤ A + L ∧
      B ≤ b ∧ b + len ≤ B + L := by
  have hs := h.separated
  have hb := h.bounded
  have hl := h.positive
  have ha : a + len ≤ n := by omega
  let x : Fin n := ⟨a, by omega⟩
  have hx : x < p x := by
    have eq : x = position a ha ⟨0, hl⟩ := Fin.ext (by simp [x])
    have mem := (h.mate_mem_iff x).mpr (by dsimp [x]; omega)
    change a < (p x).val
    omega
  obtain ⟨A, B, L, H, hx⟩ := p.exists_maximalPair_of_lt_mate x hx
  obtain ⟨H, Hclass⟩ := H
  have ax := (Hclass x).mpr hx
  have left_all (y : Fin n) (hy : a ≤ y.val ∧ y.val < a + len) :
      A ≤ y.val ∧ y.val < A + L := by
    let j : Fin len := ⟨y.val - a, by omega⟩
    have ey : y = position a ha j := Fin.ext (by simp [j]; omega)
    have xy : p.SameBlock x y := by
      rw [show x = position a ha ⟨0, hl⟩ from Fin.ext (by simp [x]), ey]
      exact h.sameBlock _ _
    exact (Hclass y).mp (Relation.EqvGen.trans _ _ _ ax xy)
  have right_all (y : Fin n) (hy : b ≤ y.val ∧ y.val < b + len) :
      B ≤ y.val ∧ y.val < B + L := by
    have := (H.mate_mem_iff (p y)).mpr (left_all (p y) ((h.mate_mem_iff' y).mpr hy))
    simpa only [apply_apply] using this
  have l₁ := left_all x (by dsimp [x]; omega)
  have l₂ := left_all ⟨a + len - 1, by omega⟩ (by dsimp; omega)
  have r₁ := right_all ⟨b, by omega⟩ (by dsimp; omega)
  have r₂ := right_all ⟨b + len - 1, by omega⟩ (by dsimp; omega)
  dsimp [x] at l₁ l₂ r₁ r₂
  exact ⟨A, B, L, ⟨H, Hclass⟩, by omega, by omega, by omega, by omega⟩

/-- The positions removed by a pair are precisely the positions of the letters
in its first factor. -/
theorem paired_mem_first_iff {word : List α} {p : Mate word.length} (real : p.Realizes word)
    {a b len} (h : p.Paired a b len) (x : Fin word.length) :
    word.get x ∈ slice word a len ↔
      (a ≤ x.val ∧ x.val < a + len) ∨ (b ≤ x.val ∧ x.val < b + len) := by
  have ha : a + len ≤ word.length := by have := h.separated; have := h.bounded; omega
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, eq⟩
    let j : Fin len := ⟨i, by rwa [slice_length _ ha] at hi⟩
    have get := slice_get word ha j
    have same : word.get (Mate.position a ha j) = word.get x := get.symm.trans eq
    rcases (real (Mate.position a ha j) x).mp same with ex | ex
    · left
      rw [← ex]
      simp only [Mate.position_val]
      have := j.isLt
      omega
    · right
      rw [← ex, h.mate_mem_iff]
      simp only [Mate.position_val]
      have := j.isLt
      omega
  · intro hm
    have hx : ∃ y : Fin word.length, (a ≤ y.val ∧ y.val < a + len) ∧ word.get y = word.get x := by
      rcases hm with hl | hr
      · exact ⟨x, hl, rfl⟩
      · exact ⟨p x, (h.mate_mem_iff' x).mpr hr,
          (real _ _).mpr (Or.inr (Mate.apply_apply p x))⟩
    obtain ⟨y, hy, eq⟩ := hx
    let i : Fin len := ⟨y.val - a, by omega⟩
    have ey : y = Mate.position a ha i := Fin.ext (by simp [i]; omega)
    refine ⟨i.val, by rw [slice_length _ ha]; exact i.isLt, ?_⟩
    exact (slice_get word ha i).trans (ey ▸ eq)

theorem word_eq_filter_remainder_of_factors {word u first v second z : List α}
    [DecidableEq α] {p : Mate word.length} (real : p.Realizes word) (hn : first ≠ [])
    (hs : second = first ∨ second = first.reverse)
    (hw : word = u ++ first ++ v ++ second ++ z) :
    word.filter (fun x => decide (x ∉ first)) = u ++ v ++ z := by
  have pat := paired_of_factors real hn hs hw
  have hslen : second.length = first.length := by rcases hs with eq | eq <;> simp [eq]
  have total : word.length = u.length + first.length + v.length + second.length + z.length := by
    rw [hw]; simp [Nat.add_assoc]
  have firstSlice : slice word u.length first.length = first := by
    rw [hw]
    simpa only [List.append_assoc] using slice_append_length u first (v ++ second ++ z)
  have absent (x : Fin word.length)
      (hx : ¬ (u.length ≤ x.val ∧ x.val < u.length + first.length))
      (hy : ¬ (u.length + first.length + v.length ≤ x.val ∧
        x.val < u.length + first.length + v.length + first.length)) :
      word.get x ∉ first := by
    rw [← firstSlice, paired_mem_first_iff real pat]
    exact fun h => h.elim hx hy
  have nth (pre part post : List α) (eq : word = pre ++ part ++ post)
      (i : ℕ) (hi : i < part.length) :
      word.get ⟨pre.length + i, by rw [eq]; simp only [List.length_append]; omega⟩ = part[i] := by
    have pos : pre.length + i < (pre ++ part ++ post).length := by
      simp only [List.length_append]; omega
    have hl : pre.length + i < (pre ++ part).length := by simp; omega
    have get : (pre ++ part ++ post)[pre.length + i] = part[i] := by
      rw [List.getElem_append_left hl]
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
    have same := congrArg (fun xs : List α => xs[pre.length + i]?) eq
    rw [List.getElem?_eq_getElem (by rw [eq]; exact pos), List.getElem?_eq_getElem pos] at same
    exact (Option.some.inj same).trans get
  have fu : u.filter (fun x => decide (x ∉ first)) = u := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have get := nth [] u (first ++ v ++ second ++ z) (by simpa [List.append_assoc] using hw) i hi
    have h := absent ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    simpa [← get] using h
  have fv : v.filter (fun x => decide (x ∉ first)) = v := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have get := nth (u ++ first) v (second ++ z) (by simpa [List.append_assoc] using hw) i hi
    simp only [List.length_append] at get
    have h := absent ⟨u.length + first.length + i, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    simpa [← get] using h
  have fz : z.filter (fun x => decide (x ∉ first)) = z := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have get := nth (u ++ first ++ v ++ second) z [] (by simpa using hw) i hi
    simp only [List.length_append] at get
    have h := absent ⟨u.length + first.length + v.length + second.length + i, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
    simpa [← get] using h
  have ff : first.filter (fun x => decide (x ∉ first)) = [] := by simp
  have fs : second.filter (fun x => decide (x ∉ first)) = [] := by
    rcases hs with eq | eq <;> simp [eq, List.filter_reverse]
  conv_lhs => rw [hw]
  simp only [List.filter_append, fu, fv, fz, ff, fs, List.append_nil]

/-- Full paired deletion is filtering by the letters of the first full interval. -/
theorem paired_filter {word : List α} [DecidableEq α] {p : Mate word.length} (real : p.Realizes word)
    {a b len} (h : p.Paired a b len) :
    word.filter (fun x => decide (x ∉ slice word a len)) =
      word.take a ++ slice word (a + len) (b - (a + len)) ++ word.drop (b + len) := by
  have ha : a + len ≤ word.length := by have := h.separated; have := h.bounded; omega
  have eq := split_two word h.separated
  have hn : slice word a len ≠ [] := by
    apply List.length_pos_iff.mp
    rw [slice_length _ ha]
    exact h.positive
  exact word_eq_filter_remainder_of_factors real hn (paired_slice_orientation real h) eq

/-- Index two is equivalent to the existence of a full paired deletion to a
nonempty whole pattern, provided the original word cannot be reduced to empty
in one step. -/
theorem indexTwo_iff_maximal_pair {word : List α} [DecidableEq α]
    {p : Mate word.length} (real : p.Realizes word) :
    IndexTwo word ↔ ¬ Reduces word [] ∧ ∃ a b len, p.MaximalPair a b len ∧
      Reduces (word.filter (fun x => decide (x ∉ slice word a len))) [] := by
  constructor
  · intro idx
    obtain ⟨remainder, ⟨u, first, v, second, z, hn, hs, hw, hr⟩, hsecond⟩ := idx.2
    have pat := paired_of_factors real hn hs hw
    obtain ⟨a, b, len, hp, hla, hra, -, -⟩ := pat.contained_in_maximalPair
    refine ⟨idx.1, a, b, len, hp, ?_⟩
    have oldfilter := word_eq_filter_remainder_of_factors real hn hs hw
    have newfilter := paired_filter real hp.1
    apply enlarged_first_step idx hsecond (fun x => decide (x ∉ slice word a len)) (newfilter.symm ▸ paired_reduces real hp.1)
    rw [hr, ← oldfilter, List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases keep : x ∉ slice word a len
    · have memImp (hm : x ∈ first) : x ∈ slice word a len := by
        obtain ⟨i, hi, get⟩ := List.mem_iff_getElem.mp hm
        have total : word.length = u.length + first.length + v.length + second.length + z.length := by
          rw [hw]; simp [Nat.add_assoc]
        have bound : u.length + first.length ≤ word.length := by omega
        have firstSlice : slice word u.length first.length = first := by
          rw [hw]
          simpa only [List.append_assoc] using slice_append_length u first (v ++ second ++ z)
        let k : Fin word.length := ⟨u.length + i, by omega⟩
        have kget : word.get k = x := by
          have eq := congrArg (fun xs : List α => xs[i]?) firstSlice
          rw [List.getElem?_eq_getElem (by rw [slice_length _ bound]; exact hi),
            List.getElem?_eq_getElem hi] at eq
          exact (slice_get word bound ⟨i, hi⟩).symm.trans ((Option.some.inj eq).trans get)
        rw [← kget, paired_mem_first_iff real hp.1]
        exact Or.inl (by dsimp [k]; omega)
      simp [keep, show x ∉ first from fun hm => keep (memImp hm)]
    · simp [keep]
  · rintro ⟨hn, a, b, len, hp, hrest⟩
    exact ⟨hn, _, (paired_filter real hp.1).symm ▸ paired_reduces real hp.1, hrest⟩

end DoubleOccurrence
