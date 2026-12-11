/- GID: D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Rotate]
   utility: none
   digest: Boolean chord splitting restores the exact native cycle endpoint. -/

import D5.S3.Combinatorics.Transportation.SupportedBooleanCycles

/-! A rectangle move uses the native Boolean cycle operation with its own endpoint
as local target. Intermediate chord cells need not agree with a later target.
The two possible chord bits select opposite orders of the two smaller flips. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.BinaryFiberSwitches

open Transportation.SupportedBooleanCycles
universe u v
variable {U : Type u} {V : Type v}
noncomputable section

/-- Every red and blue cycle cell is allowed. -/
def CycleAllowed (E : U → V → Prop) (w : Cycle U V) : Prop :=
  ∀ i, E (w.row i) (w.col i) ∧ E (w.row i) (w.col (finRotate w.k i))

/-- The actual Boolean checkerboard along a native simple cycle. -/
def Alternating (w : Cycle U V) (M : Table U V) (p : Bool) : Prop :=
  ∀ i, M (w.row i) (w.col i) = p ∧
    M (w.row i) (w.col (finRotate w.k i)) = !p

/-- A strict four-cell switch, with no conformity requirement to a later target. -/
def RectangleStep (E : U → V → Prop) (M N : Table U V) : Prop :=
  LegalStep E N M N 2

/-- Finite rectangle reachability, recording support and every individual margin
at each step. Reflexivity permits equal endpoints and empty carriers. -/
def RectangleReach [Fintype U] [Fintype V] (E : U → V → Prop) : Table U V → Table U V → Prop :=
  Relation.ReflTransGen (fun M N => RectangleStep E M N ∧
    Supported E M ∧ Supported E N ∧ SameMargins N M)

private theorem red_mem (w : Cycle U V) (i : Fin w.k) :
    (w.row i, w.col i) ∈ red w := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem blue_mem (w : Cycle U V) (i : Fin w.k) :
    (w.row i, w.col (finRotate w.k i)) ∈ blue w := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem alternating_red {w : Cycle U V} {M : Table U V} {p : Bool}
    (h : Alternating w M p) {x : U × V} (hx : x ∈ red w) : M x.1 x.2 = p := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (h i).1

private theorem alternating_blue {w : Cycle U V} {M : Table U V} {p : Bool}
    (h : Alternating w M p) {x : U × V} (hx : x ∈ blue w) : M x.1 x.2 = !p := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (h i).2

private theorem flip_twice (w : Cycle U V) (M : Table U V) :
    flip w (flip w M) = M := by
  classical
  funext a b
  by_cases h : (a,b) ∈ cells w <;> simp [Transportation.SupportedBooleanCycles.flip, h]

private theorem flip_alternating {w : Cycle U V} {M : Table U V} {p : Bool}
    (h : Alternating w M p) : Alternating w (flip w M) (!p) := by
  classical
  intro i
  have hr := red_mem w i
  have hb := blue_mem w i
  simp only [Transportation.SupportedBooleanCycles.flip, cells, Finset.mem_union,
    hr, hb, true_or, or_true, ↓reduceIte, (h i).1, (h i).2, Bool.not_not, and_self]

private theorem flip_supported {E : U → V → Prop} {w : Cycle U V} {M : Table U V}
    (ha : CycleAllowed E w) (hs : Supported E M) : Supported E (flip w M) := by
  classical
  intro a b ht
  by_cases hc : (a,b) ∈ cells w
  · rcases Finset.mem_union.mp hc with h | h
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      cases he
      exact (ha i).1
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      cases he
      exact (ha i).2
  · apply hs a b
    simpa only [Transportation.SupportedBooleanCycles.flip, hc, ↓reduceIte] using ht

private theorem alternating_margins [Fintype U] [Fintype V]
    {w : Cycle U V} {M : Table U V} {p : Bool}
    (hp : Alternating w M p) : SameMargins (flip w M) M := by
  cases p with
  | true =>
    apply flip_margins w M (fun a b => !(M a b))
    intro i
    exact ⟨(hp i).1, by simp [(hp i).1], (hp i).2,
      by simp only [(hp i).2, Bool.not_true, Bool.not_false]⟩
  | false =>
    have hn := flip_alternating hp
    have hm := flip_margins w (flip w M) M (by
      intro i
      have hr := (hp i).1
      have hb := (hp i).2
      have hnr := (hn i).1
      have hnb := (hn i).2
      exact ⟨hnr, hr, hnb, hb⟩)
    rw [flip_twice] at hm
    exact ⟨fun a => (hm.1 a).symm, fun b => (hm.2 b).symm⟩

private theorem rectangle_flip [Fintype U] [Fintype V] {E : U → V → Prop} {w : Cycle U V}
    {M : Table U V} {p : Bool} (hk : w.k = 2) (ha : CycleAllowed E w)
    (hp : Alternating w M p) (hs : Supported E M) : RectangleReach E M (flip w M) := by
  have hn := flip_alternating hp
  apply Relation.ReflTransGen.single
  refine ⟨⟨w, hk, p, ha, ?_, rfl⟩, hs, flip_supported ha hs, alternating_margins hp⟩
  intro i
  exact ⟨(hp i).1, (hn i).1, (hp i).2, by simpa using (hn i).2⟩

/-- The two subcycles of a chord cut. The shared cell is red on the left and
blue on the right; every other edge retains its original color. -/
structure ChordCut (w L R : Cycle U V) (e : U × V) : Prop where
  left_chord : e ∈ red L
  right_chord : e ∈ blue R
  left_red : ∀ x ∈ red L, x = e ∨ x ∈ red w
  left_blue : blue L ⊆ blue w
  right_red : red R ⊆ red w
  right_blue : ∀ x ∈ blue R, x = e ∨ x ∈ blue w
  shared : ∀ x, (x ∈ cells L ∧ x ∈ cells R) ↔ x = e
  cover : ∀ x, x ∈ cells w ↔
    (x ∈ cells L ∧ x ≠ e) ∨ (x ∈ cells R ∧ x ≠ e)

private theorem cut_flip_commute {w L R : Cycle U V} {e : U × V}
    (h : ChordCut w L R e) (M : Table U V) :
    flip R (flip L M) = flip w M ∧ flip L (flip R M) = flip w M := by
  classical
  constructor <;> funext a b <;>
    have hx := h.shared (a,b) <;> have hc := h.cover (a,b) <;>
    by_cases hl : (a,b) ∈ cells L <;> by_cases hr : (a,b) ∈ cells R <;>
    by_cases he : (a,b) = e <;>
    simp_all [Transportation.SupportedBooleanCycles.flip]

private theorem cut_left_ready {w L R : Cycle U V} {e : U × V}
    {M : Table U V} {p : Bool} (h : ChordCut w L R e) (hp : Alternating w M p)
    (he : M e.1 e.2 = p) : Alternating L M p := by
  intro i
  constructor
  · rcases h.left_red _ (red_mem L i) with hx | hx
    · exact (congrArg (fun x : U × V => M x.1 x.2) hx).trans he
    · exact alternating_red hp hx
  · exact alternating_blue hp (h.left_blue (blue_mem L i))

private theorem cut_right_ready {w L R : Cycle U V} {e : U × V}
    {M : Table U V} {p : Bool} (h : ChordCut w L R e) (hp : Alternating w M p)
    (he : M e.1 e.2 = !p) : Alternating R M p := by
  intro i
  constructor
  · exact alternating_red hp (h.right_red (red_mem R i))
  · rcases h.right_blue _ (blue_mem R i) with hx | hx
    · exact (congrArg (fun x : U × V => M x.1 x.2) hx).trans he
    · exact alternating_blue hp hx

private theorem cut_right_after_left {w L R : Cycle U V} {e : U × V}
    {M : Table U V} {p : Bool} (h : ChordCut w L R e) (hp : Alternating w M p)
    (he : M e.1 e.2 = p) : Alternating R (flip L M) p := by
  classical
  intro i
  constructor
  · have hx := red_mem R i
    have hxw := h.right_red hx
    have hn : (R.row i, R.col i) ≠ e := by
      intro hh
      have hc := h.cover e
      have : e ∉ cells w := by simpa only [ne_eq, not_true_eq_false,
        and_false, or_self, iff_false] using hc
      exact this (hh ▸ Finset.mem_union_left _ hxw)
    have hnl : (R.row i, R.col i) ∉ cells L := by
      intro hl
      exact hn ((h.shared _).mp ⟨hl, Finset.mem_union_left _ hx⟩)
    simpa only [Transportation.SupportedBooleanCycles.flip, hnl, ↓reduceIte] using
      alternating_red hp hxw
  · have hx := blue_mem R i
    by_cases hh : (R.row i, R.col (finRotate R.k i)) = e
    · have hl : (R.row i, R.col (finRotate R.k i)) ∈ cells L :=
        hh.symm ▸ Finset.mem_union_left _ h.left_chord
      have hb : M (R.row i) (R.col (finRotate R.k i)) = p := by
        simpa only [← hh] using he
      simp only [Transportation.SupportedBooleanCycles.flip, hl, ↓reduceIte, hb]
    · have hnl : (R.row i, R.col (finRotate R.k i)) ∉ cells L := by
        intro hl
        exact hh ((h.shared _).mp ⟨hl, Finset.mem_union_right _ hx⟩)
      have hxw := (h.right_blue _ hx).resolve_left hh
      simpa only [Transportation.SupportedBooleanCycles.flip, hnl, ↓reduceIte] using
        alternating_blue hp hxw

private theorem cut_left_after_right {w L R : Cycle U V} {e : U × V}
    {M : Table U V} {p : Bool} (h : ChordCut w L R e) (hp : Alternating w M p)
    (he : M e.1 e.2 = !p) : Alternating L (flip R M) p := by
  classical
  intro i
  constructor
  · have hx := red_mem L i
    by_cases hh : (L.row i, L.col i) = e
    · have hr : (L.row i, L.col i) ∈ cells R :=
        hh.symm ▸ Finset.mem_union_right _ h.right_chord
      have hb : M (L.row i) (L.col i) = !p := by simpa only [← hh] using he
      simp only [Transportation.SupportedBooleanCycles.flip, hr, ↓reduceIte, hb, Bool.not_not]
    · have hnr : (L.row i, L.col i) ∉ cells R := by
        intro hr
        exact hh ((h.shared _).mp ⟨Finset.mem_union_left _ hx, hr⟩)
      simpa only [Transportation.SupportedBooleanCycles.flip, hnr, ↓reduceIte] using
        alternating_red hp ((h.left_red _ hx).resolve_left hh)
  · have hx := blue_mem L i
    have hxw := h.left_blue hx
    have hn : (L.row i, L.col (finRotate L.k i)) ≠ e := by
      intro hh
      have hc := h.cover e
      have : e ∉ cells w := by simpa only [ne_eq, not_true_eq_false,
        and_false, or_self, iff_false] using hc
      exact this (hh ▸ Finset.mem_union_right _ hxw)
    have hnr : (L.row i, L.col (finRotate L.k i)) ∉ cells R := by
      intro hr
      exact hn ((h.shared _).mp ⟨Finset.mem_union_right _ hx, hr⟩)
    simpa only [Transportation.SupportedBooleanCycles.flip, hnr, ↓reduceIte] using
      alternating_blue hp hxw

/-- A chord cut is binary safe in one of the two orders. The shared chord is
restored, and the composed endpoint is exactly the original native cycle flip. -/
theorem binary_safe_chord_split {w L R : Cycle U V} {e : U × V}
    {M : Table U V} {p : Bool} (h : ChordCut w L R e) (hp : Alternating w M p) :
    (Alternating L M p ∧ Alternating R (flip L M) p ∧
      flip R (flip L M) = flip w M) ∨
    (Alternating R M p ∧ Alternating L (flip R M) p ∧
      flip L (flip R M) = flip w M) := by
  by_cases he : M e.1 e.2 = p
  · exact Or.inl ⟨cut_left_ready h hp he, cut_right_after_left h hp he,
      (cut_flip_commute h M).1⟩
  · have he' : M e.1 e.2 = !p := by cases hM : M e.1 e.2 <;> cases p <;> simp_all
    exact Or.inr ⟨cut_right_ready h hp he', cut_left_after_right h hp he',
      (cut_flip_commute h M).2⟩

private theorem rotate_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [coe_finRotate]
  split_ifs <;> simp_all only [Fin.ext_iff, Fin.val_last] <;> omega

private def lowerIndex {n : ℕ} (d : Fin n) (i : Fin d.val) : Fin n :=
  ⟨i.val, lt_trans i.isLt d.isLt⟩

private def upperIndex {n : ℕ} (d : Fin n) (i : Fin (n - d.val + 1)) : Fin n :=
  if hi : i.val = 0 then ⟨0, by have := d.isLt; omega⟩
  else ⟨d.val + i.val - 1, by have := d.isLt; have := i.isLt; omega⟩

private theorem upperIndex_injective {n : ℕ} (d : Fin n) (hd : 2 ≤ d.val) :
    Function.Injective (upperIndex d) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  dsimp [upperIndex] at hh
  split_ifs at hh <;> dsimp at hh <;> omega

private def initialLeft (w : Cycle U V) (d : Fin w.k) (hd : 2 ≤ d.val) : Cycle U V where
  k := d.val
  minimum := hd
  row i := w.row (lowerIndex d i)
  col i := w.col (if i.val = 0 then d else lowerIndex d i)
  row_injective := by
    intro i j h
    have hh := w.row_injective h
    have hv := congrArg (fun x : Fin w.k => x.val) hh
    exact Fin.ext hv
  col_injective := by
    intro i j h
    have hh := congrArg Fin.val (w.col_injective h)
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    split_ifs at hh <;> simp only [lowerIndex, Fin.val_mk] at hh <;> omega

private def initialRight (w : Cycle U V) (d : Fin w.k) (hd : 2 ≤ d.val) : Cycle U V where
  k := w.k - d.val + 1
  minimum := by have := d.isLt; omega
  row i := w.row (upperIndex d i)
  col i := w.col (upperIndex d i)
  row_injective := w.row_injective.comp (upperIndex_injective d hd)
  col_injective := w.col_injective.comp (upperIndex_injective d hd)

private theorem left_blue_eq (w : Cycle U V) (d : Fin w.k) (hd : 2 ≤ d.val)
    (i : Fin d.val) :
    (initialLeft w d hd).col (finRotate d.val i) =
      w.col (finRotate w.k (lowerIndex d i)) := by
  apply congrArg w.col
  apply Fin.ext
  have hri := rotate_val (by omega : 0 < d.val) i
  have hrk : (finRotate w.k (lowerIndex d i)).val = i.val + 1 := by
    have hh := rotate_val (by have := w.minimum; omega : 0 < w.k) (lowerIndex d i)
    have hn : (lowerIndex d i).val + 1 < w.k := by
      change i.val + 1 < w.k
      have := i.isLt
      have := d.isLt
      omega
    have hh' : (finRotate w.k (lowerIndex d i)).val = (lowerIndex d i).val + 1 := by
      simpa only [hn, ↓reduceIte] using hh
    exact hh'.trans rfl
  change (if (finRotate d.val i).val = 0 then d else
    lowerIndex d (finRotate d.val i)).val = _
  have hi := i.isLt
  have hdk := d.isLt
  rw [hrk]
  by_cases hnext : i.val + 1 < d.val
  · have hr : (finRotate d.val i).val = i.val + 1 := by
      simpa only [hnext, ↓reduceIte] using hri
    have hn : (finRotate d.val i).val ≠ 0 := by omega
    simpa only [hn, ↓reduceIte, lowerIndex, Fin.val_mk] using hr
  · have hr : (finRotate d.val i).val = 0 := by
      simpa only [hnext, ↓reduceIte] using hri
    simp only [hr, ↓reduceIte]
    omega

private theorem right_blue_eq (w : Cycle U V) (d : Fin w.k) (hd : 2 ≤ d.val)
    (i : Fin (w.k - d.val + 1)) :
    (initialRight w d hd).col (finRotate (w.k - d.val + 1) i) =
      if i.val = 0 then w.col d else w.col (finRotate w.k (upperIndex d i)) := by
  change w.col (upperIndex d (finRotate (w.k - d.val + 1) i)) = _
  have hri := rotate_val (by have := d.isLt; omega : 0 < w.k - d.val + 1) i
  have hrk := rotate_val (by have := w.minimum; omega : 0 < w.k) (upperIndex d i)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    congr 1
    apply Fin.ext
    have hir : (finRotate (w.k - d.val + 1) i).val = 1 := by
      have := d.isLt
      split_ifs at hri <;> omega
    simp only [upperIndex, hir, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte, Fin.val_mk]
    omega
  · simp only [hi, ↓reduceIte]
    congr 1
    apply Fin.ext
    simp only [upperIndex, hi, ↓reduceDIte, ↓reduceIte, Fin.val_mk] at hrk
    have hib := i.isLt
    have hdk := d.isLt
    dsimp [upperIndex]
    split_ifs <;> dsimp <;> split_ifs at hri hrk <;> omega

private theorem initial_chord_off (w : Cycle U V) (d : Fin w.k) (hd : 2 ≤ d.val) :
    (w.row ⟨0, by have := w.minimum; omega⟩, w.col d) ∉ cells w := by
  classical
  let z : Fin w.k := ⟨0, by have := w.minimum; omega⟩
  change (w.row z, w.col d) ∉ cells w
  simp only [cells, Finset.mem_union, mem_red_row, mem_blue_row, not_or]
  constructor
  · intro h
    have hh := congrArg Fin.val (w.col_injective h)
    dsimp [z] at hh
    omega
  · intro h
    have hh := congrArg Fin.val (w.col_injective h)
    have hr := rotate_val (by have := w.minimum; omega : 0 < w.k) z
    dsimp [z] at hh hr
    split_ifs at hr <;> omega

private theorem cell_row (w : Cycle U V) {x : U × V} (hx : x ∈ cells w) :
    ∃ i, x.1 = w.row i := by
  classical
  rcases Finset.mem_union.mp hx with hx | hx <;>
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx <;>
    exact ⟨i, (congrArg Prod.fst hi).symm⟩

private theorem initial_cut (w : Cycle U V) (d : Fin w.k) (hd : 2 ≤ d.val) :
    ChordCut w (initialLeft w d hd) (initialRight w d hd)
      (w.row ⟨0, by have := w.minimum; omega⟩, w.col d) := by
  classical
  let L := initialLeft w d hd
  let R := initialRight w d hd
  let z : Fin w.k := ⟨0, by have := w.minimum; omega⟩
  let lz : Fin d.val := ⟨0, by omega⟩
  let rz : Fin (w.k - d.val + 1) := ⟨0, by have := d.isLt; omega⟩
  let e : U × V := (w.row z, w.col d)
  have hlc : e ∈ red L := by
    simpa only [L, initialLeft, lz, lowerIndex, e, z, ↓reduceIte] using red_mem L lz
  have hrc : e ∈ blue R := by
    have hh := blue_mem R rz
    change ((initialRight w d hd).row rz,
      (initialRight w d hd).col (finRotate (w.k - d.val + 1) rz)) ∈ blue R at hh
    rw [right_blue_eq w d hd rz] at hh
    simpa [R, initialRight, rz, upperIndex, e, z] using hh
  have hlr : ∀ x ∈ red L, x = e ∨ x ∈ red w := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hi : i.val = 0
    · left
      apply Prod.ext
      · apply congrArg w.row
        apply Fin.ext
        exact hi
      · simp [L, initialLeft, hi, e]
    · right
      simpa [L, initialLeft, hi] using red_mem w (lowerIndex d i)
  have hlb : blue L ⊆ blue w := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change (w.row (lowerIndex d i), (initialLeft w d hd).col (finRotate d.val i)) ∈ _
    rw [left_blue_eq w d hd i]
    exact blue_mem w (lowerIndex d i)
  have hrr : red R ⊆ red w := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact red_mem w (upperIndex d i)
  have hrb : ∀ x ∈ blue R, x = e ∨ x ∈ blue w := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change (w.row (upperIndex d i),
      (initialRight w d hd).col (finRotate (w.k - d.val + 1) i)) = e ∨
      (w.row (upperIndex d i),
      (initialRight w d hd).col (finRotate (w.k - d.val + 1) i)) ∈ blue w
    rw [right_blue_eq w d hd i]
    by_cases hi : i.val = 0
    · left
      simp [hi, upperIndex, e, z]
    · right
      simpa only [hi, ↓reduceIte] using blue_mem w (upperIndex d i)
  have heoff : e ∉ cells w := initial_chord_off w d hd
  have hshared : ∀ x, (x ∈ cells L ∧ x ∈ cells R) ↔ x = e := by
    rintro ⟨a,b⟩
    constructor
    · rintro ⟨hl,hr⟩
      obtain ⟨i,hi⟩ := cell_row L hl
      obtain ⟨j,hj⟩ := cell_row R hr
      change a = L.row i at hi
      change a = R.row j at hj
      have hib : i.val < d.val := i.isLt
      have hjb : j.val < w.k - d.val + 1 := j.isLt
      have hij := congrArg Fin.val (w.row_injective (hi.symm.trans hj))
      change (lowerIndex d i).val = (upperIndex d j).val at hij
      have hiz : i.val = 0 := by
        dsimp [lowerIndex, upperIndex] at hij
        split_ifs at hij <;> dsimp at hij <;> omega
      have hjz : j.val = 0 := by
        dsimp [lowerIndex, upperIndex] at hij
        split_ifs at hij <;> dsimp at hij <;> omega
      have ha : a = w.row z := by
        rw [hi]
        apply congrArg w.row
        exact Fin.ext hiz
      have hl' : (L.row lz,b) ∈ cells L := by simpa [ha, L, initialLeft, lowerIndex, lz, z] using hl
      have hr' : (R.row rz,b) ∈ cells R := by
        simpa [ha, R, initialRight, upperIndex, rz, z] using hr
      have hl'' : b = L.col lz ∨ b = L.col (finRotate L.k lz) :=
        (Finset.mem_union.mp hl').imp (mem_red_row L lz b).mp (mem_blue_row L lz b).mp
      have hr'' : b = R.col rz ∨ b = R.col (finRotate R.k rz) :=
        (Finset.mem_union.mp hr').imp (mem_red_row R rz b).mp (mem_blue_row R rz b).mp
      change b = (initialLeft w d hd).col lz ∨
        b = (initialLeft w d hd).col (finRotate d.val lz) at hl''
      change b = (initialRight w d hd).col rz ∨
        b = (initialRight w d hd).col (finRotate (w.k - d.val + 1) rz) at hr''
      rw [left_blue_eq w d hd lz] at hl''
      rw [right_blue_eq w d hd rz] at hr''
      have hleft : b = w.col d ∨ b = w.col (finRotate w.k z) := by
        simpa [L, initialLeft, lz, lowerIndex, z] using hl''
      have hright : b = w.col z ∨ b = w.col d := by
        simpa [R, initialRight, rz, upperIndex, z] using hr''
      have hb : b = w.col d := by
        rcases hleft with hb | hb
        · exact hb
        · rcases hright with hc | hc
          · have hh := congrArg Fin.val (w.col_injective (hb.symm.trans hc))
            have hn := rotate_val (by have := w.minimum; omega : 0 < w.k) z
            dsimp [z] at hh hn
            split_ifs at hn <;> have := w.minimum <;> omega
          · exact hc
      exact Prod.ext ha hb
    · intro he
      rw [he]
      exact ⟨Finset.mem_union_left _ hlc, Finset.mem_union_right _ hrc⟩
  refine ⟨hlc, hrc, hlr, hlb, hrr, hrb, hshared, ?_⟩
  intro x
  constructor
  · intro hx
    have hxe : x ≠ e := by rintro rfl; exact heoff hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases hi : i.val = 0
      · right
        refine ⟨?_, hxe⟩
        have hi' : i = z := Fin.ext hi
        simpa [cells, R, initialRight, upperIndex, rz, hi', z] using
          Finset.mem_union_left (blue R) (red_mem R rz)
      · by_cases hid : i.val < d.val
        · left
          let j : Fin d.val := ⟨i.val,hid⟩
          have hj : j.val ≠ 0 := hi
          refine ⟨?_,hxe⟩
          simpa [cells, L, initialLeft, j, lowerIndex, hj] using
            Finset.mem_union_left (blue L) (red_mem L j)
        · right
          let j : Fin (w.k - d.val + 1) := ⟨i.val - d.val + 1, by have := i.isLt; omega⟩
          have hj : j.val ≠ 0 := by dsimp [j]; omega
          have hji : upperIndex d j = i := by
            apply Fin.ext
            simp only [upperIndex, hj, ↓reduceIte]
            dsimp [j]
            omega
          refine ⟨?_,hxe⟩
          simpa only [cells, R, initialRight, hji] using
            Finset.mem_union_left (blue R) (red_mem R j)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases hid : i.val < d.val
      · left
        let j : Fin d.val := ⟨i.val,hid⟩
        have hji : lowerIndex d j = i := Fin.ext rfl
        refine ⟨?_,hxe⟩
        have hh := Finset.mem_union_right (red L) (blue_mem L j)
        change ((initialLeft w d hd).row j,
          (initialLeft w d hd).col (finRotate d.val j)) ∈ red L ∪ blue L at hh
        rw [left_blue_eq w d hd j] at hh
        simpa only [cells, L, initialLeft, hji] using hh
      · right
        let j : Fin (w.k - d.val + 1) := ⟨i.val - d.val + 1, by have := i.isLt; omega⟩
        have hj : j.val ≠ 0 := by dsimp [j]; omega
        have hji : upperIndex d j = i := by
          apply Fin.ext
          simp only [upperIndex, hj, ↓reduceIte]
          dsimp [j]
          omega
        refine ⟨?_,hxe⟩
        have hh := Finset.mem_union_right (red R) (blue_mem R j)
        change ((initialRight w d hd).row j,
          (initialRight w d hd).col (finRotate (w.k - d.val + 1) j)) ∈ red R ∪ blue R at hh
        rw [right_blue_eq w d hd j] at hh
        simpa only [cells, R, initialRight, hj, ↓reduceIte, hji] using hh
  · rintro (⟨hx,hne⟩ | ⟨hx,hne⟩)
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ ((hlr x hx).resolve_left hne)
      · exact Finset.mem_union_right _ (hlb hx)
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (hrr hx)
      · exact Finset.mem_union_right _ ((hrb x hx).resolve_left hne)

/-- The support induced by the selected tagged row and column vertices is
exactly the simple cycle: there are no additional cross edges. -/
def InducedCycle (E : U → V → Prop) (w : Cycle U V) : Prop :=
  ∀ i j, E (w.row i) (w.col j) ↔ j = i ∨ j = finRotate w.k i

/-- Absence of long induced cycles in separately injective bipartite coordinates. -/
def ChordalSupport (E : U → V → Prop) : Prop :=
  ∀ w : Cycle U V, 3 ≤ w.k → ¬ InducedCycle E w

private theorem exists_chord {E : U → V → Prop} (hc : ChordalSupport E)
    (w : Cycle U V) (hk : 3 ≤ w.k) (ha : CycleAllowed E w) :
    ∃ i j, E (w.row i) (w.col j) ∧ j ≠ i ∧ j ≠ finRotate w.k i := by
  classical
  by_contra hn
  apply hc w hk
  intro i j
  constructor
  · intro he
    by_cases hji : j = i
    · exact Or.inl hji
    · by_cases hjr : j = finRotate w.k i
      · exact Or.inr hjr
      · exact (hn ⟨i,j,he,hji,hjr⟩).elim
  · intro hj
    rcases hj with hj | hj
    · simpa only [hj] using (ha i).1
    · simpa only [hj] using (ha i).2

private def translateCycle (w : Cycle U V) (a : Fin w.k) : Cycle U V where
  k := w.k
  minimum := w.minimum
  row i := w.row (finCycle a i)
  col i := w.col (finCycle a i)
  row_injective := w.row_injective.comp (finCycle a).injective
  col_injective := w.col_injective.comp (finCycle a).injective

private theorem translated_blue (w : Cycle U V) (a i : Fin w.k) :
    (translateCycle w a).col (finRotate w.k i) =
      w.col (finRotate w.k (finCycle a i)) := by
  haveI := a.neZero
  apply congrArg w.col
  change finCycle a (finRotate w.k i) = finRotate w.k (finCycle a i)
  simp only [finCycle_apply, finRotate_apply]
  exact add_right_comm i 1 a

private theorem translated_cells (w : Cycle U V) (a : Fin w.k) :
    cells (translateCycle w a) = cells w := by
  classical
  have hr : red (translateCycle w a) = red w := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨finCycle a i,Finset.mem_univ _,hi⟩
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨(finCycle a).symm i,Finset.mem_univ _,?_⟩
      simpa only [translateCycle, Equiv.apply_symm_apply] using hi
  have hb : blue (translateCycle w a) = blue w := by
    have hp (i : Fin w.k) :
        ((translateCycle w a).row i,(translateCycle w a).col (finRotate w.k i)) =
          (w.row (finCycle a i),w.col (finRotate w.k (finCycle a i))) :=
      Prod.ext rfl (translated_blue w a i)
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨finCycle a i,Finset.mem_univ _,(hp i).symm.trans hi⟩
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨(finCycle a).symm i,Finset.mem_univ _,?_⟩
      have hh := hp ((finCycle a).symm i)
      simp only [Equiv.apply_symm_apply] at hh
      exact hh.trans hi
  simp only [cells, hr, hb]

private theorem allowed_cell {E : U → V → Prop} {w : Cycle U V}
    (ha : CycleAllowed E w) {x : U × V} (hx : x ∈ cells w) : E x.1 x.2 := by
  classical
  rcases Finset.mem_union.mp hx with hx | hx <;>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  · exact (ha i).1
  · exact (ha i).2

private theorem cut_allowed {E : U → V → Prop} {w L R : Cycle U V} {e : U × V}
    (h : ChordCut w L R e) (ha : CycleAllowed E w) (he : E e.1 e.2) :
    CycleAllowed E L ∧ CycleAllowed E R := by
  classical
  have hl (x : U × V) (hx : x ∈ red L) : E x.1 x.2 := by
    rcases h.left_red x hx with rfl | hw
    · exact he
    · exact allowed_cell ha (Finset.mem_union_left _ hw)
  have hr (x : U × V) (hx : x ∈ blue R) : E x.1 x.2 := by
    rcases h.right_blue x hx with rfl | hw
    · exact he
    · exact allowed_cell ha (Finset.mem_union_right _ hw)
  exact ⟨fun i => ⟨hl _ (red_mem L i),
      allowed_cell ha (Finset.mem_union_right _ (h.left_blue (blue_mem L i)))⟩,
    fun i => ⟨allowed_cell ha (Finset.mem_union_left _ (h.right_red (red_mem R i))),
      hr _ (blue_mem R i)⟩⟩

/-- Every allowed alternating native cycle factors into strict rectangle moves
when the support has no induced cycle of length at least six. -/
theorem cycle_refines [Fintype U] [Fintype V] (E : U → V → Prop)
    (hc : ChordalSupport E) (w : Cycle U V) (M : Table U V) (p : Bool)
    (ha : CycleAllowed E w) (hp : Alternating w M p) (hs : Supported E M) :
    RectangleReach E M (flip w M) := by
  classical
  have all : ∀ n, ∀ (w : Cycle U V), w.k = n → ∀ (M : Table U V) (p : Bool),
      CycleAllowed E w → Alternating w M p → Supported E M →
      RectangleReach E M (flip w M) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw M p ha hp hs
      by_cases hk : w.k = 2
      · exact rectangle_flip hk ha hp hs
      have hk3 : 3 ≤ w.k := by have := w.minimum; omega
      obtain ⟨a,b,he,hba,hbr⟩ := exists_chord hc w hk3 ha
      let t := translateCycle w a
      let z : Fin w.k := ⟨0, by omega⟩
      let d : Fin w.k := (finCycle a).symm b
      have hzero : finCycle a z = a := by
        haveI := a.neZero
        simp [finCycle_apply, z]
      have hdz : d ≠ z := by
        intro h
        have hh := congrArg (finCycle a) h
        simp only [d, Equiv.apply_symm_apply, hzero] at hh
        exact hba hh
      have hdr : d ≠ finRotate w.k z := by
        intro h
        have hh := congrArg (finCycle a) h
        have ht := congrArg (fun j => w.col j) hh
        have hcomm : finCycle a (finRotate w.k z) = finRotate w.k a := by
          haveI := a.neZero
          rw [finRotate_apply, finCycle_apply, finRotate_apply]
          change z + 1 + a = a + 1
          simp [z, add_comm]
        have hbad : b = finRotate w.k a := by
          simpa only [d, Equiv.apply_symm_apply, hcomm] using hh
        exact hbr hbad
      have hd : 2 ≤ d.val := by
        have hrz := rotate_val (by omega : 0 < w.k) z
        have hzval : z.val = 0 := rfl
        have hrot : (finRotate w.k z).val = 1 := by
          simp only [hzval] at hrz
          split_ifs at hrz <;> omega
        by_contra hn
        have hcases : d.val = 0 ∨ d.val = 1 := by omega
        rcases hcases with hh | hh
        · exact hdz (Fin.ext (hh.trans hzval.symm))
        · exact hdr (Fin.ext (hh.trans hrot.symm))
      have hat : CycleAllowed E t := by
        intro i
        refine ⟨(ha (finCycle a i)).1,?_⟩
        change E (w.row (finCycle a i)) ((translateCycle w a).col (finRotate w.k i))
        rw [translated_blue w a i]
        exact (ha (finCycle a i)).2
      have hpt : Alternating t M p := by
        intro i
        refine ⟨(hp (finCycle a i)).1,?_⟩
        change M (w.row (finCycle a i)) ((translateCycle w a).col (finRotate w.k i)) = !p
        rw [translated_blue w a i]
        exact (hp (finCycle a i)).2
      let L := initialLeft t d hd
      let R := initialRight t d hd
      have hcut := initial_cut t d hd
      have hechord : E (t.row z) (t.col d) := by
        simpa only [t, translateCycle, d, Equiv.apply_symm_apply, hzero] using he
      obtain ⟨hal,har⟩ := cut_allowed hcut hat hechord
      have hL : L.k < n := by change d.val < n; have := d.isLt; omega
      have hR : R.k < n := by
        change w.k - d.val + 1 < n
        have := d.isLt
        omega
      have hf : flip t M = flip w M := by
        funext a b
        simp only [Transportation.SupportedBooleanCycles.flip, t, translated_cells]
      rcases binary_safe_chord_split hcut hpt with horder | horder
      · have hl := ih L.k hL L rfl M p hal horder.1 hs
        have hr := ih R.k hR R rfl (flip L M) p har horder.2.1 (flip_supported hal hs)
        rw [← hf, ← horder.2.2]
        exact hl.trans hr
      · have hr := ih R.k hR R rfl M p har horder.1 hs
        have hl := ih L.k hL L rfl (flip R M) p hal horder.2.1 (flip_supported har hs)
        rw [← hf, ← horder.2.2]
        exact hr.trans hl
  exact all w.k w rfl M p ha hp hs

#print axioms binary_safe_chord_split
#print axioms cycle_refines

end
end D5.S3.Combinatorics.Graph.BinaryFiberSwitches
