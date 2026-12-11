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

end
end D5.S3.Combinatorics.Graph.BinaryFiberSwitches
