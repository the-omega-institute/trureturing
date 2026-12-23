/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binary section axioms determine point and trace incidence counts. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.LineTrades
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset

/-!
# Binary section axioms determine point and trace incidence counts
-/

section
open scoped BigOperators Classical

namespace Kurz42

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

noncomputable abbrev dim (F : Submodule Binary V) := Module.finrank Binary F

noncomputable def points (F : Submodule Binary V) : Finset V := by
  classical
  exact (Finset.univ.filter (· ∈ F)).erase 0

@[simp] theorem mem_points {F : Submodule Binary V} {x : V} :
    x ∈ points F ↔ x ≠ 0 ∧ x ∈ F := by
  classical
  simp [points]

theorem card_points (F : Submodule Binary V) :
    (points F).card = 2 ^ dim F - 1 := by
  classical
  let : Fintype F := Fintype.ofFinite F
  rw [points, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.zero_mem⟩)]
  unfold dim
  rw [← Fintype.card_subtype (· ∈ F), Module.card_eq_pow_finrank (K := Binary), ZMod.card]

theorem points_mono {F G : Submodule Binary V} (h : F ≤ G) : points F ⊆ points G :=
  fun _ hx => mem_points.mpr ⟨(mem_points.mp hx).1, h (mem_points.mp hx).2⟩

theorem points_inf (F G : Submodule Binary V) : points (F ⊓ G) = points F ∩ points G := by
  classical
  ext x
  simp only [mem_points, Finset.mem_inter, Submodule.mem_inf]
  tauto

theorem isLine_points (F : Submodule Binary V) [DecidableEq V]
    (hF : dim F = 2) : IsLine (points F) := by
  refine ⟨by rw [card_points, hF]; decide, by simp, ?_⟩
  intro x y hx hy hxy
  have hx' := mem_points.mp hx
  have hy' := mem_points.mp hy
  refine mem_points.mpr ⟨?_, F.add_mem hx'.2 hy'.2⟩
  intro hzero
  have hyy : y + y = 0 := by
    rw [← two_smul Binary, show (2 : Binary) = 0 by decide, zero_smul]
  exact hxy (add_right_cancel (hzero.trans hyy.symm))

/-- Kurz Definition 3.1. The packing field expresses that two distinct planes
cannot share a line, via the dimension of their intersection. -/
structure Section (V : Type*) [AddCommGroup V] [Module Binary V] [Fintype V] where
  blocks : Finset (Submodule Binary V)
  block_dim : ∀ B ∈ blocks, dim B = 3
  packing : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → dim (B ⊓ C) ≤ 1
  regular : ∀ x : V, x ≠ 0 →
    (by classical exact (blocks.filter (x ∈ ·)).card) = 5

namespace Section

variable (K : Section V)

noncomputable def inner (F : Submodule Binary V) : Finset (Submodule Binary V) := by
  classical
  exact K.blocks.filter (· ≤ F)

noncomputable def outer (F : Submodule Binary V) : Finset (Submodule Binary V) := by
  classical
  exact K.blocks.filter (fun B => ¬ B ≤ F)

@[simp] theorem mem_inner {F B : Submodule Binary V} :
    B ∈ K.inner F ↔ B ∈ K.blocks ∧ B ≤ F := by
  classical
  simp [inner]

@[simp] theorem mem_outer {F B : Submodule Binary V} :
    B ∈ K.outer F ↔ B ∈ K.blocks ∧ ¬ B ≤ F := by
  classical
  simp [outer]

/-- The point (r) witnesses that the hyperplane (F) is a β-flat. -/
def Focus (F : Submodule Binary V) (r : V) : Prop :=
  dim F = 5 ∧ r ≠ 0 ∧ r ∈ F ∧ ∀ B ∈ K.inner F, r ∈ B

noncomputable def foci : Finset V := by
  classical
  exact Finset.univ.filter (fun r => ∃ F, K.Focus F r)

noncomputable def nonfocal : Finset V := by
  classical
  exact points ⊤ \ K.foci

/-- The endpoint of Kurz Problem 8.1 in its abstract-section scope. -/
def Bound42 (V : Type*) [AddCommGroup V] [Module Binary V] [Fintype V] : Prop :=
  Module.finrank Binary V = 6 → ∀ K : Section V, 42 ≤ K.nonfocal.card

theorem card_point_block_inf (B C : Submodule Binary V)
    (hB : B ∈ K.blocks) (hC : C ∈ K.blocks) (hne : B ≠ C) :
    (points (B ⊓ C)).card ≤ 1 := by
  rw [card_points]
  have h := K.packing B hB C hC hne
  change 2 ^ dim (B ⊓ C) - 1 ≤ 1
  interval_cases dim (B ⊓ C) <;> decide

theorem inf_dim_outer (hV : Module.finrank Binary V = 6) {F B : Submodule Binary V}
    (hF : dim F = 5) (hB : B ∈ K.outer F) :
    dim (B ⊓ F) = 2 := by
  have hb := K.block_dim B (K.mem_outer.mp hB).1
  have hlt : F < B ⊔ F := lt_of_le_of_ne le_sup_right
    (fun he => (K.mem_outer.mp hB).2 (he.symm ▸ le_sup_left))
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  have hu : dim (B ⊔ F) ≤ Module.finrank Binary V := Submodule.finrank_le _
  have hsum : dim (B ⊔ F) + dim (B ⊓ F) = dim B + dim F :=
    Submodule.finrank_sup_add_finrank_inf_eq B F
  change dim B = 3 at hb
  change dim F = 5 at hF
  change dim F < dim (B ⊔ F) at hl
  omega

private theorem sum_incidence {A B : Type*} (a : Finset A) (b : Finset B) (R : A → B → Prop) :
    ∑ x ∈ a, (b.filter (R x)).card = ∑ y ∈ b, (a.filter (fun x => R x y)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem card_blocks (hV : Module.finrank Binary V = 6) : K.blocks.card = 45 := by
  have h := sum_incidence (points (⊤ : Submodule Binary V)) K.blocks (fun x B => x ∈ B)
  have hcard : (points (⊤ : Submodule Binary V)).card = 63 := by
    rw [card_points, show dim (⊤ : Submodule Binary V) = _ from finrank_top Binary V, hV]
    decide
  have hl : (∑ x ∈ points (⊤ : Submodule Binary V), (K.blocks.filter (x ∈ ·)).card) = 315 := by
    rw [show (315 : ℕ) = 63 * 5 by decide, ← hcard,
      show (points (⊤ : Submodule Binary V)).card * 5 = ∑ _ ∈ points (⊤ : Submodule Binary V), (5 : ℕ) by simp]
    exact Finset.sum_congr rfl (fun x hx => K.regular x (mem_points.mp hx).1)
  have hr (B : Submodule Binary V) (hB : B ∈ K.blocks) :
      ((points (⊤ : Submodule Binary V)).filter (· ∈ B)).card = 7 := by
    have he : (points (⊤ : Submodule Binary V)).filter (· ∈ B) = points B := by
      ext x
      simp
    rw [he, card_points, K.block_dim B hB]
    decide
  rw [hl, Finset.sum_congr rfl hr] at h
  simp at h
  omega

private theorem partition (F : Submodule Binary V) :
    Disjoint (K.inner F) (K.outer F) ∧ K.inner F ∪ K.outer F = K.blocks := by
  constructor
  · exact Finset.disjoint_left.mpr (fun B hB hC => (K.mem_outer.mp hC).2 (K.mem_inner.mp hB).2)
  · ext B
    simp
    tauto

theorem card_inner_outer (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    (hF : dim F = 5) : (K.inner F).card = 5 ∧ (K.outer F).card = 40 := by
  have h := sum_incidence (points F) K.blocks (fun x B => x ∈ B)
  have hFcard : (points F).card = 31 := by rw [card_points, hF]; decide
  have hl : (∑ x ∈ points F, (K.blocks.filter (x ∈ ·)).card) = 155 := by
    rw [show (155 : ℕ) = 31 * 5 by decide, ← hFcard,
      show (points F).card * 5 = ∑ _ ∈ points F, (5 : ℕ) by simp]
    exact Finset.sum_congr rfl (fun x hx => K.regular x (mem_points.mp hx).1)
  have hr (B : Submodule Binary V) :
      (points F).filter (· ∈ B) = points (B ⊓ F) := by
    ext x
    simp only [mem_points, Finset.mem_filter, Submodule.mem_inf]
    tauto
  have hin (B : Submodule Binary V) (hB : B ∈ K.inner F) :
      ((points F).filter (· ∈ B)).card = 7 := by
    obtain ⟨hBk, hBF⟩ := K.mem_inner.mp hB
    rw [hr, inf_of_le_left hBF, card_points, K.block_dim B hBk]
    decide
  have hout (B : Submodule Binary V) (hB : B ∈ K.outer F) :
      ((points F).filter (· ∈ B)).card = 3 := by
    rw [hr, card_points, K.inf_dim_outer hV hF hB]
    decide
  have hp := K.partition F
  rw [hl, ← hp.2, Finset.sum_union hp.1, Finset.sum_congr rfl hin, Finset.sum_congr rfl hout] at h
  simp at h
  have hc := Finset.card_union_of_disjoint hp.1
  rw [hp.2, K.card_blocks hV] at hc
  omega

theorem focus_blocks_inner (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r : V} (hr : K.Focus F r) : K.blocks.filter (r ∈ ·) = K.inner F := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro B hB
    exact Finset.mem_filter.mpr ⟨(K.mem_inner.mp hB).1, hr.2.2.2 B hB⟩
  · rw [K.regular r hr.2.1, (K.card_inner_outer hV hr.1).1]

theorem focus_inner_cover (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r : V} (hr : K.Focus F r) :
    (K.inner F).biUnion (fun B => (points B).erase r) = (points F).erase r := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨B, hB, hxp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxr, hxB⟩ := Finset.mem_erase.mp hxp
    exact Finset.mem_erase.mpr ⟨hxr, points_mono (K.mem_inner.mp hB).2 hxB⟩
  · have hpair : (K.inner F : Set (Submodule Binary V)).PairwiseDisjoint
        (fun B => (points B).erase r) := by
      intro B hB C hC hBC
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx' := Finset.mem_erase.mp hx
      have hy' := Finset.mem_erase.mp hy
      have hcard := K.card_point_block_inf B C (K.mem_inner.mp hB).1 (K.mem_inner.mp hC).1 hBC
      have hxp : x ∈ points (B ⊓ C) := by rw [points_inf]; exact Finset.mem_inter.mpr ⟨hx'.2, hy'.2⟩
      have hrp : r ∈ points (B ⊓ C) :=
        mem_points.mpr ⟨hr.2.1, hr.2.2.2 B hB, hr.2.2.2 C hC⟩
      exact hx'.1 (Finset.card_le_one.mp hcard x hxp r hrp)
    rw [Finset.card_biUnion hpair]
    have he (B : Submodule Binary V) (hB : B ∈ K.inner F) :
        ((points B).erase r).card = 6 := by
      rw [Finset.card_erase_of_mem (mem_points.mpr ⟨hr.2.1, hr.2.2.2 B hB⟩),
        card_points, K.block_dim B (K.mem_inner.mp hB).1]
      decide
    rw [Finset.sum_congr rfl he, Finset.card_erase_of_mem (mem_points.mpr ⟨hr.2.1, hr.2.2.1⟩),
      card_points, hr.1]
    simp [(K.card_inner_outer hV hr.1).1]

end Section
end Kurz42
end

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

noncomputable def traces (F : Submodule Binary V) : Finset (Finset V) :=
  (K.outer F).image (fun B => points (B ⊓ F))

private theorem trace_injective (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    (hF : dim F = 5) :
    Set.InjOn (fun B : Submodule Binary V => points (B ⊓ F)) (K.outer F) := by
  intro B hB C hC he
  change points (B ⊓ F) = points (C ⊓ F) at he
  by_contra hne
  have hcard := K.card_point_block_inf B C (K.mem_outer.mp hB).1 (K.mem_outer.mp hC).1 hne
  have hs : points (B ⊓ F) ⊆ points (B ⊓ C) := by
    intro x hx
    have hb := mem_points.mp hx
    have hc := mem_points.mp (he ▸ hx)
    exact mem_points.mpr ⟨hb.1, hb.2.1, hc.2.1⟩
  have hthree := (isLine_points (B ⊓ F) (K.inf_dim_outer hV hF hB)).card
  have hle := Finset.card_le_card hs
  omega

private theorem traces_line_subset (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    (hF : dim F = 5) {l : Finset V} (hl : l ∈ K.traces F) :
    IsLine l ∧ l ⊆ points F := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨isLine_points _ (K.inf_dim_outer hV hF hB), points_mono inf_le_right⟩

theorem traces_avoid_focus (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r : V} (hr : K.Focus F r) {l : Finset V} (hl : l ∈ K.traces F) : r ∉ l := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
  intro hm
  have h : B ∈ K.blocks.filter (r ∈ ·) :=
    Finset.mem_filter.mpr ⟨(K.mem_outer.mp hB).1, (mem_points.mp hm).2.1⟩
  rw [K.focus_blocks_inner hV hr] at h
  exact (K.mem_outer.mp hB).2 (K.mem_inner.mp h).2

private theorem inner_degree (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r x : V} (hr : K.Focus F r) (hx : x ∈ (points F).erase r) :
    ((K.inner F).filter (x ∈ ·)).card = 1 := by
  have hf := Finset.mem_erase.mp hx
  rw [← K.focus_inner_cover hV hr, Finset.mem_biUnion] at hx
  obtain ⟨B, hB, hxB⟩ := hx
  have hmem : B ∈ (K.inner F).filter (x ∈ ·) :=
    Finset.mem_filter.mpr ⟨hB, (mem_points.mp (Finset.mem_erase.mp hxB).2).2⟩
  have hsub : (K.inner F).filter (x ∈ ·) ⊆ {B} := by
    intro C hC
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨hc, hxc⟩ := Finset.mem_filter.mp hC
    have hcard := K.card_point_block_inf C B (K.mem_inner.mp hc).1 (K.mem_inner.mp hB).1 hne
    have h₁ : x ∈ points (C ⊓ B) := mem_points.mpr
      ⟨(mem_points.mp hf.2).1, hxc, (mem_points.mp (Finset.mem_erase.mp hxB).2).2⟩
    have h₂ : r ∈ points (C ⊓ B) := mem_points.mpr ⟨hr.2.1, hr.2.2.2 C hc, hr.2.2.2 B hB⟩
    exact hf.1 (Finset.card_le_one.mp hcard x h₁ r h₂)
  rw [Finset.eq_of_subset_of_card_le hsub
    (by simpa using (Finset.card_pos.mpr ⟨B, hmem⟩ : 0 < ((K.inner F).filter (x ∈ ·)).card))]
  simp

private theorem degree_traces (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r x : V} (hr : K.Focus F r) (hx : x ∈ (points F).erase r) :
    degree (K.traces F) x = 4 := by
  have hxF := mem_points.mp (Finset.mem_erase.mp hx).2
  have hsplit := K.partition F
  have hdeg := K.regular x hxF.1
  rw [← hsplit.2, Finset.filter_union, Finset.card_union_of_disjoint
    (hsplit.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    K.inner_degree hV hr hx] at hdeg
  have he : (K.traces F).filter (x ∈ ·) =
      ((K.outer F).filter (x ∈ ·)).image (fun B => points (B ⊓ F)) := by
    ext l
    simp only [traces, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, hxB⟩
      exact ⟨B, ⟨hB, (mem_points.mp hxB).2.1⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hxB⟩, rfl⟩
      exact ⟨⟨B, hB, rfl⟩, mem_points.mpr ⟨hxF.1, hxB, hxF.2⟩⟩
  rw [degree, he, Finset.card_image_of_injOn]
  · omega
  · intro B hB C hC hEq
    exact K.trace_injective hV hr.1 (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hC).1 hEq

variable [Module.Finite Binary V]

/-- The true trace family agrees with the isotropic members of an eligible family
under the local polarity and four-lines-per-point conditions from the flat case. -/
private theorem traces_eq_isotropic (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r : V} (hr : K.Focus F r) (eligible : Finset (Finset V))
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt)
    (hsmall : ((points F) \ K.foci).card ≤ 9)
    (heligible : K.traces F ⊆ eligible)
    (hlines : ∀ l ∈ eligible, IsLine l ∧ l ⊆ (points F).erase r)
    (hcount : ∀ x ∈ (points F).erase r, degree
      (eligible.filter (fun l => ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0)) x = 4)
    (hfocus : ∀ l ∈ K.traces F, ∀ x ∈ l, x ∈ K.foci →
      ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0) :
    K.traces F = eligible.filter (fun l => ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0) := by
  let actual := K.traces F
  let iso (l : Finset V) := ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0
  let predicted := eligible.filter iso
  change actual = predicted
  have hpred {l : Finset V} (hl : l ∈ predicted) : l ∈ eligible ∧ iso l := Finset.mem_filter.mp hl
  have hactual {l : Finset V} (hl : l ∈ actual) := hlines l (heligible hl)
  have hdeg : ∀ x, degree actual x = degree predicted x := by
    intro x
    by_cases hx : x ∈ (points F).erase r
    · exact (K.degree_traces hV hr hx).trans (hcount x hx).symm
    · have zero_if_none {L : Finset (Finset V)} (hL : ∀ l ∈ L, l ⊆ (points F).erase r) :
          degree L x = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        exact hx (hL l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2)
      rw [zero_if_none (fun l hl => (hactual hl).2),
        zero_if_none (fun l hl => (hlines l (hpred hl).1).2)]
  have hmatch (x : V) (hx : x ∈ K.foci) :
      actual.filter (x ∈ ·) = predicted.filter (x ∈ ·) := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨hla, hxl⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨heligible hla, hfocus l hla x hxl hx⟩, hxl⟩
    · exact (hdeg x).symm.le
  have hsupport {l : Finset V} (hl : l ∈ eligible)
      (hd : (l ∈ actual ∧ l ∉ predicted) ∨ (l ∈ predicted ∧ l ∉ actual)) :
      l ⊆ (points F \ K.foci) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase ((hlines l hl).2 hx), ?_⟩
    intro hf
    rcases hd with ⟨ha, hp⟩ | ⟨hp, ha⟩
    · apply hp
      have hh : l ∈ actual.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨ha, hx⟩
      rw [hmatch x hf] at hh
      exact (Finset.mem_filter.mp hh).1
    · apply ha
      have hh : l ∈ predicted.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hp, hx⟩
      rw [← hmatch x hf] at hh
      exact (Finset.mem_filter.mp hh).1
  refine Kurz42.traces_eq b hb hsmall ?_ ?_ hdeg ?_ ?_
  · intro l hl
    obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp hl
    exact ⟨(hlines l (hpred hp).1).1, hsupport (hpred hp).1 (Or.inr ⟨hp, ha⟩)⟩
  · intro l hl
    obtain ⟨ha, hp⟩ := Finset.mem_sdiff.mp hl
    exact ⟨(hactual ha).1, hsupport (heligible ha) (Or.inl ⟨ha, hp⟩)⟩
  · intro l hl
    exact (hpred (Finset.mem_sdiff.mp hl).1).2
  · intro l hl
    obtain ⟨ha, hp⟩ := Finset.mem_sdiff.mp hl
    have n : ¬ iso l := fun hi => hp (Finset.mem_filter.mpr ⟨heligible ha, hi⟩)
    unfold iso at n
    push Not at n
    obtain ⟨x, hx, y, hy, hne, hnon⟩ := n
    have h01 := (by decide : ∀ z : Binary, z = 0 ∨ z = 1) (b x y)
    exact ⟨x, hx, y, hy, hne, h01.resolve_left hnon⟩

end Kurz42.Section
end

section
open scoped BigOperators

namespace Kurz42

/-- The last incidence count in the flat case. Each exterior point misses at least
two radical pairs. At most four pairs can be missed, each by at most eight exterior points. -/
private theorem outside_incidence_impossible {A P : Type*} [DecidableEq A] [DecidableEq P]
    (outside : Finset A) (eligible : Finset P) (misses : A → P → Prop)
    [DecidableRel misses] (hout : outside.card = 32) (heligible : eligible.card ≤ 4)
    (hrow : ∀ a ∈ outside, 2 ≤ (eligible.filter (misses a)).card)
    (hcol : ∀ p ∈ eligible, (outside.filter (fun a => misses a p)).card ≤ 8) :
    False := by
  have hswap :
      ∑ a ∈ outside, (eligible.filter (misses a)).card =
        ∑ p ∈ eligible, (outside.filter (fun a => misses a p)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlo : 64 ≤ ∑ a ∈ outside, (eligible.filter (misses a)).card := by
    have h := Finset.sum_le_sum hrow
    simpa [hout] using h
  have hhi : (∑ p ∈ eligible, (outside.filter (fun a => misses a p)).card) ≤ 32 := by
    have h := Finset.sum_le_sum hcol
    change (∑ p ∈ eligible, (outside.filter (fun a => misses a p)).card) ≤
      ∑ _ ∈ eligible, (8 : ℕ) at h
    simp at h
    omega
  omega

/-- At most four of the disjoint two-element radical fibers fit among nine nonfocal points. -/
private theorem card_eligible_pairs {P V : Type*} [DecidableEq V]
    (eligible : Finset P) (fiber : P → Finset V) (nonfocal : Finset V)
    (hn : nonfocal.card ≤ 9) (htwo : ∀ p ∈ eligible, (fiber p).card = 2)
    (hdisj : (eligible : Set P).PairwiseDisjoint fiber)
    (hsub : ∀ p ∈ eligible, fiber p ⊆ nonfocal) :
    eligible.card ≤ 4 := by
  classical
  have hs : eligible.biUnion fiber ⊆ nonfocal := by
    intro x hx
    obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp hx
    exact hsub p hp hx'
  have hsum : (eligible.biUnion fiber).card = eligible.card * 2 := by
    rw [Finset.card_biUnion hdisj, show eligible.card * 2 = ∑ _ ∈ eligible, (2 : ℕ) by simp]
    exact Finset.sum_congr rfl htwo
  have hle := Finset.card_le_card hs
  omega

/-- Two sixteen-point neighborhoods with at most eight common points leave at
most eight of the thirty-two exterior points out of both. -/
private theorem card_missing_pair {A : Type*} [DecidableEq A] (outside O₁ O₂ : Finset A)
    (hout : outside.card = 32) (h₁ : O₁ ⊆ outside) (h₂ : O₂ ⊆ outside)
    (hc₁ : O₁.card = 16) (hc₂ : O₂.card = 16) (hi : (O₁ ∩ O₂).card ≤ 8) :
    (outside \ (O₁ ∪ O₂)).card ≤ 8 := by
  have hs := Finset.card_union_add_card_inter O₁ O₂
  rw [Finset.card_sdiff_of_subset (Finset.union_subset h₁ h₂)]
  omega

/-- The geometric inputs of the last count can be stated as exterior neighborhoods
and radical fibers. This theorem discharges the count from those inputs. -/
theorem flat_count_impossible {A P V : Type*} [DecidableEq A] [DecidableEq P] [DecidableEq V]
    (outside : Finset A) (pairs : Finset P) (fiber : P → Finset V) (nonfocal : Finset V)
    (first second : P → Finset A)
    (hout : outside.card = 32) (hn : nonfocal.card ≤ 9)
    (htwo : ∀ p ∈ pairs, (fiber p).card = 2)
    (hdisj : (pairs : Set P).PairwiseDisjoint fiber)
    (hfirst : ∀ p ∈ pairs, first p ⊆ outside ∧ (first p).card = 16)
    (hsecond : ∀ p ∈ pairs, second p ⊆ outside ∧ (second p).card = 16)
    (hinter : ∀ p ∈ pairs, ((first p) ∩ (second p)).card ≤ 8)
    (hfocus : ∀ p ∈ pairs, ∀ a ∈ outside,
      a ∉ first p ∪ second p → fiber p ⊆ nonfocal)
    (hshadow : ∀ a ∈ outside, 2 ≤ (pairs.filter (fun p => a ∉ first p ∪ second p)).card) :
    False := by
  classical
  let eligible := pairs.filter (fun p => fiber p ⊆ nonfocal)
  have he : eligible ⊆ pairs := Finset.filter_subset _ _
  have heligible := card_eligible_pairs eligible fiber nonfocal hn
    (fun p hp => htwo p (he hp)) (fun _ hp _ hq hne => hdisj (he hp) (he hq) hne)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  refine outside_incidence_impossible outside eligible
    (fun a p => a ∉ first p ∪ second p) hout heligible ?_ ?_
  · intro a ha
    have hsubset : pairs.filter (fun p => a ∉ first p ∪ second p) ⊆
        eligible.filter (fun p => a ∉ first p ∪ second p) := by
      intro p hp
      obtain ⟨hpm, hnmem⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpm, hfocus p hpm a ha hnmem⟩, hnmem⟩
    exact (hshadow a ha).trans (Finset.card_le_card hsubset)
  · intro p hp
    have hpm := he hp
    have hcard := card_missing_pair outside (first p) (second p) hout
      (hfirst p hpm).1 (hsecond p hpm).1 (hfirst p hpm).2 (hsecond p hpm).2 (hinter p hpm)
    simpa only [Finset.sdiff_eq_filter] using hcard

end Kurz42
end

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

noncomputable def eligibleLines (F : Submodule Binary V) (r : V) : Finset (Finset V) :=
  (((points F).erase r).powersetCard 3).filter
    (fun l => IsLine l ∧ ∀ B ∈ K.inner F, ¬ l ⊆ points B)

theorem mem_eligibleLines {F : Submodule Binary V} {r : V} {l : Finset V} :
    l ∈ K.eligibleLines F r ↔
      IsLine l ∧ l ⊆ (points F).erase r ∧ ∀ B ∈ K.inner F, ¬ l ⊆ points B := by
  rw [eligibleLines, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, _⟩, hl, hb⟩
    exact ⟨hl, hs, hb⟩
  · rintro ⟨hl, hs, hb⟩
    exact ⟨⟨hs, hl.card⟩, hl, hb⟩

theorem traces_eligible (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r : V} (hr : K.Focus F r) : K.traces F ⊆ K.eligibleLines F r := by
  intro l hl
  obtain ⟨hline, hsub⟩ := K.traces_line_subset hV hr.1 hl
  refine K.mem_eligibleLines.mpr ⟨hline, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun e => K.traces_avoid_focus hV hr hl (e ▸ hx), hsub hx⟩
  · intro B hB hcarry
    obtain ⟨C, hC, he⟩ := Finset.mem_image.mp hl
    have hbc : B ≠ C := fun h => (K.mem_outer.mp hC).2 (h ▸ (K.mem_inner.mp hB).2)
    have hs : l ⊆ points (B ⊓ C) := by
      intro x hx
      have hxC : x ∈ points (C ⊓ F) := he.symm ▸ hx
      exact mem_points.mpr ⟨(mem_points.mp hxC).1, (mem_points.mp (hcarry hx)).2,
        (mem_points.mp hxC).2.1⟩
    have hc := K.card_point_block_inf B C (K.mem_inner.mp hB).1 (K.mem_outer.mp hC).1 hbc
    have hle := Finset.card_le_card hs
    rw [hline.card] at hle
    omega

omit [Fintype V] in
private theorem line_isotropic_at_point {l : Finset V} (hl : IsLine l)
    {b : LinearMap.BilinForm Binary V} (hb : b.IsAlt) {x : V} (hx : x ∈ l)
    (hortho : ∀ y ∈ l, b x y = 0) :
    ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0 := by
  intro y hy z hz hyz
  have symm_zero (u v : V) (h : b v u = 0) : b u v = 0 := by
    have h' := hb.neg_eq v u
    rw [h, neg_zero] at h'
    exact h'.symm
  have hx' := hx
  rw [hl.eq_triple hy hz hyz] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with hxy | hxz | hadd
  · exact hxy ▸ hortho z hz
  · exact symm_zero y z (hxz ▸ hortho y hy)
  · have hh := hortho z hz
    rw [hadd, LinearMap.map_add, LinearMap.add_apply, hb.self_eq_zero, add_zero] at hh
    exact hh

private theorem trace_isotropic_through_focus (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} (hF : dim F = 5)
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt)
    (hpolarity : ∀ {G x}, K.Focus G x → ∀ y ∈ F, y ∈ G → b x y = 0)
    {l : Finset V} (hl : l ∈ K.traces F) {x : V} (hx : x ∈ l) (hf : x ∈ K.foci) :
    ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0 := by
  have hline := (K.traces_line_subset hV hF hl).1
  apply line_isotropic_at_point hline hb hx
  intro y hy
  obtain ⟨G, hG⟩ := (Finset.mem_filter.mp hf).2
  obtain ⟨B, hB, he⟩ := Finset.mem_image.mp hl
  have hx' : x ∈ points (B ⊓ F) := he.symm ▸ hx
  have hy' : y ∈ points (B ⊓ F) := he.symm ▸ hy
  have hxB : B ∈ K.blocks.filter (x ∈ ·) :=
    Finset.mem_filter.mpr ⟨(K.mem_outer.mp hB).1, (mem_points.mp hx').2.1⟩
  rw [K.focus_blocks_inner hV hG] at hxB
  exact hpolarity hG y (mem_points.mp hy').2.2 ((K.mem_inner.mp hxB).2 (mem_points.mp hy').2.1)

variable [Module.Finite Binary V]

/-- Conditional extension of Lemma 6.5 to nine nonfocal points. The input form
satisfies the focal orthogonality property, and the eligible isotropic lines
have degree four. The section gives the actual degree and the support. -/
theorem flat_traces_rigid (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} {r : V} (hr : K.Focus F r)
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt)
    (hsmall : (points F \ K.foci).card ≤ 9)
    (hpolarity : ∀ {G x}, K.Focus G x → ∀ y ∈ F, y ∈ G → b x y = 0)
    (hcount : ∀ x ∈ (points F).erase r, degree
      ((K.eligibleLines F r).filter (fun l => ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0)) x = 4) :
    K.traces F = (K.eligibleLines F r).filter
      (fun l => ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0) := by
  refine K.traces_eq_isotropic hV hr _ b hb hsmall (K.traces_eligible hV hr) ?_ hcount ?_
  · intro l hl
    have h := K.mem_eligibleLines.mp hl
    exact ⟨h.1, h.2.1⟩
  · exact fun l hl x hx hf => K.trace_isotropic_through_focus hV hr.1 b hb hpolarity hl hx hf

end Kurz42.Section
end

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

noncomputable def outside (F : Submodule Binary V) : Finset V :=
  points ⊤ \ points F

noncomputable def neighborhood (F : Submodule Binary V) (x : V) : Finset V :=
  ((K.outer F).filter (x ∈ ·)).biUnion (fun B => points B \ points F)

theorem card_outside (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} (hF : dim F = 5) : (outside F).card = 32 := by
  rw [outside, Finset.card_sdiff_of_subset (points_mono le_top), card_points, card_points,
    show dim (⊤ : Submodule Binary V) = Module.finrank Binary V from finrank_top Binary V,
    hV, hF]
  decide

theorem neighborhood_subset (F : Submodule Binary V) (x : V) :
    K.neighborhood F x ⊆ outside F := by
  intro a ha
  obtain ⟨B, _, haB⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨hB, hF⟩ := Finset.mem_sdiff.mp haB
  exact Finset.mem_sdiff.mpr ⟨points_mono le_top hB, hF⟩

theorem card_neighborhood (hV : Module.finrank Binary V = 6) {F : Submodule Binary V}
    {r x : V} (hr : K.Focus F r) (hx : x ∈ (points F).erase r) :
    (K.neighborhood F x).card = 16 := by
  let O := (K.outer F).filter (x ∈ ·)
  have hxF := mem_points.mp (Finset.mem_erase.mp hx).2
  have hO : O.card = 4 := by
    have hd := K.degree_traces hV hr hx
    have e : (K.traces F).filter (x ∈ ·) = O.image (fun B => points (B ⊓ F)) := by
      ext l
      simp only [traces, O, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨B, hB, rfl⟩, hxB⟩
        exact ⟨B, ⟨hB, (mem_points.mp hxB).2.1⟩, rfl⟩
      · rintro ⟨B, ⟨hB, hxB⟩, rfl⟩
        exact ⟨⟨B, hB, rfl⟩, mem_points.mpr ⟨hxF.1, hxB, hxF.2⟩⟩
    rw [degree, e, Finset.card_image_of_injOn] at hd
    · exact hd
    · intro B hB C hC he
      exact K.trace_injective hV hr.1 (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hC).1 he
  have hpair : (O : Set (Submodule Binary V)).PairwiseDisjoint
      (fun B => points B \ points F) := by
    intro B hB C hC hne
    obtain ⟨hb, hxb⟩ := Finset.mem_filter.mp hB
    obtain ⟨hc, hxc⟩ := Finset.mem_filter.mp hC
    apply Finset.disjoint_left.mpr
    intro a haB haC
    have ha := Finset.mem_sdiff.mp haB
    have hae : a ∈ points (B ⊓ C) := mem_points.mpr
      ⟨(mem_points.mp ha.1).1, (mem_points.mp ha.1).2,
        (mem_points.mp (Finset.mem_sdiff.mp haC).1).2⟩
    have hxe : x ∈ points (B ⊓ C) := mem_points.mpr ⟨hxF.1, hxb, hxc⟩
    have hs := K.card_point_block_inf B C (K.mem_outer.mp hb).1 (K.mem_outer.mp hc).1 hne
    exact ha.2 (Finset.card_le_one.mp hs a hae x hxe ▸ (Finset.mem_erase.mp hx).2)
  have hpart (B : Submodule Binary V) (hB : B ∈ O) :
      (points B \ points F).card = 4 := by
    have hb := (Finset.mem_filter.mp hB).1
    rw [Finset.card_sdiff, ← points_inf, inf_comm F B, card_points, card_points,
      K.block_dim B (K.mem_outer.mp hb).1, K.inf_dim_outer hV hr.1 hb]
    decide
  change (O.biUnion (fun B => points B \ points F)).card = 16
  rw [Finset.card_biUnion hpair, Finset.sum_congr rfl hpart]
  simp [hO]

/-- At 41 nonfocal points, a hyperplane containing all foci has nine nonfocal points. -/
theorem card_nonfocal_in_flat (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} (hF : dim F = 5) (hcontained : K.foci ⊆ points F)
    (h41 : K.nonfocal.card = 41) :
    (points F \ K.foci).card = 9 := by
  have h63 : (points (⊤ : Submodule Binary V)).card = 63 := by
    rw [card_points, show dim (⊤ : Submodule Binary V) = _ from finrank_top Binary V, hV]
    decide
  have h31 : (points F).card = 31 := by rw [card_points, hF]; decide
  have hall : K.foci ⊆ points ⊤ := hcontained.trans (points_mono le_top)
  rw [nonfocal, Finset.card_sdiff_of_subset hall, h63] at h41
  rw [Finset.card_sdiff_of_subset hcontained, h31]
  omega

private theorem le_of_trace_and_exterior (hV : Module.finrank Binary V = 6)
    {F B G : Submodule Binary V} (hF : dim F = 5) (hB : B ∈ K.outer F)
    (htrace : B ⊓ F ≤ G) {a : V} (haB : a ∈ B) (haG : a ∈ G) (haF : a ∉ F) :
    B ≤ G := by
  have hj : B ⊓ F ≤ B ⊓ G := le_inf inf_le_left htrace
  have hlt : B ⊓ F < B ⊓ G := lt_of_le_of_ne hj (fun he => haF ((he.symm ▸
    (show a ∈ B ⊓ G from ⟨haB, haG⟩))).2)
  have hdim : dim (B ⊓ F) < dim (B ⊓ G) := Submodule.finrank_lt_finrank_of_lt hlt
  have hf := K.inf_dim_outer hV hF hB
  have hb := K.block_dim B (K.mem_outer.mp hB).1
  have he : B ⊓ G = B := Submodule.eq_of_le_of_finrank_le inf_le_left (by
    change dim B ≤ dim (B ⊓ G)
    omega)
  exact he ▸ inf_le_right

/-- If a radical pair includes a focal point, the two exterior neighborhoods are disjoint.
The hypotheses specify the focal polarity and the isotropy of actual traces. -/
theorem disjoint_neighborhood_of_focal (hV : Module.finrank Binary V = 6)
    {F G : Submodule Binary V} {r x : V} (hr : K.Focus F r) (hx : K.Focus G x)
    (hxF : x ∈ (points F).erase r) (b : LinearMap.BilinForm Binary V)
    (hb : b.IsAlt) (hrad : ∀ z ∈ F, b r z = 0)
    (horth : ∀ z ∈ F, b x z = 0 → z ∈ G)
    (hiso : ∀ l ∈ K.traces F, ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0) :
    Disjoint (K.neighborhood F x) (K.neighborhood F (x + r)) := by
  apply Finset.disjoint_left.mpr
  intro a ha₁ ha₂
  obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp ha₁
  obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha₂
  obtain ⟨hCo, hxC⟩ := Finset.mem_filter.mp hC
  obtain ⟨hBo, hxrB⟩ := Finset.mem_filter.mp hB
  have hC' : C ∈ K.blocks.filter (x ∈ ·) :=
    Finset.mem_filter.mpr ⟨(K.mem_outer.mp hCo).1, hxC⟩
  rw [K.focus_blocks_inner hV hx] at hC'
  have haG := (K.mem_inner.mp hC').2 (mem_points.mp (Finset.mem_sdiff.mp haC).1).2
  have haF : a ∉ F := fun e =>
    (Finset.mem_sdiff.mp haC).2 (mem_points.mpr ⟨(mem_points.mp (Finset.mem_sdiff.mp haC).1).1, e⟩)
  have hxrF : x + r ∈ F := F.add_mem (mem_points.mp (Finset.mem_erase.mp hxF).2).2 hr.2.2.1
  have hxr0 : x + r ≠ 0 := by
    intro he
    have hs : r + r = 0 := by rw [← two_smul Binary, show (2 : Binary) = 0 by decide, zero_smul]
    exact (Finset.mem_erase.mp hxF).1 (add_right_cancel (he.trans hs.symm))
  have htr : B ⊓ F ≤ G := by
    intro z hz
    apply horth z hz.2
    by_cases hzero : z = 0
    · simp [hzero]
    have hom : b (x + r) z = 0 := by
      by_cases he : x + r = z
      · rw [he, hb.self_eq_zero]
      have hl : points (B ⊓ F) ∈ K.traces F := Finset.mem_image_of_mem _ hBo
      exact hiso _ hl _ (mem_points.mpr ⟨hxr0, hxrB, hxrF⟩) _
        (mem_points.mpr ⟨hzero, hz⟩) he
    rw [LinearMap.map_add, LinearMap.add_apply, hrad z hz.2, add_zero] at hom
    exact hom
  have hBG := K.le_of_trace_and_exterior hV hr.1 hBo htr
    (mem_points.mp (Finset.mem_sdiff.mp haB).1).2 haG haF
  have hxB := hx.2.2.2 B (K.mem_inner.mpr ⟨(K.mem_outer.mp hBo).1, hBG⟩)
  have hrB : r ∈ B := by
    have he : x + (x + r) = r := by
      rw [← add_assoc, ← two_smul Binary, show (2 : Binary) = 0 by decide, zero_smul, zero_add]
    rw [← he]
    exact B.add_mem hxB hxrB
  have hB' : B ∈ K.blocks.filter (r ∈ ·) :=
    Finset.mem_filter.mpr ⟨(K.mem_outer.mp hBo).1, hrB⟩
  rw [K.focus_blocks_inner hV hr] at hB'
  exact (K.mem_outer.mp hBo).2 (K.mem_inner.mp hB').2

end Kurz42.Section
end
