/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FocalForms
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FocalForms
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Focal hyperplanes determine an alternating form on the focal span. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.ExteriorIncidence
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Focal hyperplanes determine an alternating form on the focal span
-/

section
open scoped Classical

namespace Kurz42

variable {V : Type*} [AddCommGroup V] [Module Binary V]

theorem binary_cases (a : Binary) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem binary_eq_of_zero_iff {a b : Binary} (h : a = 0 ↔ b = 0) : a = b := by
  rcases binary_cases a with rfl | ha
  · exact (h.mp rfl).symm
  · rcases binary_cases b with hb | hb
    · exact (h.mpr hb).trans hb.symm
    · exact ha.trans hb.symm

theorem binary_add_self (x : V) : x + x = 0 := by
  rw [← two_smul Binary, show (2 : Binary) = 0 by decide, zero_smul]

/-- A symmetric family of functionals on a spanning set determines an alternating form. -/
private theorem alternating_of_spanning_functionals {s : Set V}
    (hs : Submodule.span Binary s = ⊤) (a : s → V →ₗ[Binary] Binary)
    (hsym : ∀ x y : s, a x y = a y x)
    (hdiag : ∀ x : s, a x x = 0) :
    ∃ b : LinearMap.BilinForm Binary V, b.IsAlt ∧ ∀ x : s, b x = a x := by
  obtain ⟨t, hts, ht, hi⟩ := exists_linearIndependent Binary s
  let e : Module.Basis t Binary V := Module.Basis.mk hi (by
    rw [show Set.range ((↑) : t → V) = t by ext; simp, ht, hs])
  have he (i : t) : e i = i.val := Module.Basis.mk_apply _ _ _
  let b : LinearMap.BilinForm Binary V :=
    e.constr Binary (fun i => a ⟨i.val, hts i.property⟩)
  have hb (i : t) : b i.val = a ⟨i.val, hts i.property⟩ := by
    conv_lhs => rw [← he i]
    exact e.constr_basis Binary _ i
  have hext (x : s) : b.flip x = a x := by
    apply e.ext
    intro i
    rw [he]
    change b i.val x = a x i.val
    rw [hb]
    exact hsym _ _
  have hflip : b.flip = b := by
    apply e.ext
    intro i
    rw [he, hb]
    exact hext ⟨i.val, hts i.property⟩
  have hsym' (x y : V) : b x y = b y x :=
    congrArg (fun f : LinearMap.BilinForm Binary V => f y x) hflip
  have hb' (x : s) : b x = a x := by rw [← hflip]; exact hext x
  refine ⟨b, ?_, hb'⟩
  intro x
  have hx : x ∈ Submodule.span Binary s := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x h => exact congrFun (congrArg DFunLike.coe (hb' ⟨x, h⟩)) x |>.trans (hdiag ⟨x, h⟩)
  | zero => exact b.zero_left 0
  | add x y _ _ hx hy =>
    rw [b.add_left, b.add_right, b.add_right, hx, hy, zero_add, add_zero, hsym' x y]
    exact binary_add_self _
  | smul c x _ hx =>
    rw [b.smul_left, b.smul_right, hx, mul_zero, mul_zero]

variable [Fintype V]

/-- A hyperplane is the kernel of a nonzero functional. -/
theorem exists_hyperplane_functional (hV : Module.finrank Binary V = 6)
    {G : Submodule Binary V} (hG : dim G = 5) :
    ∃ a : V →ₗ[Binary] Binary, a ≠ 0 ∧ LinearMap.ker a = G := by
  let : Module.Finite Binary V := Module.Finite.of_finite
  have hne : G ≠ ⊤ := by
    intro h
    rw [h] at hG
    change Module.finrank Binary (⊤ : Submodule Binary V) = 5 at hG
    rw [finrank_top, hV] at hG
    omega
  obtain ⟨a, ha, hle⟩ := G.exists_le_ker_of_lt_top (lt_of_le_of_ne le_top hne)
  have hk : LinearMap.ker a ≠ ⊤ := by
    intro h
    exact ha (LinearMap.ker_eq_top.mp h)
  have hdim := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (show LinearMap.ker a ≤ ⊤ from le_top) hk)
  rw [finrank_top, hV] at hdim
  exact ⟨a, ha, (Submodule.eq_of_le_of_finrank_le hle (by
    change Module.finrank Binary (LinearMap.ker a) ≤ dim G
    rw [hG]
    omega)).symm⟩

namespace Section

variable (K : Section V)

private theorem focus_mem_iff_common_block (hV : Module.finrank Binary V = 6)
    {G : Submodule Binary V} {x : V} (hx : K.Focus G x) {y : V} (hy : y ≠ 0) :
    y ∈ G ↔ ∃ B ∈ K.blocks, x ∈ B ∧ y ∈ B := by
  constructor
  · intro hyG
    by_cases hxy : y = x
    · obtain ⟨B, hB⟩ := Finset.card_pos.mp
        (show 0 < (K.inner G).card by rw [(K.card_inner_outer hV hx.1).1]; decide)
      exact ⟨B, (K.mem_inner.mp hB).1, hx.2.2.2 B hB, hxy ▸ hx.2.2.2 B hB⟩
    · have hm : y ∈ (points G).erase x := Finset.mem_erase.mpr
        ⟨hxy, mem_points.mpr ⟨hy, hyG⟩⟩
      rw [← K.focus_inner_cover hV hx] at hm
      obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hm
      exact ⟨B, (K.mem_inner.mp hB).1, hx.2.2.2 B hB,
        (mem_points.mp (Finset.mem_of_mem_erase hyB)).2⟩
  · rintro ⟨B, hB, hxB, hyB⟩
    have hm : B ∈ K.blocks.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hB, hxB⟩
    rw [K.focus_blocks_inner hV hx] at hm
    exact (K.mem_inner.mp hm).2 hyB

private theorem focus_flat_unique (hV : Module.finrank Binary V = 6)
    {F G : Submodule Binary V} {x : V} (hx : K.Focus F x) (hx' : K.Focus G x) : F = G := by
  ext y
  by_cases hy : y = 0
  · simp [hy]
  · rw [K.focus_mem_iff_common_block hV hx hy, K.focus_mem_iff_common_block hV hx' hy]

theorem flat_focus_unique (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} {x y : V} (hx : K.Focus F x) (hy : K.Focus F y) : x = y := by
  have hcard := (K.card_inner_outer hV hx.1).1
  obtain ⟨B, C, hB, hC, hBC⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (K.inner F).card by rw [hcard]; decide)
  have hle := K.card_point_block_inf B C (K.mem_inner.mp hB).1 (K.mem_inner.mp hC).1 hBC
  exact Finset.card_le_one.mp hle x
    (mem_points.mpr ⟨hx.2.1, hx.2.2.2 B hB, hx.2.2.2 C hC⟩) y
    (mem_points.mpr ⟨hy.2.1, hy.2.2.2 B hB, hy.2.2.2 C hC⟩)

/-- At equality the foci span every hyperplane containing them. -/
theorem foci_span_eq_flat (hV : Module.finrank Binary V = 6) (h41 : K.nonfocal.card = 41)
    {F : Submodule Binary V} (hF : dim F = 5) (hcontained : K.foci ⊆ points F) :
    Submodule.span Binary (K.foci : Set V) = F := by
  let : Module.Finite Binary V := Module.Finite.of_finite
  have hle : Submodule.span Binary (K.foci : Set V) ≤ F :=
    Submodule.span_le.mpr fun _ hx => (mem_points.mp (hcontained hx)).2
  have hproper : Submodule.span Binary (K.foci : Set V) ≠ ⊤ := by
    intro he
    have ht := top_unique (he ▸ hle)
    rw [ht] at hF
    change Module.finrank Binary (⊤ : Submodule Binary V) = 5 at hF
    rw [finrank_top, hV] at hF
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle ((K.focus_span_dim_at_equality hV h41 hproper).trans hF.symm)

/-- The focal hyperplanes induce an alternating form on their span. -/
theorem focal_form (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} (hcontained : K.foci ⊆ points F)
    (hspan : Submodule.span Binary (K.foci : Set V) = F) :
    ∃ b : LinearMap.BilinForm Binary F, b.IsAlt ∧
      ∀ {G : Submodule Binary V} {x : F}, K.Focus G x.val →
        ∀ z : F, b x z = 0 ↔ z.val ∈ G := by
  classical
  let s : Set F := {x | x.val ∈ K.foci}
  have hs : Submodule.span Binary s = ⊤ := by
    apply Submodule.map_injective_of_injective F.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    refine Eq.trans (congrArg (Submodule.span Binary) ?_) hspan
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, (mem_points.mp (hcontained hx)).2⟩, hx, rfl⟩
  have hex (x : s) : ∃ G, K.Focus G x.val.val := (Finset.mem_filter.mp x.property).2
  choose G hG using hex
  choose a ha hker using fun x : s => exists_hyperplane_functional hV (hG x).1
  have hzero (x : s) (z : V) : a x z = 0 ↔ z ∈ G x := by
    change z ∈ LinearMap.ker (a x) ↔ _
    rw [hker]
  have hsym (x y : s) : ((a x).comp F.subtype) y.val = ((a y).comp F.subtype) x.val := by
    apply binary_eq_of_zero_iff
    change a x y.val.val = 0 ↔ a y x.val.val = 0
    rw [hzero, hzero, K.focus_mem_iff_common_block hV (hG x) (hG y).2.1,
      K.focus_mem_iff_common_block hV (hG y) (hG x).2.1]
    simp only [and_comm]
  have hdiag (x : s) : ((a x).comp F.subtype) x.val = 0 :=
    (hzero x _).mpr (hG x).2.2.1
  obtain ⟨b, hb, hba⟩ := alternating_of_spanning_functionals hs
    (fun x => (a x).comp F.subtype) hsym hdiag
  refine ⟨b, hb, ?_⟩
  intro T x hx z
  have hxs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨T, hx⟩⟩
  have h := hba ⟨x, hxs⟩
  change b x = _ at h
  rw [h]
  change a ⟨x, hxs⟩ z.val = 0 ↔ z.val ∈ T
  rw [hzero, K.focus_flat_unique hV (hG ⟨x, hxs⟩) hx]

end Section
end Kurz42
end

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V) (hV : Module.finrank Binary V = 6)

theorem mem_foci_iff {x : V} : x ∈ K.foci ↔ ∃ F, K.Focus F x := by
  simp [foci]

theorem foci_subset_points_span : K.foci ⊆ points (Submodule.span Binary (K.foci : Set V)) := by
  intro x hx
  obtain ⟨F, hF⟩ := K.mem_foci_iff.mp hx
  exact mem_points.mpr ⟨hF.2.1, Submodule.subset_span hx⟩

include hV in
theorem card_foci_add_nonfocal : K.foci.card + K.nonfocal.card = 63 := by
  have hsub : K.foci ⊆ points ⊤ :=
    K.foci_subset_points_span.trans (points_mono le_top)
  rw [nonfocal, Finset.card_sdiff_of_subset hsub, Nat.add_sub_of_le (Finset.card_le_card hsub),
    card_points, show dim (⊤ : Submodule Binary V) = _ from finrank_top Binary V, hV]
  decide

include hV in
theorem focus_span_dim_of_large_proper (hlarge : 22 ≤ K.foci.card)
    (hproper : Submodule.span Binary (K.foci : Set V) ≠ ⊤) :
    dim (Submodule.span Binary (K.foci : Set V)) = 5 := by
  let F := Submodule.span Binary (K.foci : Set V)
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (show F ≤ (⊤ : Submodule Binary V) from le_top) hproper)
  change dim F < dim (⊤ : Submodule Binary V) at hlt
  rw [show dim (⊤ : Submodule Binary V) = _ from finrank_top Binary V, hV] at hlt
  have hc := Finset.card_le_card K.foci_subset_points_span
  rw [card_points] at hc
  change K.foci.card ≤ 2 ^ dim F - 1 at hc
  change dim F = 5
  by_contra hne
  have hd : dim F ≤ 4 := by omega
  have hp : 2 ^ dim F ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hd
  omega

include hV in
private theorem hyperplane_inf_dim {F G : Submodule Binary V}
    (hF : dim F = 5) (hG : dim G = 5) (hne : F ≠ G) : dim (F ⊓ G) = 4 := by
  have hlt : F < F ⊔ G := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    have hGF : G ≤ F := he ▸ le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_le hGF (show dim F ≤ dim G by rw [hF, hG])).symm
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  have hu : dim (F ⊔ G) ≤ Module.finrank Binary V := Submodule.finrank_le _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq F G
  change dim F < dim (F ⊔ G) at hl
  change dim (F ⊔ G) + dim (F ⊓ G) = dim F + dim G at hsum
  omega

theorem block_inf_in_hyperplane {F B C : Submodule Binary V}
    (hF : dim F = 5) (hB : B ∈ K.inner F) (hC : C ∈ K.inner F) (hne : B ≠ C) :
    dim (B ⊓ C) = 1 := by
  obtain ⟨hBk, hBF⟩ := K.mem_inner.mp hB
  obtain ⟨hCk, hCF⟩ := K.mem_inner.mp hC
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq B C
  change dim (B ⊔ C) + dim (B ⊓ C) = dim B + dim C at hsum
  have hle : dim (B ⊔ C) ≤ dim F := Submodule.finrank_mono (sup_le hBF hCF)
  have hb := K.block_dim B hBk
  have hc := K.block_dim C hCk
  have hp := K.packing B hBk C hCk hne
  omega

theorem eq_of_two_points_of_inf_dim_le_one {B C : Submodule Binary V} {x y : V}
    (hd : dim (B ⊓ C) ≤ 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxB : x ∈ B) (hxC : x ∈ C) (hyB : y ∈ B) (hyC : y ∈ C) : x = y := by
  have hc : (points (B ⊓ C)).card ≤ 1 := by
    rw [card_points]
    interval_cases dim (B ⊓ C) <;> decide
  exact Finset.card_le_one.mp hc x (mem_points.mpr ⟨hx, hxB, hxC⟩)
    y (mem_points.mpr ⟨hy, hyB, hyC⟩)

include hV in
theorem focus_point_unique {F : Submodule Binary V} {x y : V}
    (hx : K.Focus F x) (hy : K.Focus F y) : x = y := by
  obtain ⟨B, hB, C, hC, hne⟩ := Finset.one_lt_card.mp
    (show 1 < (K.inner F).card by rw [(K.card_inner_outer hV hx.1).1]; decide)
  exact eq_of_two_points_of_inf_dim_le_one
    (K.packing B (K.mem_inner.mp hB).1 C (K.mem_inner.mp hC).1 hne) hx.2.1 hy.2.1
    (hx.2.2.2 B hB) (hx.2.2.2 C hC) (hy.2.2.2 B hB) (hy.2.2.2 C hC)

private theorem block_eq_in_dim_four {S B C : Submodule Binary V} (hS : dim S ≤ 4)
    (hB : B ∈ K.blocks) (hC : C ∈ K.blocks) (hBS : B ≤ S) (hCS : C ≤ S) : B = C := by
  by_contra hne
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq B C
  change dim (B ⊔ C) + dim (B ⊓ C) = dim B + dim C at hsum
  have hle : dim (B ⊔ C) ≤ dim S := Submodule.finrank_mono (sup_le hBS hCS)
  have hp := K.packing B hB C hC hne
  have hb := K.block_dim B hB
  have hc := K.block_dim C hC
  omega

include hV in
private theorem focus_hyperplane_unique {F G : Submodule Binary V} {x : V}
    (hF : K.Focus F x) (hG : K.Focus G x) : F = G := by
  by_contra hne
  have hd := hyperplane_inf_dim hV hF.1 hG.1 hne
  have he := (K.focus_blocks_inner hV hF).symm.trans (K.focus_blocks_inner hV hG)
  obtain ⟨B, hB, C, hC, hn⟩ := Finset.one_lt_card.mp
    (show 1 < (K.inner F).card by rw [(K.card_inner_outer hV hF.1).1]; decide)
  exact hn (K.block_eq_in_dim_four (hd.le)
    (K.mem_inner.mp hB).1 (K.mem_inner.mp hC).1
    (le_inf (K.mem_inner.mp hB).2 (K.mem_inner.mp (he ▸ hB)).2)
    (le_inf (K.mem_inner.mp hC).2 (K.mem_inner.mp (he ▸ hC)).2))

include hV in
theorem mem_focus_iff_common_block {F : Submodule Binary V} {q x : V}
    (hq : K.Focus F q) (hx : x ≠ 0) :
    x ∈ F ↔ ∃ B ∈ K.blocks, q ∈ B ∧ x ∈ B := by
  constructor
  · intro hxf
    by_cases he : x = q
    · obtain ⟨B, hB⟩ := Finset.card_pos.mp
        (show 0 < (K.inner F).card by rw [(K.card_inner_outer hV hq.1).1]; decide)
      exact ⟨B, (K.mem_inner.mp hB).1, hq.2.2.2 B hB, he ▸ hq.2.2.2 B hB⟩
    · have hxp : x ∈ (points F).erase q :=
        Finset.mem_erase.mpr ⟨he, mem_points.mpr ⟨hx, hxf⟩⟩
      rw [← K.focus_inner_cover hV hq] at hxp
      obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hxp
      exact ⟨B, (K.mem_inner.mp hB).1, hq.2.2.2 B hB,
        (mem_points.mp (Finset.mem_erase.mp hxB).2).2⟩
  · rintro ⟨B, hB, hqB, hxB⟩
    have hBi : B ∈ K.blocks.filter (q ∈ ·) := Finset.mem_filter.mpr ⟨hB, hqB⟩
    rw [K.focus_blocks_inner hV hq] at hBi
    exact (K.mem_inner.mp hBi).2 hxB

include hV in
private theorem focus_incidence_symmetric {F G : Submodule Binary V} {q r : V}
    (hq : K.Focus F q) (hr : K.Focus G r) : r ∈ F ↔ q ∈ G := by
  rw [K.mem_focus_iff_common_block hV hq hr.2.1, K.mem_focus_iff_common_block hV hr hq.2.1]
  constructor <;> rintro ⟨B, hB, hqB, hrB⟩ <;> exact ⟨B, hB, hrB, hqB⟩

end Kurz42.Section
end

section
open scoped BigOperators Classical
open LinearMap (BilinForm)

namespace Kurz42

section Extend

variable {W : Type*} [AddCommGroup W] [Module Binary W]

/-- Symmetric pairings of prescribed rows on a spanning set determine an alternating form. -/
private theorem exists_alternating_of_spanning_rows (s : Set W)
    (hs : Submodule.span Binary s = ⊤)
    (row : s → W →ₗ[Binary] Binary)
    (hsymm : ∀ x y : s, row x y = row y x)
    (hself : ∀ x : s, row x x = 0) :
    ∃ b : BilinForm Binary W, b.IsAlt ∧ ∀ x : s, b x = row x := by
  let e := Module.Basis.ofSpan (K := Binary) hs.ge
  have he := Module.Basis.ofSpan_subset (K := Binary) hs.ge
  let t (i : _) : s := ⟨e i, he (Set.mem_range_self i)⟩
  let b : BilinForm Binary W := e.constr Binary (fun i => row (t i))
  have hb (i : _) : b (e i) = row (t i) := e.constr_basis Binary _ i
  have hrow (x : s) : b.flip x = row x := by
    apply e.ext
    intro i
    change b (e i) x = row x (e i)
    rw [hb]
    exact hsymm (t i) x
  have hflip : b.flip = b := by
    apply e.ext
    intro i
    exact (hrow (t i)).trans (hb i).symm
  refine ⟨b, ?_, fun x => hflip ▸ hrow x⟩
  have hdiag : ∀ w ∈ Submodule.span Binary s, b w w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rw [← hflip, hrow ⟨x, hx⟩]
      exact hself ⟨x, hx⟩
    | zero => simp
    | add x y hx hy ix iy =>
      have hxy : b y x = b x y := DFunLike.congr_fun (DFunLike.congr_fun hflip x) y
      simp only [map_add, LinearMap.add_apply, ix, iy, zero_add, add_zero, hxy, binary_add_self]
    | smul a x hx ih =>
      simp [ih]
  exact fun w => hdiag w (hs ▸ Submodule.mem_top)

end Extend

namespace Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

theorem exists_focus_functional (hV : Module.finrank Binary V = 6)
    {G : Submodule Binary V} (hG : dim G = 5) :
    ∃ f : V →ₗ[Binary] Binary, LinearMap.ker f = G := by
  have hproper : G < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    have hd : dim (⊤ : Submodule Binary V) = 6 := (finrank_top Binary V).trans hV
    rw [he, hd] at hG
    contradiction
  obtain ⟨f, hf, hle⟩ := G.exists_le_ker_of_lt_top hproper
  refine ⟨f, Submodule.eq_of_le_of_finrank_le hle ?_ |>.symm⟩
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change dim (LinearMap.ker f) ≤ dim G
  change dim (LinearMap.ker f) + 1 = Module.finrank Binary V at hk
  omega

variable (K : Section V) (hV : Module.finrank Binary V = 6)

include hV in
/-- The focal hyperplanes induce the alternating form on any subspace spanned by all foci. -/
theorem exists_focal_form {F : Submodule Binary V}
    (hF : Submodule.span Binary (K.foci : Set V) = F) :
    ∃ b : BilinForm Binary F, b.IsAlt ∧
      ∀ (x : F) (G : Submodule Binary V), K.Focus G x →
        ∀ y : F, b x y = 0 ↔ (y : V) ∈ G := by
  let s : Set F := {x | (x : V) ∈ K.foci}
  have hs : Submodule.span Binary s = ⊤ := by
    apply Submodule.map_injective_of_injective F.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    convert hF using 2
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hF ▸ Submodule.subset_span hx⟩, hx, rfl⟩
  have hg (x : s) : ∃ G, K.Focus G (x.val : V) := K.mem_foci_iff.mp x.property
  let G (x : s) := (hg x).choose
  have hG (x : s) : K.Focus (G x) (x.val : V) := (hg x).choose_spec
  let a (x : s) := (exists_focus_functional hV (hG x).1).choose
  have ha (x : s) : LinearMap.ker (a x) = G x :=
    (exists_focus_functional hV (hG x).1).choose_spec
  let row (x : s) := (a x).comp F.subtype
  have hrow (x : s) (y : F) : row x y = 0 ↔ (y : V) ∈ G x := by
    change (y : V) ∈ LinearMap.ker (a x) ↔ _
    rw [ha x]
  obtain ⟨b, hb, hbr⟩ := exists_alternating_of_spanning_rows s hs row
    (fun x y => binary_eq_of_zero_iff ((hrow x y).trans
      ((K.focus_incidence_symmetric hV (hG x) (hG y)).trans (hrow y x).symm)))
    (fun x => (hrow x x).mpr (hG x).2.2.1)
  refine ⟨b, hb, ?_⟩
  intro x H hx y
  let p : s := ⟨x, K.mem_foci_iff.mpr ⟨H, hx⟩⟩
  have he : G p = H := K.focus_hyperplane_unique hV (hG p) hx
  change b (p : F) y = 0 ↔ _
  rw [hbr p, hrow p, he]

end Section
end Kurz42
end

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

/-- Every solid through the focus of a beta-flat contains exactly one block. -/
private theorem existsUnique_block_of_focus_solid (K : Section V) (hV : Module.finrank Binary V = 6)
    {F S : Submodule Binary V} {q : V} (hq : K.Focus F q)
    (hS : dim S = 4) (hSF : S ≤ F) (hqS : q ∈ S) :
    ∃! B, B ∈ K.blocks ∧ B ≤ S := by
  classical
  suffices hex : ∃ B, B ∈ K.blocks ∧ B ≤ S by
    obtain ⟨B, hb⟩ := hex
    exact ⟨B, hb, fun C hc => K.block_eq_in_dim_four hS.le hc.1 hb.1 hc.2 hb.2⟩
  by_contra! hn
  let f (B : Submodule Binary V) := (points (B ⊓ S)).erase q
  have hs : (points S).erase q ⊆ (K.inner F).biUnion f := by
    intro x hx
    obtain ⟨hxq, hxp⟩ := Finset.mem_erase.mp hx
    have hxF := points_mono hSF hxp
    have hx' := Finset.mem_erase.mpr ⟨hxq, hxF⟩
    rw [← K.focus_inner_cover hV hq] at hx'
    obtain ⟨B, hBi, hxB⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.mem_biUnion.mpr ⟨B, hBi, Finset.mem_erase.mpr
      ⟨hxq, mem_points.mpr ⟨(mem_points.mp hxp).1,
        (mem_points.mp (Finset.mem_erase.mp hxB).2).2, (mem_points.mp hxp).2⟩⟩⟩
  have hf (B : Submodule Binary V) (hBi : B ∈ K.inner F) : (f B).card ≤ 2 := by
    obtain ⟨hBk, hBF⟩ := K.mem_inner.mp hBi
    have hlt : B ⊓ S < B := lt_of_le_of_ne inf_le_left (fun he =>
      hn B hBk (he ▸ inf_le_right))
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    change dim (B ⊓ S) < dim B at hdim
    rw [K.block_dim B hBk] at hdim
    have hqP : q ∈ points (B ⊓ S) :=
      mem_points.mpr ⟨hq.2.1, hq.2.2.2 B hBi, hqS⟩
    change ((points (B ⊓ S)).erase q).card ≤ 2
    rw [Finset.card_erase_of_mem hqP, card_points]
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show dim (B ⊓ S) ≤ 2 by omega)
    omega
  have hc : ((points S).erase q).card = 14 := by
    rw [Finset.card_erase_of_mem (mem_points.mpr ⟨hq.2.1, hqS⟩), card_points, hS]
    decide
  have hh := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hsum : (∑ B ∈ K.inner F, (f B).card) ≤ 10 := by
    calc
      _ ≤ ∑ _ ∈ K.inner F, (2 : ℕ) := Finset.sum_le_sum hf
      _ = _ := by simp [(K.card_inner_outer hV hq.1).1]
  omega

theorem existsUnique_inner_block_of_focus_other (K : Section V)
    (hV : Module.finrank Binary V = 6) {F G : Submodule Binary V} {q : V}
    (hF : dim F = 5) (hqF : q ∈ F) (hq : K.Focus G q) (hne : F ≠ G) :
    ∃! B, B ∈ K.inner F ∧ q ∈ B := by
  obtain ⟨B, hB, hu⟩ := K.existsUnique_block_of_focus_solid hV hq
    (hyperplane_inf_dim hV hq.1 hF hne.symm) inf_le_left ⟨hq.2.2.1, hqF⟩
  refine ⟨B, ⟨K.mem_inner.mpr ⟨hB.1, hB.2.trans inf_le_right⟩, ?_⟩, ?_⟩
  · exact hq.2.2.2 B (K.mem_inner.mpr ⟨hB.1, hB.2.trans inf_le_left⟩)
  · intro C hC
    have hCi : C ∈ K.blocks.filter (q ∈ ·) :=
      Finset.mem_filter.mpr ⟨(K.mem_inner.mp hC.1).1, hC.2⟩
    rw [K.focus_blocks_inner hV hq] at hCi
    exact hu C ⟨(K.mem_inner.mp hC.1).1,
      le_inf (K.mem_inner.mp hCi).2 (K.mem_inner.mp hC.1).2⟩

end Kurz42.Section
end

section
open LinearMap (BilinForm)
open Submodule
open scoped Classical

namespace Kurz42

theorem bin_zero_or_one (x : Binary) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

section Algebra

variable {W : Type*} [AddCommGroup W] [Module Binary W]

theorem alt_flip_eq (b : BilinForm Binary W) (ha : b.IsAlt) (x y : W) :
    b x y = b y x := binary_eq_of_zero_iff ha.eq_iff

theorem two_plane_of_pairing {b : BilinForm Binary W} (ha : b.IsAlt)
    {x y : W} (hxy : b x y ≠ 0) :
    let P := span Binary ({x, y} : Set W)
    dim P = 2 ∧ (b.restrict P).Nondegenerate := by
  dsimp only
  let P := span Binary ({x, y} : Set W)
  have hbx : b x y = 1 := (bin_zero_or_one _).resolve_left hxy
  have hby : b y x = 1 := (alt_flip_eq b ha y x).trans hbx
  have hz {a c : Binary} : a • x + c • y = 0 → a = 0 ∧ c = 0 := by
    intro h
    have hx := congrArg (fun v => b x v) h
    have hy := congrArg (fun v => b y v) h
    simp [map_add, map_smul, ha.self_eq_zero, hbx, hby] at hx hy
    exact ⟨hy, hx⟩
  constructor
  · have hi : LinearIndependent Binary ![x, y] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      simp [Fin.sum_univ_two] at hg
      fin_cases i
      · exact (hz hg).1
      · exact (hz hg).2
    have hd := finrank_span_eq_card hi
    have hr : Set.range ![x, y] = ({x, y} : Set W) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · intro hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hr] at hd
    exact hd.trans (Fintype.card_fin 2)
  · have hleft : ∀ u : P, (∀ v : P, (b.restrict P) u v = 0) → u = 0 := by
      rintro ⟨u, hu⟩ hh
      obtain ⟨a, c, rfl⟩ := mem_span_pair.mp hu
      have h₁ := hh ⟨x, subset_span (by simp)⟩
      have h₂ := hh ⟨y, subset_span (by simp)⟩
      change b (a • x + c • y) x = 0 at h₁
      change b (a • x + c • y) y = 0 at h₂
      simp [map_add, map_smul, ha.self_eq_zero, hbx, hby, LinearMap.add_apply,
        LinearMap.smul_apply] at h₁ h₂
      apply Subtype.ext
      simp [h₁, h₂]
    exact ⟨hleft, fun u h => hleft u (fun v => (ha.eq_iff).mpr (h v))⟩

theorem nondegenerate_restrict_orthogonal_of_isCompl (b : BilinForm Binary W)
    (ha : b.IsAlt) (hnd : b.Nondegenerate) {P : Submodule Binary W}
    (hp : IsCompl P (b.orthogonal P)) : (b.restrict (b.orthogonal P)).Nondegenerate := by
  have hleft : ∀ u : b.orthogonal P, (∀ v : b.orthogonal P,
      (b.restrict (b.orthogonal P)) u v = 0) → u = 0 := by
    intro u hh
    apply Subtype.ext
    apply hnd.1
    intro v
    have hv : v ∈ P ⊔ b.orthogonal P := hp.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, (ha.eq_iff).mp (u.property p hp), show b u q = 0 from hh ⟨q, hq⟩, add_zero]
  exact ⟨hleft, fun u h => hleft u (fun v => (ha.eq_iff).mpr (h v))⟩

end Algebra

private theorem even_finrank_nondegenerate_aux (n : ℕ) :
    ∀ (W : Type u) [AddCommGroup W] [Module Binary W] [FiniteDimensional Binary W],
      Module.finrank Binary W = n →
      ∀ b : BilinForm Binary W, b.IsAlt → b.Nondegenerate → Even n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hn b ha hnd
    by_cases hzero : n = 0
    · simp [hzero]
    have hex : ∃ x y : W, b x y ≠ 0 := by
      by_contra! h
      have : Subsingleton W := ⟨fun x y => (hnd.1 x (h x)).trans (hnd.1 y (h y)).symm⟩
      exact hzero (hn.symm.trans (Module.finrank_zero_of_subsingleton))
    obtain ⟨x, y, hxy⟩ := hex
    let P := span Binary ({x, y} : Set W)
    obtain ⟨hd, hP⟩ := two_plane_of_pairing ha hxy
    have hp := b.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl hP
    have hh := Submodule.finrank_add_eq_of_isCompl hp
    change dim P + dim (b.orthogonal P) = Module.finrank Binary W at hh
    change dim P = 2 at hd
    rw [hn, hd] at hh
    have he := ih (dim (b.orthogonal P)) (by omega) (b.orthogonal P) rfl
      (b.restrict (b.orthogonal P)) (fun v => ha v)
      (nondegenerate_restrict_orthogonal_of_isCompl b ha hnd hp)
    exact hh ▸ (show Even (2 : ℕ) by decide).add he

private theorem even_finrank_nondegenerate {W : Type*} [AddCommGroup W] [Module Binary W]
    [FiniteDimensional Binary W] {b : BilinForm Binary W} (ha : b.IsAlt) (hnd : b.Nondegenerate) :
    Even (Module.finrank Binary W) :=
  even_finrank_nondegenerate_aux _ W rfl b ha hnd

theorem even_finrank_range_alternating {W : Type*} [AddCommGroup W] [Module Binary W]
    [FiniteDimensional Binary W] {b : BilinForm Binary W} (ha : b.IsAlt) :
    Even (dim b.range) := by
  obtain ⟨P, hp⟩ := Submodule.exists_isCompl b.ker
  have hnd : (b.restrict P).Nondegenerate := by
    have hleft : ∀ x : P, (∀ y : P, (b.restrict P) x y = 0) → x = 0 := by
      intro x hx
      have hk : (x : W) ∈ b.ker := by
        apply LinearMap.mem_ker.mpr
        ext y
        have hy : y ∈ b.ker ⊔ P := hp.sup_eq_top.symm ▸ Submodule.mem_top
        obtain ⟨z, hz, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
        have hz' : b z x = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hz) (x : W)
        simp [map_add, (ha.eq_iff).mpr hz', show b x t = 0 from hx ⟨t, ht⟩]
      exact Subtype.ext ((Submodule.disjoint_def.mp hp.disjoint) (x : W) hk x.property)
    exact ⟨hleft, fun x hx => hleft x (fun y => (ha.eq_iff).mpr (hx y))⟩
  have he := even_finrank_nondegenerate (b := b.restrict P) (fun x => ha x) hnd
  have hr := b.finrank_range_add_finrank_ker
  have hh := Submodule.finrank_add_eq_of_isCompl hp
  change dim b.range + dim b.ker = Module.finrank Binary W at hr
  change dim b.ker + dim P = Module.finrank Binary W at hh
  simpa only [show dim b.range = dim P by omega] using he

end Kurz42
end
