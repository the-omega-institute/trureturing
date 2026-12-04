/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SpanningFoci
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SpanningFoci
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A section whose foci span has at least 44 nonfocal points. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.SymplecticSpreads
import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.FocalForms
import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.FocalSpan

/-!
# A section whose foci span has at least 44 nonfocal points
-/

section
open scoped BigOperators Classical
open LinearMap (BilinForm)

namespace Kurz42
namespace Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V) (hV : Module.finrank Binary V = 6)

private noncomputable def solidTraces (F S : Submodule Binary V) : Finset (Finset S) :=
  (K.inner F).image (fun B => points (B.comap S.subtype))

private theorem solid_trace_dim {F S : Submodule Binary V} {r : V} (hr : K.Focus F r)
    (hS : dim S = 4) (hSF : S ≤ F) (hrS : r ∉ S)
    {B : Submodule Binary V} (hB : B ∈ K.inner F) :
    dim (B.comap S.subtype) = 2 := by
  have hBS : ¬ B ≤ S := fun h => hrS (h (hr.2.2.2 B hB))
  have hlt : B ⊓ S < B := lt_of_le_of_ne inf_le_left (fun he => hBS (he ▸ inf_le_right))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hd := K.block_dim B (K.mem_inner.mp hB).1
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq B S
  have hle : dim (B ⊔ S) ≤ dim F := Submodule.finrank_mono (sup_le (K.mem_inner.mp hB).2 hSF)
  have he : dim (B.comap S.subtype) = dim (B ⊓ S) := by
    calc
      dim (B.comap S.subtype) = dim ((B.comap S.subtype).map S.subtype) :=
        (Submodule.finrank_map_subtype_eq S _).symm
      _ = dim (B ⊓ S) := by rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  change dim (B ⊓ S) < dim B at hdim
  change dim (B ⊔ S) + dim (B ⊓ S) = dim B + dim S at hsum
  have hF := hr.1
  omega

include hV in
private theorem solid_traces_spread {F S : Submodule Binary V} {r : V} (hr : K.Focus F r)
    (hS : dim S = 4) (hSF : S ≤ F) (hrS : r ∉ S) :
    BinarySpread (K.solidTraces F S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
    exact isLine_points _ (K.solid_trace_dim hr hS hSF hrS hB)
  · intro l hl m hm hne
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (show l ∈ K.solidTraces F S from hl)
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (show m ∈ K.solidTraces F S from hm)
    have hBC : B ≠ C := fun h => hne (congrArg (fun T => points (T.comap S.subtype)) h)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx0 : (x : V) ≠ 0 := fun h => (mem_points.mp hx).1 (Subtype.ext h)
    have e := eq_of_two_points_of_inf_dim_le_one
      (K.packing B (K.mem_inner.mp hB).1 C (K.mem_inner.mp hC).1 hBC)
      hx0 hr.2.1 (mem_points.mp hx).2 (mem_points.mp hy).2
      (hr.2.2.2 B hB) (hr.2.2.2 C hC)
    exact hrS (e ▸ x.property)
  · intro x
    constructor
    · intro hm
      obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
      exact (mem_points.mp hxl).1
    · intro hx
      have hx' : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
      obtain ⟨B, hB, hrB, hxB⟩ :=
        (K.mem_focus_iff_common_block hV hr hx').mp (hSF x.property)
      have hBi : B ∈ K.blocks.filter (r ∈ ·) := Finset.mem_filter.mpr ⟨hB, hrB⟩
      rw [K.focus_blocks_inner hV hr] at hBi
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨B, hBi, rfl⟩, mem_points.mpr ⟨hx, hxB⟩⟩

private theorem solid_traces_disjoint {F G S : Submodule Binary V} {r t : V}
    (hr : K.Focus F r) (ht : K.Focus G t) (hF : F ≠ G)
    (hS : dim S = 4) (hSF : S ≤ F) (hSG : S ≤ G) (hrS : r ∉ S) (htS : t ∉ S) :
    Disjoint (K.solidTraces F S) (K.solidTraces G S) := by
  apply Finset.disjoint_left.mpr
  intro L hL hL'
  obtain ⟨B, hB, eB⟩ := Finset.mem_image.mp hL
  obtain ⟨C, hC, eC⟩ := Finset.mem_image.mp hL'
  obtain ⟨hBk, hBF⟩ := K.mem_inner.mp hB
  obtain ⟨hCk, hCG⟩ := K.mem_inner.mp hC
  have he : B = C := by
    by_contra hn
    have hLsub : points (B.comap S.subtype) ⊆ points ((B ⊓ C).comap S.subtype) := by
      intro x hx
      have hy : x ∈ points (C.comap S.subtype) := by rwa [eC, ← eB]
      exact mem_points.mpr ⟨(mem_points.mp hx).1, (mem_points.mp hx).2, (mem_points.mp hy).2⟩
    have hle := Finset.card_le_card hLsub
    rw [card_points, K.solid_trace_dim hr hS hSF hrS hB, card_points] at hle
    have hd : dim ((B ⊓ C).comap S.subtype) ≤ dim (B ⊓ C) := by
      exact (Submodule.finrank_map_subtype_eq S _).symm.le.trans
        (Submodule.finrank_mono (Submodule.map_comap_le _ _))
    have hp := Nat.pow_le_pow_right (n := 2) (by decide)
      (hd.trans (K.packing B hBk C hCk hn))
    omega
  have hu (B : Submodule Binary V) (hB : B ∈ K.inner F) : B ⊔ S = F := by
    have hb : ¬ B ≤ S := fun h => hrS (h (hr.2.2.2 B hB))
    have hl : S < B ⊔ S := lt_of_le_of_ne le_sup_right (fun he => hb (he.symm ▸ le_sup_left))
    have hc := Submodule.finrank_lt_finrank_of_lt hl
    change dim S < dim (B ⊔ S) at hc
    apply Submodule.eq_of_le_of_finrank_le (sup_le (K.mem_inner.mp hB).2 hSF)
    change dim F ≤ dim (B ⊔ S)
    have hh := hr.1
    omega
  have hv : C ⊔ S = G := by
    have hc : ¬ C ≤ S := fun h => htS (h (ht.2.2.2 C hC))
    have hl : S < C ⊔ S := lt_of_le_of_ne le_sup_right (fun he => hc (he.symm ▸ le_sup_left))
    have hd := Submodule.finrank_lt_finrank_of_lt hl
    change dim S < dim (C ⊔ S) at hd
    apply Submodule.eq_of_le_of_finrank_le (sup_le hCG hSG)
    change dim G ≤ dim (C ⊔ S)
    have hh := ht.1
    omega
  exact hF ((hu B hB).symm.trans (he ▸ hv))

private theorem solid_traces_isotropic {F S : Submodule Binary V} (b : BilinForm Binary V)
    (hi : ∀ B ∈ K.inner F, b.restrict B = 0) :
    ∀ l ∈ K.solidTraces F S, IsotropicLine (fun (x y : S) => (b.restrict S) x y) l := by
  intro l hl x hx y hy
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
  exact DFunLike.congr_fun (DFunLike.congr_fun (hi B hB) ⟨x, (mem_points.mp hx).2⟩)
    ⟨y, (mem_points.mp hy).2⟩

end Section
end Kurz42
end

section
open scoped BigOperators Classical
open LinearMap (BilinForm)

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V) (hV : Module.finrank Binary V = 6)

private def FocalPolarity (b : BilinForm Binary V) : Prop :=
  ∀ {F r}, K.Focus F r → F = (b r).ker

include hV in
private theorem focal_form_top_nondegenerate_of_ge_seventeen (hlarge : 17 ≤ K.foci.card)
    (b : BilinForm Binary (⊤ : Submodule Binary V)) (ha : b.IsAlt)
    (hpol : ∀ (x : (⊤ : Submodule Binary V)) (G : Submodule Binary V), K.Focus G x →
      ∀ y : (⊤ : Submodule Binary V), b x y = 0 ↔ (y : V) ∈ G) :
    b.Nondegenerate := by
  have hc := K.card_foci_le_rank_top hV b hpol
  have hl : 5 ≤ dim b.range := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (n := 2) (by decide)
      (show dim b.range ≤ 4 by omega)
    omega
  obtain ⟨n, hn⟩ := even_finrank_range_alternating ha
  have hr := b.finrank_range_add_finrank_ker
  have ht : dim (⊤ : Submodule Binary V) = 6 := (finrank_top Binary V).trans hV
  change dim b.range + dim b.ker = dim (⊤ : Submodule Binary V) at hr
  have hk : b.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega : dim b.ker = 0)
  have hleft (x : (⊤ : Submodule Binary V)) (h : ∀ y, b x y = 0) : x = 0 := by
    have hx : x ∈ b.ker := LinearMap.mem_ker.mpr (LinearMap.ext h)
    rw [hk, Submodule.mem_bot] at hx
    exact hx
  exact ⟨hleft, fun x hx => hleft x (fun y => ha.eq_iff.mpr (hx y))⟩

include hV in
private theorem exists_spanning_polarity
    (hspan : Submodule.span Binary (K.foci : Set V) = ⊤)
    (hlarge : 17 ≤ K.foci.card) :
    ∃ b : BilinForm Binary V, b.IsAlt ∧ b.Nondegenerate ∧ K.FocalPolarity b := by
  obtain ⟨b, ha, hpol⟩ := K.exists_focal_form hV hspan
  have hnd := K.focal_form_top_nondegenerate_of_ge_seventeen hV hlarge b ha hpol
  let e := LinearEquiv.ofTop (⊤ : Submodule Binary V) rfl
  refine ⟨BilinForm.congr e b, fun x => ha (e.symm x), hnd.congr e, ?_⟩
  intro F r hr
  ext x
  exact (hpol ⟨r, Submodule.mem_top⟩ F hr ⟨x, Submodule.mem_top⟩).symm

private noncomputable def zeroFoci (b : BilinForm Binary V) : Finset V :=
  K.foci.filter (fun r => ∀ B ∈ K.blocks, r ∈ B → b.restrict B = 0)

include hV in
private theorem focal_block_le_ker {b : BilinForm Binary V} (hp : K.FocalPolarity b)
    {r : V} (hr : r ∈ K.foci) {B : Submodule Binary V} (hB : B ∈ K.blocks) (hrB : r ∈ B) :
    B ≤ (b r).ker := by
  obtain ⟨F, hF⟩ := K.mem_foci_iff.mp hr
  rw [← hp hF]
  have hh : B ∈ K.blocks.filter (r ∈ ·) := Finset.mem_filter.mpr ⟨hB, hrB⟩
  rw [K.focus_blocks_inner hV hF] at hh
  exact (K.mem_inner.mp hh).2

include hV in
private theorem zero_foci_orthogonal {b : BilinForm Binary V} (ha : b.IsAlt)
    (hnd : b.Nondegenerate) (hp : K.FocalPolarity b) :
    ∀ r ∈ K.zeroFoci b, ∀ t ∈ K.zeroFoci b, b r t = 0 := by
  intro r hr t ht
  by_contra hne
  obtain ⟨hrf, hrzero⟩ := Finset.mem_filter.mp hr
  obtain ⟨htf, htzero⟩ := Finset.mem_filter.mp ht
  obtain ⟨F, hF⟩ := K.mem_foci_iff.mp hrf
  obtain ⟨G, hG⟩ := K.mem_foci_iff.mp htf
  let P := Submodule.span Binary ({r, t} : Set V)
  let S := b.orthogonal P
  obtain ⟨hd, hP⟩ := two_plane_of_pairing ha hne
  have hs : dim S = 4 := by
    change dim P = 2 at hd
    change Module.finrank Binary (b.orthogonal P) = 4
    rw [b.finrank_orthogonal hnd, hV]
    change 6 - dim P = 4
    omega
  have hSnd := nondegenerate_restrict_orthogonal_of_isCompl b ha hnd
    (b.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl hP)
  have hSF : S ≤ F := by
    intro x hx
    rw [hp hF]
    exact hx r (Submodule.subset_span (by simp))
  have hSG : S ≤ G := by
    intro x hx
    rw [hp hG]
    exact hx t (Submodule.subset_span (by simp))
  have htF : t ∉ F := by rw [hp hF]; exact hne
  have hrG : r ∉ G := by rw [hp hG]; exact fun h => hne (ha.eq_iff.mpr h)
  have hFG : F ≠ G := fun h => htF (h.symm ▸ hG.2.2.1)
  have hdis := K.solid_traces_disjoint hF hG hFG hs hSF hSG
    (fun h => hrG (hSG h)) (fun h => htF (hSF h))
  have hsp := K.solid_traces_spread hV hF hs hSF (fun h => hrG (hSG h))
  have htp := K.solid_traces_spread hV hG hs hSG (fun h => htF (hSF h))
  exact symplectic_spreads_four_not_disjoint hs (b.restrict S) (fun x => ha x) hSnd hsp htp
    (K.solid_traces_isotropic b (fun B hB => hrzero B (K.mem_inner.mp hB).1 (hF.2.2.2 B hB)))
    (K.solid_traces_isotropic b (fun B hB => htzero B (K.mem_inner.mp hB).1 (hG.2.2.2 B hB))) hdis

include hV in
private theorem dim_span_zero_foci_le_three {b : BilinForm Binary V} (ha : b.IsAlt)
    (hnd : b.Nondegenerate) (hp : K.FocalPolarity b) :
    dim (Submodule.span Binary (K.zeroFoci b : Set V)) ≤ 3 := by
  let S := Submodule.span Binary (K.zeroFoci b : Set V)
  have hS : S ≤ b.orthogonal S := by
    intro x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy => exact K.zero_foci_orthogonal hV ha hnd hp y hy x hx
    | zero_left y hy => simp
    | zero_right x hx => simp
    | add_left x y z hx hy hz ix iy => simp [ix, iy]
    | add_right x y z hx hy hz iy iz => simp [LinearMap.add_apply, iy, iz]
    | smul_left a x y hx hy ih => simp [ih]
    | smul_right a x y hx hy ih => simp [LinearMap.smul_apply, ih]
  have hle : dim S ≤ dim (b.orthogonal S) := Submodule.finrank_mono hS
  have hd : dim (b.orthogonal S) = 6 - dim S := by
    change Module.finrank Binary (b.orthogonal S) = _
    rw [b.finrank_orthogonal hnd, hV]
  change dim S ≤ 3
  omega

end Kurz42.Section
end

section
open scoped BigOperators Classical
open LinearMap (BilinForm)

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V) (hV : Module.finrank Binary V = 6)

private noncomputable def nonIsotropic (b : BilinForm Binary V) : Finset (Submodule Binary V) :=
  K.blocks.filter (fun B => b.restrict B ≠ 0)

private noncomputable def nonIsotropicThrough (b : BilinForm Binary V) (r : V) :
    Finset (Submodule Binary V) := (K.nonIsotropic b).filter (r ∈ ·)

include hV in
private theorem even_nonIsotropicThrough {b : BilinForm Binary V} (ha : b.IsAlt)
    (hnd : b.Nondegenerate) (hp : K.FocalPolarity b) {F : Submodule Binary V} {r : V}
    (hr : K.Focus F r) : Even (K.nonIsotropicThrough b r).card := by
  obtain ⟨t, ht⟩ : ∃ t, b r t ≠ 0 := by
    by_contra! h
    exact hr.2.1 (hnd.1 r h)
  have htr : b t r = 1 := (alt_flip_eq b ha t r).trans ((bin_zero_or_one _).resolve_left ht)
  let P := Submodule.span Binary ({r, t} : Set V)
  let S := b.orthogonal P
  obtain ⟨hd, hP⟩ := two_plane_of_pairing ha ht
  have hS : dim S = 4 := by
    change dim P = 2 at hd
    change Module.finrank Binary (b.orthogonal P) = 4
    rw [b.finrank_orthogonal hnd, hV]
    change 6 - dim P = 4
    omega
  have hSnd := nondegenerate_restrict_orthogonal_of_isCompl b ha hnd
    (b.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl hP)
  have hrP : r ∈ P := Submodule.subset_span (by simp)
  have htP : t ∈ P := Submodule.subset_span (by simp)
  have hSF : S ≤ F := by
    intro x hx
    rw [hp hr]
    exact hx r hrP
  have hrS : r ∉ S := fun h => ht (ha.eq_iff.mp (h t htP))
  let trace (B : Submodule Binary V) := points (B.comap S.subtype)
  have htrace : Set.InjOn trace (K.inner F : Set _) := by
    intro B hB C hC h
    by_contra hne
    have hs : trace B ⊆ points ((B ⊓ C).comap S.subtype) := by
      intro x hx
      have hy : x ∈ trace C := h ▸ hx
      exact mem_points.mpr ⟨(mem_points.mp hx).1, (mem_points.mp hx).2, (mem_points.mp hy).2⟩
    have hle := Finset.card_le_card hs
    change (points (B.comap S.subtype)).card ≤ _ at hle
    rw [card_points, K.solid_trace_dim hr hS hSF hrS hB, card_points] at hle
    have hi := (Submodule.finrank_map_subtype_eq S ((B ⊓ C).comap S.subtype)).symm.le.trans
      (Submodule.finrank_mono (Submodule.map_comap_le _ _))
    have hd := hi.trans (K.packing B (K.mem_inner.mp hB).1 C (K.mem_inner.mp hC).1 hne)
    change dim ((B ⊓ C).comap S.subtype) ≤ 1 at hd
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hd
    omega
  have hiso (B : Submodule Binary V) (hB : B ∈ K.inner F) :
      IsotropicLine (fun (x y : S) => (b.restrict S) x y) (trace B) ↔ b.restrict B = 0 := by
    have hrB := hr.2.2.2 B hB
    have hBr (x : B) : b r x = 0 := by
      have hx := (K.mem_inner.mp hB).2 x.property
      rwa [hp hr] at hx
    constructor
    · intro hi
      ext x y
      let lift (x : B) : V := (x : V) + (b t x) • r
      have hL (x : B) : lift x ∈ S := by
        intro z hz
        obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hz
        have h₁ : b r (lift x) = 0 := by simp [lift, hBr, ha.self_eq_zero]
        have h₂ : b t (lift x) = 0 := by simp [lift, htr, binary_add_self]
        simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h₁, h₂]
      have hLB (x : B) : lift x ∈ B := B.add_mem x.property (B.smul_mem _ hrB)
      have hL0 : b (lift x) (lift y) = 0 := by
        by_cases hx : lift x = 0
        · simp [hx]
        by_cases hy : lift y = 0
        · simp [hy]
        exact hi ⟨lift x, hL x⟩ (mem_points.mpr ⟨fun h => hx (congrArg Subtype.val h), hLB x⟩)
          ⟨lift y, hL y⟩ (mem_points.mpr ⟨fun h => hy (congrArg Subtype.val h), hLB y⟩)
      have hf (x : B) : b x r = 0 := ha.eq_iff.mp (hBr x)
      simpa [lift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hBr, hf, ha.self_eq_zero] using hL0
    · intro hi x hx y hy
      exact DFunLike.congr_fun (DFunLike.congr_fun hi ⟨x, (mem_points.mp hx).2⟩)
        ⟨y, (mem_points.mp hy).2⟩
  have hthrough : K.nonIsotropicThrough b r = (K.inner F).filter (fun B => b.restrict B ≠ 0) := by
    rw [← K.focus_blocks_inner hV hr]
    ext B
    simp only [nonIsotropicThrough, nonIsotropic, Finset.mem_filter]
    tauto
  let selected := (K.nonIsotropicThrough b r).image trace
  have hselected (l : Finset S) : l ∈ selected ↔
      l ∈ K.solidTraces F S ∧ ¬ IsotropicLine (fun x y => (b.restrict S) x y) l := by
    constructor
    · intro hl
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
      rw [hthrough, Finset.mem_filter] at hB
      exact ⟨Finset.mem_image.mpr ⟨B, hB.1, rfl⟩, fun hi => hB.2 ((hiso B hB.1).mp hi)⟩
    · rintro ⟨hl, hi⟩
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image.mpr ⟨B, by rw [hthrough, Finset.mem_filter]
                                        exact ⟨hB, fun hb => hi ((hiso B hB).mpr hb)⟩, rfl⟩
  have hpar := symplectic_spread_parity hS (b.restrict S) (fun x => ha x) hSnd
    (K.solidTraces F S) (K.solid_traces_spread hV hr hS hSF hrS) selected hselected
  have hc : selected.card = (K.nonIsotropicThrough b r).card := by
    apply Finset.card_image_of_injOn
    rw [hthrough]
    exact htrace.mono (Finset.filter_subset _ _)
  rw [hc] at hpar
  exact ZMod.natCast_eq_zero_iff_even.mp hpar

end Kurz42.Section
end

section
open scoped BigOperators Classical
open LinearMap (BilinForm)

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V) (hV : Module.finrank Binary V = 6)

private theorem sum_incidence_cards {A B : Type*} (a : Finset A) (b : Finset B)
    (R : A → B → Prop) :
    ∑ x ∈ a, (b.filter (R x)).card = ∑ y ∈ b, (a.filter (fun x => R x y)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

include hV in
private theorem card_foci_in_nonIsotropic_le_one {b : BilinForm Binary V} (ha : b.IsAlt)
    (hp : K.FocalPolarity b) {B : Submodule Binary V} (hB : B ∈ K.nonIsotropic b) :
    (K.foci.filter (· ∈ B)).card ≤ 1 := by
  obtain ⟨hBk, hBi⟩ := Finset.mem_filter.mp hB
  let : Fintype B := Fintype.ofFinite B
  let a := K.foci.filter (· ∈ B)
  let f (r : a) : B := ⟨r, (Finset.mem_filter.mp r.property).2⟩
  have hf (r : a) : f r ∈ points (b.restrict B).ker := by
    have hr : (r : V) ∈ K.foci := (Finset.mem_filter.mp r.property).1
    obtain ⟨F, hF⟩ := K.mem_foci_iff.mp hr
    refine mem_points.mpr ⟨fun e => hF.2.1 (congrArg Subtype.val e), ?_⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext
      (fun y => K.focal_block_le_ker hV hp hr hBk (f r).property y.property))
  have hc := Fintype.card_le_of_injective
    (fun r : a => (⟨f r, hf r⟩ : points (b.restrict B).ker))
    (fun _ _ he => Subtype.ext (congrArg (fun t : points (b.restrict B).ker =>
      (t.val : V)) he))
  rw [Fintype.card_coe, Fintype.card_coe, card_points] at hc
  have hd := dim_restrict_ker_le_one_of_not_alt_zero b ha B (K.block_dim B hBk) hBi
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hd
  change a.card ≤ 1
  omega

include hV in
private theorem nonIsotropic_incidence_bounds {b : BilinForm Binary V} (ha : b.IsAlt)
    (hnd : b.Nondegenerate) (hp : K.FocalPolarity b) :
    2 * (K.foci.card - (K.zeroFoci b).card) ≤ (K.nonIsotropic b).card ∧
    6 * (K.nonIsotropic b).card ≤ 5 * K.nonfocal.card := by
  let nz := K.foci \ K.zeroFoci b
  have hzs : K.zeroFoci b ⊆ K.foci := Finset.filter_subset _ _
  have hnz (r : V) (hr : r ∈ nz) : 2 ≤ (K.nonIsotropicThrough b r).card := by
    obtain ⟨hrf, hrz⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨F, hF⟩ := K.mem_foci_iff.mp hrf
    have he := K.even_nonIsotropicThrough hV ha hnd hp hF
    have hpos : 0 < (K.nonIsotropicThrough b r).card := by
      by_contra! hn
      apply hrz
      refine Finset.mem_filter.mpr ⟨hrf, ?_⟩
      intro B hB hrB
      by_contra hB'
      exact (Finset.card_pos.mpr
        ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB, hB'⟩, hrB⟩⟩).not_ge hn
    obtain ⟨n, hn⟩ := he
    omega
  have hlow : 2 * nz.card ≤ ∑ r ∈ nz, (K.nonIsotropicThrough b r).card := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hnz
  have hhigh : (∑ B ∈ K.nonIsotropic b, (nz.filter (· ∈ B)).card) ≤
      (K.nonIsotropic b).card := by
    calc
      _ ≤ ∑ _ ∈ K.nonIsotropic b, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro B hB
        have hsub : nz.filter (· ∈ B) ⊆ K.foci.filter (· ∈ B) := by
          intro r hr
          obtain ⟨hnz, hrB⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hnz).1, hrB⟩
        exact (Finset.card_le_card hsub).trans (K.card_foci_in_nonIsotropic_le_one hV ha hp hB)
      _ = _ := by simp
  have hdouble := sum_incidence_cards nz (K.nonIsotropic b) (fun r B => r ∈ B)
  change (∑ r ∈ nz, (K.nonIsotropicThrough b r).card) = _ at hdouble
  constructor
  · rw [← Finset.card_sdiff_of_subset hzs]
    exact hlow.trans (hdouble.trans_le hhigh)
  · have hlocal B (hB : B ∈ K.nonIsotropic b) : 6 ≤ (K.nonfocal.filter (· ∈ B)).card := by
      have hBk := (Finset.mem_filter.mp hB).1
      have hsmall := K.card_foci_in_nonIsotropic_le_one hV ha hp hB
      have he : K.nonfocal.filter (· ∈ B) = points B \ (K.foci.filter (· ∈ B)) := by
        ext r
        simp [nonfocal]
        tauto
      have hs : K.foci.filter (· ∈ B) ⊆ points B := by
        intro r hr
        obtain ⟨hrf, hrB⟩ := Finset.mem_filter.mp hr
        obtain ⟨_, hF⟩ := K.mem_foci_iff.mp hrf
        exact mem_points.mpr ⟨hF.2.1, hrB⟩
      rw [he, Finset.card_sdiff_of_subset hs, card_points, K.block_dim B hBk]
      omega
    have hl : 6 * (K.nonIsotropic b).card ≤
        ∑ B ∈ K.nonIsotropic b, (K.nonfocal.filter (· ∈ B)).card := by
      rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hlocal
    have hh : (∑ r ∈ K.nonfocal, ((K.nonIsotropic b).filter (r ∈ ·)).card) ≤
        5 * K.nonfocal.card := by
      rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro r hr
      have hr0 := (mem_points.mp (Finset.mem_sdiff.mp hr).1).1
      rw [← K.regular r hr0]
      exact Finset.card_le_card (fun _ hB => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1, (Finset.mem_filter.mp hB).2⟩)
    exact hl.trans ((sum_incidence_cards K.nonfocal _ (fun r B => r ∈ B)).symm.trans_le hh)

/-- The blocks incident to at least one of the specified points. -/
private noncomputable def incidentBlocks (a : Finset V) : Finset (Submodule Binary V) :=
  a.biUnion (fun r => K.blocks.filter (r ∈ ·))

private theorem common_blocks_le_one {r t : V} (hr : r ≠ 0) (ht : t ≠ 0)
    (hne : r ≠ t) : (K.blocks.filter (fun B => r ∈ B ∧ t ∈ B)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro B hB C hC
  by_contra hBC
  obtain ⟨hBk, hrB, htB⟩ := Finset.mem_filter.mp hB
  obtain ⟨hCk, hrC, htC⟩ := Finset.mem_filter.mp hC
  exact hne (eq_of_two_points_of_inf_dim_le_one (K.packing B hBk C hCk hBC)
    hr ht hrB hrC htB htC)

private theorem shared_blocks_le {W : Submodule Binary V} (hW : dim W ≤ 3)
    {a : Finset V} (ha : a ⊆ points W) {r : V} (hr : r ∈ points W) (hra : r ∉ a) :
    ((K.blocks.filter (r ∈ ·)) ∩ K.incidentBlocks a).card ≤ min a.card 3 := by
  let shared := (K.blocks.filter (r ∈ ·)) ∩ K.incidentBlocks a
  have hshared (B : Submodule Binary V) (hB : B ∈ shared) :
      B ∈ K.blocks ∧ r ∈ B ∧ ∃ t ∈ a, t ∈ B := by
    obtain ⟨hrB, htB⟩ := Finset.mem_inter.mp hB
    obtain ⟨hk, hrB⟩ := Finset.mem_filter.mp hrB
    obtain ⟨t, ht, htB⟩ := Finset.mem_biUnion.mp htB
    exact ⟨hk, hrB, t, ht, (Finset.mem_filter.mp htB).2⟩
  have hr0 := (mem_points.mp hr).1
  have hra' (t : V) (ht : t ∈ a) : r ≠ t := fun e => hra (e ▸ ht)
  apply le_min
  · let pairBlocks (t : V) := K.blocks.filter (fun B => r ∈ B ∧ t ∈ B)
    have hs : shared ⊆ a.biUnion pairBlocks := by
      intro B hB
      obtain ⟨hk, hrB, t, ht, htB⟩ := hshared B hB
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hk, hrB, htB⟩⟩
    calc
      shared.card ≤ (a.biUnion pairBlocks).card := Finset.card_le_card hs
      _ ≤ ∑ t ∈ a, (pairBlocks t).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ a, (1 : ℕ) := Finset.sum_le_sum fun t ht =>
        K.common_blocks_le_one hr0 (mem_points.mp (ha ht)).1 (hra' t ht)
      _ = a.card := by simp
  · let extras (B : Submodule Binary V) := (points (B ⊓ W)).erase r
    have hsub : shared.biUnion extras ⊆ (points W).erase r := by
      intro x hx
      obtain ⟨B, _, hxB⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hxB
      exact Finset.mem_erase.mpr ⟨hne, points_mono inf_le_right hxB⟩
    have hdis : (shared : Set (Submodule Binary V)).PairwiseDisjoint extras := by
      intro B hB C hC hBC
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx' := Finset.mem_erase.mp hx
      have hy' := Finset.mem_erase.mp hy
      obtain ⟨hBk, hrB, _⟩ := hshared B hB
      obtain ⟨hCk, hrC, _⟩ := hshared C hC
      exact hx'.1 (eq_of_two_points_of_inf_dim_le_one (K.packing B hBk C hCk hBC)
        (mem_points.mp hx'.2).1 hr0 (mem_points.mp hx'.2).2.1 (mem_points.mp hy'.2).2.1 hrB hrC)
    have hextras B (hB : B ∈ shared) : 2 ≤ (extras B).card := by
      obtain ⟨_, hrB, t, ht, htB⟩ := hshared B hB
      obtain ⟨ht0, htW⟩ := mem_points.mp (ha ht)
      have hrt := hra' t ht
      have htr0 : t + r ≠ 0 := by
        intro h
        exact hrt (add_right_cancel (h.trans (show r + r = 0 by
          rw [← two_smul Binary, show (2 : Binary) = 0 by decide, zero_smul]).symm)).symm
      have htE : t ∈ extras B := Finset.mem_erase.mpr ⟨hrt.symm, mem_points.mpr ⟨ht0, htB, htW⟩⟩
      have htrE : t + r ∈ extras B := Finset.mem_erase.mpr
        ⟨fun e => ht0 (add_right_cancel (e.trans (zero_add r).symm)), mem_points.mpr
          ⟨htr0, B.add_mem htB hrB, W.add_mem htW (mem_points.mp hr).2⟩⟩
      exact Finset.one_lt_card.mpr ⟨t, htE, t + r, htrE, fun e => hr0
        (add_left_cancel (e.symm.trans (add_zero t).symm))⟩
    have hlo : shared.card * 2 ≤ (shared.biUnion extras).card := by
      rw [Finset.card_biUnion hdis, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hextras
    have hhi := (Finset.card_le_card hsub)
    rw [Finset.card_erase_of_mem hr, card_points] at hhi
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) hW
    change shared.card ≤ 3
    omega

/-- The first three points contribute at least five, four and three new blocks.
Every further point in the same subspace of dimension at most three contributes at least two. -/
private theorem incident_blocks_lower {W : Submodule Binary V} (hW : dim W ≤ 3)
    (a : Finset V) (ha : a ⊆ points W) :
    2 * a.card + min 3 a.card + min 2 a.card + min 1 a.card ≤ (K.incidentBlocks a).card := by
  induction a using Finset.induction_on with
  | empty => simp [incidentBlocks]
  | @insert r a hr ih =>
    have hrW : r ∈ points W := ha (Finset.mem_insert_self _ _)
    have haW : a ⊆ points W := fun _ h => ha (Finset.mem_insert_of_mem h)
    specialize ih haW
    have he : K.incidentBlocks (insert r a) = (K.blocks.filter (r ∈ ·)) ∪ K.incidentBlocks a := by
      simp [incidentBlocks]
    rw [he, Finset.card_insert_of_notMem hr]
    have hc := Finset.card_union_add_card_inter (K.blocks.filter (r ∈ ·)) (K.incidentBlocks a)
    rw [K.regular r (mem_points.mp hrW).1] at hc
    have hm := K.shared_blocks_le hW haW hrW hr
    omega

include hV in
private theorem nonfocal_ge_44_of_polarity {b : BilinForm Binary V} (ha : b.IsAlt)
    (hnd : b.Nondegenerate) (hp : K.FocalPolarity b) : 44 ≤ K.nonfocal.card := by
  have htotal := K.card_foci_add_nonfocal hV
  obtain ⟨hlo, hhi⟩ := K.nonIsotropic_incidence_bounds hV ha hnd hp
  by_cases hs : (K.zeroFoci b).card ≤ 2
  · omega
  · let W := Submodule.span Binary (K.zeroFoci b : Set V)
    have hW := K.dim_span_zero_foci_le_three hV ha hnd hp
    have hsub : K.zeroFoci b ⊆ points W := by
      intro r hr
      obtain ⟨F, hF⟩ := K.mem_foci_iff.mp (Finset.mem_filter.mp hr).1
      exact mem_points.mpr ⟨hF.2.1, Submodule.subset_span hr⟩
    have hcnt := K.incident_blocks_lower hW (K.zeroFoci b) hsub
    have hdis : Disjoint (K.incidentBlocks (K.zeroFoci b)) (K.nonIsotropic b) := by
      apply Finset.disjoint_left.mpr
      intro B hB hi
      obtain ⟨r, hr, hrB⟩ := Finset.mem_biUnion.mp hB
      obtain ⟨hBk, hrB⟩ := Finset.mem_filter.mp hrB
      exact (Finset.mem_filter.mp hi).2 ((Finset.mem_filter.mp hr).2 B hBk hrB)
    have hu : K.incidentBlocks (K.zeroFoci b) ∪ K.nonIsotropic b ⊆ K.blocks := by
      intro B hb
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨_, _, hrB⟩ := Finset.mem_biUnion.mp hb
        exact (Finset.mem_filter.mp hrB).1
      · exact (Finset.mem_filter.mp hb).1
    have hc := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hdis, K.card_blocks hV] at hc
    omega

include hV in
/-- Theorem 6.10's spanning case, under the abstract section axioms. -/
theorem nonfocal_ge_44_of_spanning
    (hs : Submodule.span Binary (K.foci : Set V) = ⊤) : 44 ≤ K.nonfocal.card := by
  by_contra! hnot
  have ht := K.card_foci_add_nonfocal hV
  obtain ⟨b, ha, hnd, hp⟩ := K.exists_spanning_polarity hV hs (by omega)
  exact (not_le_of_gt hnot) (K.nonfocal_ge_44_of_polarity hV ha hnd hp)

include hV in
/-- If there are at least 22 foci, their span is a beta-flat. -/
theorem focus_span_of_card_ge_22 (hlarge : 22 ≤ K.foci.card) :
    ∃ r, K.Focus (Submodule.span Binary (K.foci : Set V)) r := by
  apply K.focus_of_large_proper_span hV hlarge
  intro hs
  have hb := K.nonfocal_ge_44_of_spanning hV hs
  have ht := K.card_foci_add_nonfocal hV
  omega

end Kurz42.Section
end
