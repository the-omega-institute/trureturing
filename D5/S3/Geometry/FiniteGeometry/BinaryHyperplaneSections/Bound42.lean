/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/Bound42
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/Bound42
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every abstract binary section has at least 42 nonfocal points. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.SpanningFoci
import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.FlatShadows

/-!
# Every abstract binary section has at least 42 nonfocal points
-/

section
open scoped Classical
open LinearMap (BilinForm)

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

private theorem exists_ambient_focal_form_of_large_span (hV : Module.finrank Binary V = 6)
    (hlarge : 22 ≤ K.foci.card) {r : V}
    (hr : K.Focus (Submodule.span Binary (K.foci : Set V)) r) :
    let F := Submodule.span Binary (K.foci : Set V)
    ∃ b : BilinForm Binary V, b.IsAlt ∧
      (b.restrict F).ker = Submodule.span Binary {⟨r, hr.2.2.1⟩} ∧
      (∀ z ∈ F, b r z = 0) ∧
      (∀ {G x}, K.Focus G x → ∀ z ∈ F, b x z = 0 ↔ z ∈ G) := by
  let F := Submodule.span Binary (K.foci : Set V)
  obtain ⟨b, hb, hpol⟩ := K.exists_focal_form (F := F) hV rfl
  obtain ⟨_, hdim⟩ := K.focal_form_rank_four hV hr.1 hlarge K.foci_subset_points_span b hb hpol
  let R := Submodule.span Binary ({⟨r, hr.2.2.1⟩} : Set F)
  have hR : R ≤ b.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain rfl : x = ⟨r, hr.2.2.1⟩ := hx
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => (hpol _ F hr y).mpr y.property)
  have hRdim : dim R = 1 :=
    finrank_span_singleton (fun h => hr.2.1 (congrArg Subtype.val h))
  have hker : b.ker = R := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hR
    change dim b.ker ≤ dim R
    rw [hdim, hRdim]
  obtain ⟨p, hp⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  have hp' (z : F) : p z.val = z :=
    congrArg (fun l : F →ₗ[Binary] F => l z) hp
  let B : BilinForm Binary V := b.compl₁₂ p p
  have hre (x y : F) : B x.val y.val = b x y := by
    change b (p x.val) (p y.val) = b x y
    rw [hp', hp']
  have hrestrict : B.restrict F = b := by
    ext x y
    exact hre x y
  refine ⟨B, fun x => hb (p x), hrestrict.symm ▸ hker, ?_, ?_⟩
  · intro z hz
    exact (hre ⟨r, hr.2.2.1⟩ ⟨z, hz⟩).trans ((hpol _ F hr ⟨z, hz⟩).mpr hz)
  · intro G x hx z hz
    have hxf : x ∈ F := Submodule.subset_span (K.mem_foci_iff.mpr ⟨G, hx⟩)
    exact (hre ⟨x, hxf⟩ ⟨z, hz⟩).symm ▸ (hpol ⟨x, hxf⟩ G hx ⟨z, hz⟩)

private theorem inner_isotropic_of_few_defects (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} {r : V}
    (hr : K.Focus F r) (hdefects : (points F \ K.foci).card ≤ 9)
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt)
    (hker : LinearMap.ker (LinearMap.BilinForm.restrict b F) =
      Submodule.span Binary {⟨r, hr.2.2.1⟩})
    (hrad : ∀ z ∈ F, b r z = 0)
    (hpol : ∀ {G x}, K.Focus G x → ∀ z ∈ F, b x z = 0 ↔ z ∈ G) :
    ∀ B ∈ K.inner F, ∀ y ∈ B, ∀ z ∈ B, b y z = 0 := by
  let S := points F \ K.foci
  have hS : S.card ≤ 9 := hdefects
  have havoid (B : Submodule Binary V) (hB : B ∈ K.inner F)
      (hbad : ¬ ∀ y ∈ B, ∀ z ∈ B, b y z = 0) : (points B).erase r ⊆ S := by
    intro x hx
    obtain ⟨hxr, hxp⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_sdiff.mpr ⟨points_mono (K.mem_inner.mp hB).2 hxp, ?_⟩
    intro hf
    obtain ⟨G, hG⟩ := (Finset.mem_filter.mp hf).2
    exact hbad (inner_isotropic_of_focus hV hr hB hG (mem_points.mp hxp).2 hxr b hb hrad hpol)
  intro B hB
  by_contra! hbad
  obtain ⟨x, hx, y, hy, hxy⟩ := hbad
  have hx0 : x ≠ 0 := fun he => hxy (he.symm ▸ b.zero_left y)
  have hxr : x ≠ r := fun he => hxy (he.symm ▸ hrad y ((K.mem_inner.mp hB).2 hy))
  have hxf := (K.mem_inner.mp hB).2 hx
  let H := F ⊓ LinearMap.ker (b x)
  have hrH : r ∈ H := ⟨hr.2.2.1, hb.eq_iff.mp (hrad x hxf)⟩
  have hd := perp_point_dim_four hr.1 hr.2.2.1 hxf hx0 hxr b hker
  obtain ⟨C, hC, hCH⟩ := K.inner_has_perpendicular_block hV hr (H := H) inf_le_left hrH hd
  have hBC : B ≠ C := fun he => hxy (show y ∈ LinearMap.ker (b x) from (hCH (he ▸ hy)).2)
  have hbadC : ¬ ∀ u ∈ C, ∀ v ∈ C, b u v = 0 := by
    intro hgood
    have hself := inner_self_orthogonal hr.1 hr.2.2.1 (K.mem_inner.mp hC).2
      (K.block_dim C (K.mem_inner.mp hC).1) b hker hr.2.1 hgood
    have hm : (⟨x, hxf⟩ : F) ∈ (LinearMap.BilinForm.restrict b F).orthogonal (C.comap F.subtype) :=
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun z hz => hb.eq_iff.mp (hCH hz).2
    rw [hself] at hm
    exact hBC (K.inner_eq_of_mem hr hB hC hx0 hxr hx hm)
  have hsub := Finset.union_subset (havoid B hB (by push Not; exact ⟨x, hx, y, hy, hxy⟩))
    (havoid C hC hbadC)
  have hle := Finset.card_le_card hsub
  have hcard (D : Submodule Binary V) (hD : D ∈ K.inner F) :
      ((points D).erase r).card = 6 := by
    rw [Finset.card_erase_of_mem ((mem_points (F := D)).mpr ⟨hr.2.1, hr.2.2.2 D hD⟩),
      card_points, K.block_dim D (K.mem_inner.mp hD).1]
    decide
  rw [Finset.card_union_of_disjoint (K.inner_erase_pairwise hr hB hC hBC), hcard B hB,
    hcard C hC] at hle
  omega

private theorem add_radical_erase {F : Submodule Binary V} {r x : V}
    (hr : r ∈ F) (hx : x ∈ (points F).erase r) :
    x + r ∈ (points F).erase r := by
  obtain ⟨hne, hxp⟩ := Finset.mem_erase.mp hx
  obtain ⟨h0, hxf⟩ := mem_points.mp hxp
  refine Finset.mem_erase.mpr ⟨?_, mem_points.mpr ⟨?_, F.add_mem hxf hr⟩⟩
  · intro he
    exact h0 (add_right_cancel (show x + r = 0 + r by simpa using he))
  · intro he
    exact hne (add_right_cancel (he.trans (binary_add_self r).symm))

omit [Fintype V] in
private theorem pair_flip (x r : V) : ({x + r, x + r + r} : Finset V) = {x, x + r} := by
  rw [add_assoc, binary_add_self, add_zero]
  ext p
  simp [or_comm]

omit [Fintype V] in
private theorem pairs_eq_of_common {p x y r : V} (hpx : p ∈ ({x, x + r} : Finset V))
    (hpy : p ∈ ({y, y + r} : Finset V)) :
    ({x, x + r} : Finset V) = {y, y + r} := by
  have hy (a : V) (h : p ∈ ({a, a + r} : Finset V)) :
      ({p, p + r} : Finset V) = {a, a + r} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · rfl
    · exact pair_flip a r
  exact (hy x hpx).symm.trans (hy y hpy)

private theorem pair_geometry {F : Submodule Binary V} {r : V}
    (hr : r ≠ 0) (hrF : r ∈ F) {p : Finset V} (hp : p ∈ radicalPairs F r) :
    p.card = 2 ∧ p ⊆ (points F).erase r := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  have hne : x ≠ x + r := fun he =>
    hr (add_left_cancel (show x + r = x + 0 by simpa using he.symm))
  have hxr := add_radical_erase hrF hx
  constructor
  · simp [Finset.card_insert_of_notMem, hne]
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hx, hxr⟩

private theorem flat_impossible_of_rigid_geometry (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} {r : V} (hr : K.Focus F r)
    (hn : (points F \ K.foci).card ≤ 9)
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt)
    (hrad : ∀ z ∈ F, b r z = 0)
    (hpolarity : ∀ {G x}, K.Focus G x → ∀ z ∈ F, b x z = 0 ↔ z ∈ G)
    (htraces : K.traces F = K.isotropicEligible F r b)
    (hintersection : ∀ x ∈ (points F).erase r,
      (K.neighborhood F x ∩ K.neighborhood F (x + r)).card ≤ 8)
    (hshadow : ∀ a ∈ outside F, 2 ≤ ((radicalPairs F r).filter
      (fun p => ∀ x ∈ p, a ∉ K.neighborhood F x)).card) :
    False := by
  have hiso : ∀ l ∈ K.traces F, ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0 := by
    intro l hl
    rw [htraces] at hl
    exact (Finset.mem_filter.mp hl).2
  let pairs := radicalPairs F r
  have hex : ∀ p : pairs, ∃ x ∈ (points F).erase r, ({x, x + r} : Finset V) = p.val :=
    fun p => Finset.mem_image.mp p.property
  choose rep hrep using hex
  let chosen (p : Finset V) : V := if h : p ∈ pairs then rep ⟨p, h⟩ else 0
  have hreps (p : Finset V) (hp : p ∈ pairs) :
      chosen p ∈ (points F).erase r ∧ ({chosen p, chosen p + r} : Finset V) = p := by
    simpa [chosen, hp] using hrep ⟨p, hp⟩
  let first := fun p => K.neighborhood F (chosen p)
  let second := fun p => K.neighborhood F (chosen p + r)
  refine flat_count_impossible (outside F) pairs id (points F \ K.foci) first second
    (card_outside hV hr.1) hn ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact (pair_geometry hr.2.1 hr.2.2.1 hp).1
  · intro p hp q hq hne
    change Disjoint p q
    apply Finset.disjoint_left.mpr
    intro x hxp hxq
    rw [← (hreps p hp).2] at hxp
    rw [← (hreps q hq).2] at hxq
    exact hne ((hreps p hp).2.symm.trans ((pairs_eq_of_common hxp hxq).trans (hreps q hq).2))
  · intro p hp
    exact ⟨K.neighborhood_subset F _, K.card_neighborhood hV hr (hreps p hp).1⟩
  · intro p hp
    exact ⟨K.neighborhood_subset F _, K.card_neighborhood hV hr
      (add_radical_erase hr.2.2.1 (hreps p hp).1)⟩
  · intro p hp
    exact hintersection _ (hreps p hp).1
  · intro p hp a ha hmiss x hxp
    have hx := (pair_geometry hr.2.1 hr.2.2.1 hp).2 hxp
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, ?_⟩
    intro hxf
    obtain ⟨G, hG⟩ := (Finset.mem_filter.mp hxf).2
    have hd := K.disjoint_neighborhood_of_focal hV hr hG hx b hb hrad
      (fun z hz => (hpolarity hG z hz).mp) hiso
    have hcover : K.neighborhood F x ∪ K.neighborhood F (x + r) = outside F := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset (K.neighborhood_subset F _)
        (K.neighborhood_subset F _))
      rw [Finset.card_union_of_disjoint hd, K.card_neighborhood hV hr hx,
        K.card_neighborhood hV hr (add_radical_erase hr.2.2.1 hx), card_outside hV hr.1]
    apply hmiss
    have ham : a ∈ K.neighborhood F x ∪ K.neighborhood F (x + r) := hcover.symm ▸ ha
    change x ∈ p at hxp
    rw [← (hreps p hp).2, Finset.mem_insert, Finset.mem_singleton] at hxp
    change a ∈ K.neighborhood F (chosen p) ∪ K.neighborhood F (chosen p + r)
    rcases hxp with rfl | hx'
    · exact ham
    · rw [hx', add_assoc, binary_add_self, add_zero, Finset.union_comm] at ham
      exact ham
  · intro a ha
    apply (hshadow a ha).trans
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpm, hpall⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpm, ?_⟩
    intro hu
    rcases Finset.mem_union.mp hu with hfirst | hsecond
    · have hmem : chosen p ∈ p := by
        have hh : chosen p ∈ ({chosen p, chosen p + r} : Finset V) :=
          Finset.mem_insert_self _ _
        exact Eq.mp (congrArg (fun s : Finset V => chosen p ∈ s) (hreps p hpm).2) hh
      exact hpall _ hmem hfirst
    · have hmem : chosen p + r ∈ p := by
        have hh : chosen p + r ∈ ({chosen p, chosen p + r} : Finset V) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Eq.mp (congrArg (fun s : Finset V => chosen p + r ∈ s) (hreps p hpm).2) hh
      exact hpall _ hmem hsecond

/-- Proposition 6.9 in the focal-span case needed for the published bound of 41. -/
private theorem flat_impossible_of_eight_defects (hV : Module.finrank Binary V = 6)
    {r : V} (hr : K.Focus (Submodule.span Binary (K.foci : Set V)) r)
    (hdefects : (points (Submodule.span Binary (K.foci : Set V)) \ K.foci).card ≤ 8) :
    False := by
  let F := Submodule.span Binary (K.foci : Set V)
  have hs := hdefects
  rw [Finset.card_sdiff_of_subset K.foci_subset_points_span, card_points, hr.1] at hs
  have hlarge : 22 ≤ K.foci.card := by omega
  have hn : (points F \ K.foci).card ≤ 9 := hdefects.trans (by decide)
  obtain ⟨b, hb, hker, hrad, hpol⟩ := K.exists_ambient_focal_form_of_large_span hV hlarge hr
  have hi := K.inner_isotropic_of_few_defects hV hr hn b hb hker hrad hpol
  let : Module.Finite Binary V := Module.Finite.of_finite
  have hd := K.eligible_isotropic_degree hV hr b hb hker hi
  have ht := K.flat_traces_rigid hV hr b hb hn
    (fun hg z hz hzg => (hpol hg z hz).mpr hzg) hd
  have hinter := K.neighborhood_inter_of_rigid_traces hV hr b hb hker hrad hi ht
  obtain ⟨W, _, _, _, q, c, hc4, hcalt, hck, hsurj, hqker, hq⟩ :=
    exists_focal_quotient hr.1 hr.2.2.1 hr.2.1 b hb hker
  have hshadow := K.shadow_bound_of_isotropic_covers_meet hV hr q hc4 hsurj hqker hb c
    hcalt hck hq hi ht (isotropic_covers_meet_four hc4 c hcalt hck)
  exact K.flat_impossible_of_rigid_geometry hV hr hn b hb hrad hpol ht hinter hshadow

/-- The published lower bound, under Kurz's abstract section axioms. -/
private theorem nonfocal_ge_41 (hV : Module.finrank Binary V = 6) : 41 ≤ K.nonfocal.card := by
  by_contra! hn
  have htotal := K.card_foci_add_nonfocal hV
  obtain ⟨r, hr⟩ := K.focus_span_of_card_ge_22 hV (by omega)
  apply K.flat_impossible_of_eight_defects hV hr
  rw [Finset.card_sdiff_of_subset K.foci_subset_points_span, card_points, hr.1]
  omega

/-- Problem 8.1 with 42 in place of 41, using the separately verified flat equality case. -/
theorem abstract_section_bound42 : Bound42 V := by
  apply bound42_of_41_spanning_and_22_focus_flat
    (fun K hV => K.nonfocal_ge_41 hV)
    (fun K hV hspan => (show 42 ≤ 44 by decide).trans (K.nonfocal_ge_44_of_spanning hV hspan))
  intro K hV r hr h22
  exact K.no_equality_in_beta_flat hV hr K.foci_subset_points_span
    (by have hc := K.card_foci_add_nonfocal hV; omega)

end Kurz42.Section
end
