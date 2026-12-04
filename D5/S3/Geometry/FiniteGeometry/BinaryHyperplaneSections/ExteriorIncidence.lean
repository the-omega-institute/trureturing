/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/ExteriorIncidence
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/ExteriorIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rigid traces bound the number of missed radical pairs. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.SectionGeometry

/-!
# Rigid traces bound the number of missed radical pairs
-/

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

omit [Fintype V] in
private theorem add_self₂ (x : V) : x + x = 0 := by
  rw [← two_smul Binary, show (2 : Binary) = 0 by decide, zero_smul]

private theorem add_radical_erase {F : Submodule Binary V} {r x : V}
    (hr : r ∈ F) (hx : x ∈ (points F).erase r) :
    x + r ∈ (points F).erase r := by
  obtain ⟨hne, hxp⟩ := Finset.mem_erase.mp hx
  obtain ⟨h0, hxf⟩ := mem_points.mp hxp
  refine Finset.mem_erase.mpr ⟨?_, mem_points.mpr ⟨?_, F.add_mem hxf hr⟩⟩
  · intro he
    exact h0 (add_right_cancel (show x + r = 0 + r by simpa using he))
  · intro he
    exact hne (add_right_cancel (he.trans (add_self₂ r).symm))

/-- The two-point cosets of the radical on the nonzero quotient points. -/
noncomputable def radicalPairs (F : Submodule Binary V) (r : V) : Finset (Finset V) :=
  ((points F).erase r).image (fun x => {x, x + r})

omit [Fintype V] in
private theorem pair_flip (x r : V) : ({x + r, x + r + r} : Finset V) = {x, x + r} := by
  rw [add_assoc, add_self₂, add_zero]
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

variable [Module.Finite Binary V]

/-- The 41-point equality is impossible in the β-flat case once the remaining
local polarity, isotropic-line degree, and exterior shadow geometry are established. -/
theorem no_equality_with_flat_geometry (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} {r : V} (hr : K.Focus F r)
    (hcontained : K.foci ⊆ points F)
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt)
    (hrad : ∀ z ∈ F, b r z = 0)
    (hpolarity : ∀ {G x}, K.Focus G x → ∀ z ∈ F, b x z = 0 ↔ z ∈ G)
    (hcount : ∀ x ∈ (points F).erase r, degree
      ((K.eligibleLines F r).filter (fun l => ∀ y ∈ l, ∀ z ∈ l, y ≠ z → b y z = 0)) x = 4)
    (hintersection : ∀ x ∈ (points F).erase r,
      (K.neighborhood F x ∩ K.neighborhood F (x + r)).card ≤ 8)
    (hshadow : ∀ a ∈ outside F, 2 ≤ ((radicalPairs F r).filter
      (fun p => ∀ x ∈ p, a ∉ K.neighborhood F x)).card) :
    K.nonfocal.card ≠ 41 := by
  intro h41
  have hn := K.card_nonfocal_in_flat hV hr.1 hcontained h41
  have htraces := K.flat_traces_rigid hV hr b hb hn.le
    (fun hG z hz hzG => (hpolarity hG z hz).mpr hzG) hcount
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
    (card_outside hV hr.1) hn.le ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · rw [hx', add_assoc, add_self₂, add_zero, Finset.union_comm] at ham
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

end Kurz42.Section
end

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

/-- The inverse image of a trace's quotient direction inside the β-flat. -/
noncomputable def direction (F : Submodule Binary V) (r : V) (B : Submodule Binary V) :
    Submodule Binary V := (B ⊓ F) ⊔ Submodule.span Binary {r}

private theorem distinct_blocks_pair (hV : Module.finrank Binary V = 6)
    {F B C : Submodule Binary V} {r x : V} (hr : K.Focus F r)
    (hB : B ∈ K.outer F) (hxB : x ∈ B) (hxrC : x + r ∈ C) : B ≠ C := by
  intro he
  have hrB : r ∈ B := by
    have hsum := B.add_mem hxB (he.symm ▸ hxrC)
    rwa [← add_assoc, add_self₂, zero_add] at hsum
  have hmem : B ∈ K.blocks.filter (r ∈ ·) :=
    Finset.mem_filter.mpr ⟨(K.mem_outer.mp hB).1, hrB⟩
  rw [K.focus_blocks_inner hV hr] at hmem
  exact (K.mem_outer.mp hB).2 (K.mem_inner.mp hmem).2

private theorem same_direction_no_exterior (hV : Module.finrank Binary V = 6)
    {F B C : Submodule Binary V} {r x : V} (hr : K.Focus F r)
    (hB : B ∈ K.outer F) (hC : C ∈ K.outer F) (hxB : x ∈ B) (hxrC : x + r ∈ C)
    (he : direction F r B = direction F r C) :
    Disjoint (points B \ points F) (points C \ points F) := by
  have hne := K.distinct_blocks_pair hV hr hB hxB hxrC
  have hbd := K.inf_dim_outer hV hr.1 hB
  have hcd := K.inf_dim_outer hV hr.1 hC
  have hrank : dim (Submodule.span Binary ({r} : Set V)) = 1 := finrank_span_singleton hr.2.1
  have hdim : dim (direction F r B) ≤ 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (B ⊓ F) (Submodule.span Binary {r})
    change dim (direction F r B) + dim ((B ⊓ F) ⊓ Submodule.span Binary {r}) =
      dim (B ⊓ F) + dim (Submodule.span Binary {r}) at h
    omega
  have hleB : B ⊓ F ≤ direction F r B := le_sup_left
  have hleC : C ⊓ F ≤ direction F r B := he.symm ▸ (show C ⊓ F ≤ direction F r C from le_sup_left)
  have hsup : dim ((B ⊓ F) ⊔ (C ⊓ F)) ≤ dim (direction F r B) :=
    Submodule.finrank_mono (sup_le hleB hleC)
  have hd : dim ((B ⊓ F) ⊔ (C ⊓ F)) + dim ((B ⊓ F) ⊓ (C ⊓ F)) =
      dim (B ⊓ F) + dim (C ⊓ F) := Submodule.finrank_sup_add_finrank_inf_eq (B ⊓ F) (C ⊓ F)
  have hpos : 0 < dim ((B ⊓ F) ⊓ (C ⊓ F)) := by omega
  obtain ⟨z, hz0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hz : (z : V) ∈ (B ⊓ F) ⊓ (C ⊓ F) := z.property
  have hn : (z : V) ≠ 0 := fun h => hz0 (Subtype.ext h)
  have hzp : (z : V) ∈ points (B ⊓ C) := mem_points.mpr ⟨hn, hz.1.1, hz.2.1⟩
  have hzs : (z : V) ∈ points F := mem_points.mpr ⟨hn, hz.1.2⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have ha' := Finset.mem_sdiff.mp ha
  have hap : a ∈ points (B ⊓ C) := mem_points.mpr
    ⟨(mem_points.mp ha'.1).1, (mem_points.mp ha'.1).2,
      (mem_points.mp (Finset.mem_sdiff.mp hb).1).2⟩
  have hcard := K.card_point_block_inf B C (K.mem_outer.mp hB).1 (K.mem_outer.mp hC).1 hne
  exact ha'.2 (Finset.card_le_one.mp hcard a hap (z : V) hzp ▸ hzs)

/-- The overlap estimate follows once the geometric two-by-two direction counts
are known, expressed as the number of unequal-direction pairs of outer blocks. -/
private theorem card_neighborhood_inter_le_different_directions (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} {r x : V} (hr : K.Focus F r) :
    (K.neighborhood F x ∩ K.neighborhood F (x + r)).card ≤
      ((((K.outer F).filter (x ∈ ·)) ×ˢ ((K.outer F).filter (x + r ∈ ·))).filter
        (fun p => direction F r p.1 ≠ direction F r p.2)).card := by
  let S := K.neighborhood F x ∩ K.neighborhood F (x + r)
  let T := (((K.outer F).filter (x ∈ ·)) ×ˢ ((K.outer F).filter (x + r ∈ ·))).filter
    (fun p => direction F r p.1 ≠ direction F r p.2)
  change S.card ≤ T.card
  have has_blocks : ∀ a : S, ∃ BC : T,
      a.val ∈ points BC.val.1 ∧ a.val ∈ points BC.val.2 := by
    intro a
    obtain ⟨ha, ha'⟩ := Finset.mem_inter.mp a.property
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp ha'
    obtain ⟨hBo, hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCo, hxrC⟩ := Finset.mem_filter.mp hC
    have hn : direction F r B ≠ direction F r C := fun he =>
      Finset.disjoint_left.mp (K.same_direction_no_exterior hV hr hBo hCo hxB hxrC he) haB haC
    exact ⟨⟨(B, C), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB, hC⟩, hn⟩⟩,
      (Finset.mem_sdiff.mp haB).1, (Finset.mem_sdiff.mp haC).1⟩
  choose assign ha using has_blocks
  have hi : Function.Injective assign := by
    intro a b he
    obtain ⟨hB, hC⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (assign a).property).1
    obtain ⟨hBo, hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCo, hxrC⟩ := Finset.mem_filter.mp hC
    have hne := K.distinct_blocks_pair hV hr hBo hxB hxrC
    have hcard := K.card_point_block_inf _ _ (K.mem_outer.mp hBo).1 (K.mem_outer.mp hCo).1 hne
    have ham : a.val ∈ points ((assign a).val.1 ⊓ (assign a).val.2) := by
      rw [points_inf]
      exact Finset.mem_inter.mpr (ha a)
    have hbm : b.val ∈ points ((assign a).val.1 ⊓ (assign a).val.2) := by
      rw [he, points_inf]
      exact Finset.mem_inter.mpr (ha b)
    exact Subtype.ext (Finset.card_le_one.mp hcard a ham b hbm)
  simpa using Fintype.card_le_of_injective _ hi

end Kurz42.Section
end

section
open scoped Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

/-- In dimension six the foci are nonzero projective points, and a section with
41 nonfocal points has exactly 22 foci. -/
theorem card_foci_at_equality (K : Section V) (hV : Module.finrank Binary V = 6)
    (h41 : K.nonfocal.card = 41) : K.foci.card = 22 := by
  have hsub : K.foci ⊆ points ⊤ := by
    intro x hx
    obtain ⟨F, hF⟩ := (Finset.mem_filter.mp hx).2
    exact mem_points.mpr ⟨hF.2.1, Submodule.mem_top⟩
  have h63 : (points (⊤ : Submodule Binary V)).card = 63 := by
    rw [card_points, show dim (⊤ : Submodule Binary V) = _ from finrank_top Binary V, hV]
    decide
  rw [nonfocal, Finset.card_sdiff_of_subset hsub, h63] at h41
  omega

end Kurz42.Section
end

section
open scoped BigOperators Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

/-- The traces of the five blocks incident with an exterior point. -/
noncomputable def shadow (F : Submodule Binary V) (a : V) : Finset V :=
  ((K.outer F).filter (a ∈ ·)).biUnion (fun B => points (B ⊓ F))

theorem shadow_mem_neighborhood {F : Submodule Binary V} {a x : V}
    (ha : a ∈ outside F) (hx : x ∈ points F) : x ∈ K.shadow F a ↔ a ∈ K.neighborhood F x := by
  have hae := Finset.mem_sdiff.mp ha
  have hane := (mem_points.mp hae.1).1
  unfold shadow neighborhood
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_points, Submodule.mem_inf, Finset.mem_sdiff]
  constructor
  · rintro ⟨B, ⟨hB, haB⟩, _, hxB, _⟩
    exact ⟨B, ⟨hB, hxB⟩, ⟨hane, haB⟩, fun e => hae.2 (mem_points.mpr e)⟩
  · rintro ⟨B, ⟨hB, hxB⟩, ⟨_, haB⟩, _⟩
    exact ⟨B, ⟨hB, haB⟩, (mem_points.mp hx).1, hxB, (mem_points.mp hx).2⟩

end Kurz42.Section
end

section
open scoped Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V)

/-- Two traces in each of the two permitted directions bound the overlap by eight.
The only incidence hypotheses here concern the directions of the outer blocks. -/
theorem card_neighborhood_inter_le_eight_of_split (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} {r x : V} (hr : K.Focus F r)
    {D₀ D₁ : Submodule Binary V}
    (hchoices : ∀ B ∈ K.outer F, x ∈ B ∨ x + r ∈ B →
      direction F r B = D₀ ∨ direction F r B = D₁)
    (hcounts : ∀ y : V, y = x ∨ y = x + r →
      ∀ D : Submodule Binary V, D = D₀ ∨ D = D₁ →
        (((K.outer F).filter (y ∈ ·)).filter (fun B => direction F r B = D)).card ≤ 2) :
    (K.neighborhood F x ∩ K.neighborhood F (x + r)).card ≤ 8 := by
  let family (y : V) (D : Submodule Binary V) :=
    ((K.outer F).filter (y ∈ ·)).filter (fun B => direction F r B = D)
  let T := (((K.outer F).filter (x ∈ ·)) ×ˢ ((K.outer F).filter (x + r ∈ ·))).filter
    (fun p => direction F r p.1 ≠ direction F r p.2)
  have hs : T ⊆ (family x D₀ ×ˢ family (x + r) D₁) ∪ (family x D₁ ×ˢ family (x + r) D₀) := by
    rintro ⟨B, C⟩ hp
    obtain ⟨hpair, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hB, hC⟩ := Finset.mem_product.mp hpair
    obtain ⟨hBo, hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCo, hxC⟩ := Finset.mem_filter.mp hC
    rcases hchoices B hBo (Or.inl hxB) with hB₀ | hB₁ <;>
      rcases hchoices C hCo (Or.inr hxC) with hC₀ | hC₁
    · exact (hn (hB₀.trans hC₀.symm)).elim
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hB, hB₀⟩, Finset.mem_filter.mpr ⟨hC, hC₁⟩⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hB, hB₁⟩, Finset.mem_filter.mpr ⟨hC, hC₀⟩⟩))
    · exact (hn (hB₁.trans hC₁.symm)).elim
  have h₀ : (family x D₀ ×ˢ family (x + r) D₁).card ≤ 4 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hcounts _ (Or.inl rfl) _ (Or.inl rfl))
      (hcounts _ (Or.inr rfl) _ (Or.inr rfl))
  have h₁ : (family x D₁ ×ˢ family (x + r) D₀).card ≤ 4 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hcounts _ (Or.inl rfl) _ (Or.inr rfl))
      (hcounts _ (Or.inr rfl) _ (Or.inl rfl))
  have hu := Finset.card_union_le (family x D₀ ×ˢ family (x + r) D₁)
    (family x D₁ ×ˢ family (x + r) D₀)
  have hle := (K.card_neighborhood_inter_le_different_directions hV hr).trans
    (Finset.card_le_card hs)
  omega

end Kurz42.Section
end

section
open scoped BigOperators

namespace Kurz42

/-- A five-line projected shadow misses at least two quotient points once
the disjoint-spread case and the six-point perpendicular-plane incidence are known. -/
theorem projected_shadow_misses_at_least_two {P : Type*} [DecidableEq P]
    (points : Finset P) (lines : Finset (Finset P)) (perp : P → Finset P)
    (hl : lines.card = 5) (hsub : ∀ l ∈ lines, l ⊆ points)
    (hspread : lines.biUnion id ≠ points)
    (hperp : ∀ z ∈ points, (perp z).card = 6 ∧ perp z ⊆ points ∧ z ∉ perp z)
    (hmeet : ∀ z ∈ points, ∀ l ∈ lines, z ∉ l → (perp z ∩ l).card ≤ 1) :
    2 ≤ (points \ lines.biUnion id).card := by
  let cover := lines.biUnion id
  have hc : cover ⊆ points := by
    intro x hx
    obtain ⟨l, hll, hxl⟩ := Finset.mem_biUnion.mp hx
    exact hsub l hll hxl
  have hpos : 0 < (points \ cover).card := by
    apply Finset.card_pos.mpr
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hspread (le_antisymm hc (Finset.sdiff_eq_empty_iff_subset.mp he))
  by_contra! hh
  change (points \ cover).card < 2 at hh
  have hc1 : (points \ cover).card = 1 := by omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
  have hz' : z ∈ points \ cover := by rw [hz]; simp
  obtain ⟨hzin, hzout⟩ := Finset.mem_sdiff.mp hz'
  have hd := hperp z hzin
  have hp : perp z ⊆ lines.biUnion (fun l => perp z ∩ l) := by
    intro a ha
    have hap := hd.2.1 ha
    have hac : a ∈ cover := by
      by_contra h
      have hzero := Finset.mem_sdiff.mpr ⟨hap, h⟩
      rw [hz, Finset.mem_singleton] at hzero
      exact hd.2.2 (hzero ▸ ha)
    obtain ⟨l, hll, hal⟩ := Finset.mem_biUnion.mp hac
    exact Finset.mem_biUnion.mpr ⟨l, hll, Finset.mem_inter.mpr ⟨ha, hal⟩⟩
  have hsum : ∑ l ∈ lines, (perp z ∩ l).card ≤ 5 := by
    calc
      _ ≤ ∑ _ ∈ lines, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro l hll
        exact hmeet z hzin l hll (fun hzl => hzout (Finset.mem_biUnion.mpr ⟨l, hll, hzl⟩))
      _ = _ := by simp [hl]
  have hle := (Finset.card_le_card hp).trans Finset.card_biUnion_le
  rw [hd.1] at hle
  omega

end Kurz42
end

section
open scoped Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

/-- If 22 foci have a proper span in dimension six, that span is a hyperplane. -/
theorem focus_span_dim_at_equality (K : Section V) (hV : Module.finrank Binary V = 6)
    (h41 : K.nonfocal.card = 41)
    (hproper : Submodule.span Binary (K.foci : Set V) ≠ ⊤) :
    dim (Submodule.span Binary (K.foci : Set V)) = 5 := by
  let F := Submodule.span Binary (K.foci : Set V)
  have hsub : K.foci ⊆ points F := by
    intro x hx
    obtain ⟨G, hG⟩ := (Finset.mem_filter.mp hx).2
    exact mem_points.mpr ⟨hG.2.1, Submodule.subset_span hx⟩
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (show F ≤ (⊤ : Submodule Binary V) from le_top) hproper)
  change dim F < dim (⊤ : Submodule Binary V) at hlt
  rw [show dim (⊤ : Submodule Binary V) = Module.finrank Binary V from finrank_top Binary V,
    hV] at hlt
  have hc := Finset.card_le_card hsub
  rw [K.card_foci_at_equality hV h41, card_points] at hc
  change dim F = 5
  interval_cases dim F <;> first | rfl | norm_num at hc

end Kurz42.Section
end
