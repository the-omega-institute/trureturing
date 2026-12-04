/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FlatShadows
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FlatShadows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projected outer traces force two missed pairs per exterior point. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.FlatTraces
import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.SymplecticSpreads
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projected outer traces force two missed pairs per exterior point
-/

section
open scoped Classical

namespace Kurz42

universe u

variable {V : Type u} [AddCommGroup V] [Module Binary V] [Fintype V]

/-- The radical quotient of the flat, with its induced alternating form. -/
theorem exists_focal_quotient {F : Submodule Binary V} (hF : dim F = 5)
    {r : V} (hr : r ∈ F) (hr0 : r ≠ 0)
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt)
    (hker : LinearMap.ker (LinearMap.BilinForm.restrict b F) =
      Submodule.span Binary {⟨r, hr⟩}) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module Binary W) (_ : Fintype W)
      (q : V →ₗ[Binary] W) (c : LinearMap.BilinForm Binary W),
      Module.finrank Binary W = 4 ∧ c.IsAlt ∧ LinearMap.ker c = ⊥ ∧
      Function.Surjective (q.comp F.subtype) ∧
      (∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r) ∧
      (∀ x ∈ F, ∀ y ∈ F, c (q x) (q y) = b x y) := by
  let : Module.Finite Binary V := Module.Finite.of_finite
  let cF := LinearMap.BilinForm.restrict b F
  let R := LinearMap.ker cF
  let W := F ⧸ R
  let : Fintype W := Fintype.ofFinite W
  let c₁ : W →ₗ[Binary] F →ₗ[Binary] Binary := R.liftQ cF le_rfl
  have hvanish : R ≤ LinearMap.ker (c₁.flip) := by
    intro x hx
    change c₁.flip x = 0
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := R.mkQ_surjective w
    change b v.val x.val = 0
    exact hb.eq_iff.mp (congrArg (fun l : F →ₗ[Binary] Binary => l v) hx)
  let c : LinearMap.BilinForm Binary W := (R.liftQ c₁.flip hvanish).flip
  have hc (x y : F) : c (R.mkQ x) (R.mkQ y) = b x.val y.val := rfl
  have hR : Module.finrank Binary R = 1 := by
    change Module.finrank Binary (LinearMap.ker (LinearMap.BilinForm.restrict b F)) = 1
    rw [hker, finrank_span_singleton (fun he => hr0 (congrArg Subtype.val he))]
  have hdim := R.finrank_quotient_add_finrank
  change Module.finrank Binary W + Module.finrank Binary R = dim F at hdim
  rw [hF, hR] at hdim
  obtain ⟨p, hp⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  have hp' (x : F) : p x.val = x := congrArg (fun f : F →ₗ[Binary] F => f x) hp
  let q : V →ₗ[Binary] W := R.mkQ.comp p
  have hq (x : F) : q x.val = R.mkQ x := by
    change R.mkQ (p x.val) = _
    rw [hp']
  refine ⟨W, inferInstance, inferInstance, inferInstance, q, c, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨x, rfl⟩ := R.mkQ_surjective u
    exact (hc x x).trans (hb.self_eq_zero x.val)
  · rw [LinearMap.ker_eq_bot]
    intro u v huv
    obtain ⟨x, rfl⟩ := R.mkQ_surjective u
    obtain ⟨y, rfl⟩ := R.mkQ_surjective v
    have hxy : cF x = cF y := by
      ext z
      exact congrArg (fun f : W →ₗ[Binary] Binary => f (R.mkQ z)) huv
    exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' R cF rfl)
      (show c₁ (R.mkQ x) = c₁ (R.mkQ y) from hxy)
  · intro w
    obtain ⟨x, hx⟩ := R.mkQ_surjective w
    exact ⟨x, (hq x).trans hx⟩
  · intro x hx
    rw [show q x = R.mkQ (⟨x, hx⟩ : F) from hq ⟨x, hx⟩]
    change (⟨x, hx⟩ : F) ∈ LinearMap.ker R.mkQ ↔ _
    rw [R.ker_mkQ]
    change (⟨x, hx⟩ : F) ∈ LinearMap.ker (LinearMap.BilinForm.restrict b F) ↔ _
    rw [hker, mem_binary_span_singleton]
    constructor
    · exact Or.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · exact Or.imp (fun he => Subtype.ext he) (fun he => Subtype.ext he)
  · intro x hx y hy
    rw [show q x = R.mkQ (⟨x, hx⟩ : F) from hq ⟨x, hx⟩,
      show q y = R.mkQ (⟨y, hy⟩ : F) from hq ⟨y, hy⟩]
    exact hc ⟨x, hx⟩ ⟨y, hy⟩

variable {W : Type*} [AddCommGroup W] [Module Binary W] [Fintype W]

/-- A nondegenerate alternating form in dimension four gives precisely six
other nonzero points perpendicular to a given nonzero point. -/
private theorem card_other_perpendicular (hW : Module.finrank Binary W = 4)
    (c : LinearMap.BilinForm Binary W) (hc : c.IsAlt) (hker : LinearMap.ker c = ⊥)
    {z : W} (hz : z ≠ 0) : ((points (LinearMap.ker (c z))).erase z).card = 6 := by
  have hn : c z ≠ 0 := by
    intro h
    have hm : z ∈ LinearMap.ker c := h
    exact hz ((Submodule.mem_bot Binary).mp (hker ▸ hm))
  let : Module.Finite Binary W := Module.Finite.of_finite
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [hW] at hd
  have hd' : dim (LinearMap.ker (c z)) = 3 := by
    unfold dim
    omega
  have hm : z ∈ points (LinearMap.ker (c z)) := mem_points.mpr ⟨hz, hc.self_eq_zero z⟩
  rw [Finset.card_erase_of_mem hm, card_points, hd']
  decide

private theorem isotropic_quotient_line_meets_perp_at_most_one
    (hW : Module.finrank Binary W = 4) (c : LinearMap.BilinForm Binary W)
    (hc : c.IsAlt) (hker : LinearMap.ker c = ⊥)
    {L : Submodule Binary W} (hL : dim L = 2) (hiso : ∀ x ∈ L, ∀ y ∈ L, c x y = 0)
    {z : W} (hz : z ∉ L) :
    (((points (LinearMap.ker (c z))).erase z) ∩ points L).card ≤ 1 := by
  let : Module.Finite Binary W := Module.Finite.of_finite
  have hself : c.orthogonal L = L := by
    have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := c) L
    rw [hker, inf_bot_eq, finrank_bot, add_zero, hW] at hd
    change dim L + dim (c.orthogonal L) = 4 at hd
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · exact fun x hx => LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun y hy => hiso y hy x hx)
    · change dim (c.orthogonal L) ≤ dim L
      omega
  have hlt : (LinearMap.ker (c z)) ⊓ L < L := by
    apply lt_of_le_of_ne inf_le_right
    intro he
    have hm : z ∈ c.orthogonal L := LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
      hc.eq_iff.mp ((inf_eq_right.mp he) hy)
    exact hz (hself ▸ hm)
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  change dim (LinearMap.ker (c z) ⊓ L) < dim L at hd
  rw [hL] at hd
  have hle := Finset.card_le_card (show
      (points (LinearMap.ker (c z))).erase z ∩ points L ⊆ points (LinearMap.ker (c z) ⊓ L) by
    rw [points_inf]
    exact Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.Subset.refl _))
  rw [card_points] at hle
  apply hle.trans
  interval_cases dim (LinearMap.ker (c z) ⊓ L) <;> decide

end Kurz42
end

section
open scoped Classical BigOperators

namespace Kurz42

universe u v

variable {V : Type u} [AddCommGroup V] [Module Binary V] [Fintype V]
variable {W : Type v} [AddCommGroup W] [Module Binary W] [Fintype W]
variable {F : Submodule Binary V} {r : V}

theorem quotient_eq_iff (q : V →ₗ[Binary] W)
    (hk : ∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r)
    {x y : V} (hx : x ∈ F) (hy : y ∈ F) : q x = q y ↔ x = y ∨ x = y + r := by
  have he : q x = q y ↔ q (x + y) = 0 := by
    rw [map_add]
    constructor
    · intro h; rw [h, binary_add_self]
    · intro h
      exact add_right_cancel (h.trans (binary_add_self (q y)).symm)
  rw [he, hk (x + y) (F.add_mem hx hy)]
  constructor
  · rintro (h | h)
    · exact Or.inl (add_right_cancel (h.trans (binary_add_self y).symm))
    · right
      apply add_right_cancel (b := y)
      rw [h, add_right_comm, binary_add_self, zero_add]
  · rintro (h | h)
    · exact Or.inl (h.symm ▸ binary_add_self x)
    · right
      rw [h, add_right_comm, binary_add_self, zero_add]

private theorem quotient_dim_map_line (q : V →ₗ[Binary] W)
    (hk : ∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r)
    {L : Submodule Binary V} (hLF : L ≤ F) (hrL : r ∉ L) : dim (L.map q) = dim L := by
  let : Module.Finite Binary V := Module.Finite.of_finite
  let f : L →ₗ[Binary] W := q.comp L.subtype
  have hf : LinearMap.ker f = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    apply (Submodule.mem_bot Binary).mpr
    apply Subtype.ext
    rcases (hk z.val (hLF z.property)).mp hz with h | h
    · exact h
    · exact (hrL (h ▸ z.property)).elim
  have he : LinearMap.range f = L.map q := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h := f.finrank_range_add_finrank_ker
  rw [he, hf, finrank_bot, add_zero] at h
  exact h

omit [Fintype V] [Fintype W] in
private theorem quotient_map_isotropic (q : V →ₗ[Binary] W)
    {b : LinearMap.BilinForm Binary V} {c : LinearMap.BilinForm Binary W}
    (hq : ∀ x ∈ F, ∀ y ∈ F, c (q x) (q y) = b x y)
    {L : Submodule Binary V} (hLF : L ≤ F)
    (hL : ∀ x ∈ L, ∀ y ∈ L, b x y = 0) :
    ∀ x ∈ L.map q, ∀ y ∈ L.map q, c x y = 0 := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
  exact (hq u (hLF hu) v (hLF hv)).trans (hL u hu v hv)

namespace Section

variable (K : Section V)

private theorem outer_projected_line (hV : Module.finrank Binary V = 6)
    (hr : K.Focus F r) {B : Submodule Binary V} (hB : B ∈ K.outer F)
    (q : V →ₗ[Binary] W) (hk : ∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r)
    {b : LinearMap.BilinForm Binary V} (hb : b.IsAlt)
    {c : LinearMap.BilinForm Binary W}
    (hq : ∀ x ∈ F, ∀ y ∈ F, c (q x) (q y) = b x y)
    (htrace : K.traces F = K.isotropicEligible F r b) :
    dim ((B ⊓ F).map q) = 2 ∧ ∀ x ∈ (B ⊓ F).map q, ∀ y ∈ (B ⊓ F).map q, c x y = 0 := by
  have hl : points (B ⊓ F) ∈ K.traces F := Finset.mem_image.mpr ⟨B, hB, rfl⟩
  have hnot : r ∉ B ⊓ F := fun h => K.traces_avoid_focus hV hr hl (mem_points.mpr ⟨hr.2.1, h⟩)
  refine ⟨(quotient_dim_map_line q hk inf_le_right hnot).trans (K.inf_dim_outer hV hr.1 hB), ?_⟩
  rw [htrace] at hl
  have hi := (Finset.mem_filter.mp hl).2
  apply quotient_map_isotropic q hq inf_le_right
  intro x hx y hy
  by_cases hx0 : x = 0
  · rw [hx0]; exact b.zero_left _
  by_cases hy0 : y = 0
  · rw [hy0]; exact b.zero_right _
  by_cases hxy : x = y
  · rw [hxy]; exact hb.self_eq_zero _
  exact hi _ (mem_points.mpr ⟨hx0, hx⟩) _ (mem_points.mpr ⟨hy0, hy⟩) hxy

private theorem quotient_directions_eq {B C : Submodule Binary V}
    (q : V →ₗ[Binary] W) (hk : ∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r)
    (he : (B ⊓ F).map q = (C ⊓ F).map q) : direction F r B = direction F r C := by
  have hh (A D : Submodule Binary V) (he : (A ⊓ F).map q = (D ⊓ F).map q) :
      direction F r A ≤ direction F r D := by
    apply sup_le _ le_sup_right
    intro x hx
    have hxq : q x ∈ (D ⊓ F).map q := he ▸ Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hxq
    have hyD : y ∈ direction F r D := (le_sup_left : D ⊓ F ≤ direction F r D) hy
    have hrD : r ∈ direction F r D :=
      (le_sup_right : Submodule.span Binary {r} ≤ direction F r D) (Submodule.mem_span_singleton_self r)
    exact ((quotient_eq_iff q hk hx.2 hy.2).mp hyx.symm).elim
      (fun h => h.symm ▸ hyD) (fun h => h.symm ▸ Submodule.add_mem _ hyD hrD)
  exact le_antisymm (hh B C he) (hh C B he.symm)

private theorem outer_projected_inj_at_exterior (hV : Module.finrank Binary V = 6)
    (hr : K.Focus F r) (q : V →ₗ[Binary] W)
    (hk : ∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r) {a : V} (ha : a ∈ outside F) :
    Set.InjOn (fun B : Submodule Binary V => (B ⊓ F).map q) ((K.outer F).filter (a ∈ ·) : Set _) := by
  let : Module.Finite Binary V := Module.Finite.of_finite
  intro B hB C hC he
  by_contra hne
  obtain ⟨hBo, haB⟩ := Finset.mem_filter.mp hB
  obtain ⟨hCo, haC⟩ := Finset.mem_filter.mp hC
  have hDir := quotient_directions_eq q hk he
  have hleB : B ⊓ F ≤ direction F r B := le_sup_left
  have hleC : C ⊓ F ≤ direction F r B := hDir.symm ▸
    (show C ⊓ F ≤ direction F r C from le_sup_left)
  have hs := Submodule.finrank_mono (sup_le hleB hleC)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (B ⊓ F) (C ⊓ F)
  change dim ((B ⊓ F) ⊔ (C ⊓ F)) ≤ dim (direction F r B) at hs
  change dim ((B ⊓ F) ⊔ (C ⊓ F)) + dim ((B ⊓ F) ⊓ (C ⊓ F)) =
    dim (B ⊓ F) + dim (C ⊓ F) at hd
  rw [K.outer_direction_dim hV hr hBo] at hs
  rw [K.inf_dim_outer hV hr.1 hBo, K.inf_dim_outer hV hr.1 hCo] at hd
  have hpos : 0 < dim ((B ⊓ F) ⊓ (C ⊓ F)) := by omega
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hz0 : z.val ≠ 0 := fun h => hz (Subtype.ext h)
  have hzpt : z.val ∈ points (B ⊓ C) :=
    mem_points.mpr ⟨hz0, z.property.1.1, z.property.2.1⟩
  obtain ⟨hap, han⟩ := Finset.mem_sdiff.mp ha
  have ha0 := (mem_points.mp hap).1
  have hapt : a ∈ points (B ⊓ C) := mem_points.mpr ⟨ha0, haB, haC⟩
  have hle := K.card_point_block_inf B C (K.mem_outer.mp hBo).1 (K.mem_outer.mp hCo).1 hne
  exact han (Finset.card_le_one.mp hle z.val hzpt a hapt ▸
    mem_points.mpr ⟨hz0, z.property.1.2⟩)

end Section
end Kurz42
end

section
open scoped Classical

namespace Kurz42

universe u v

variable {V : Type u} [AddCommGroup V] [Module Binary V] [Fintype V]
variable {W : Type v} [AddCommGroup W] [Module Binary W] [Fintype W]
variable {F : Submodule Binary V} {r : V}

/-- The no-disjoint-spread consequence of Kurz's Lemma 4.5. -/
private def IsotropicCoversMeet (c : LinearMap.BilinForm Binary W) : Prop :=
  ∀ S T : Finset (Submodule Binary W), S.card ≤ 5 → T.card ≤ 5 →
    (∀ L ∈ S, dim L = 2 ∧ ∀ x ∈ L, ∀ y ∈ L, c x y = 0) →
    (∀ L ∈ T, dim L = 2 ∧ ∀ x ∈ L, ∀ y ∈ L, c x y = 0) →
    S.biUnion points = points ⊤ → T.biUnion points = points ⊤ → ¬ Disjoint S T

omit [Fintype W] in
private theorem quotient_dim_map_plane (q : V →ₗ[Binary] W)
    (hk : ∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r)
    {B : Submodule Binary V} (hBF : B ≤ F) (hrB : r ∈ B) (hr0 : r ≠ 0)
    (hB : dim B = 3) : dim (B.map q) = 2 := by
  let : Module.Finite Binary V := Module.Finite.of_finite
  let f : B →ₗ[Binary] W := q.comp B.subtype
  have hk' : LinearMap.ker f = Submodule.span Binary {⟨r, hrB⟩} := by
    ext x
    rw [mem_binary_span_singleton]
    change q x.val = 0 ↔ _
    rw [hk x.val (hBF x.property)]
    exact ⟨Or.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h),
      Or.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  have he : LinearMap.range f = B.map q := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h := f.finrank_range_add_finrank_ker
  rw [he, hk', finrank_span_singleton (fun he' => hr0 (congrArg Subtype.val he'))] at h
  change dim (B.map q) + 1 = dim B at h
  omega

private theorem pair_mem_of_rep (hr : r ∈ F) {x : V} (hx : x ∈ (points F).erase r) :
    ∀ y ∈ ({x, x + r} : Finset V), y ∈ points F := by
  obtain ⟨hxr, hx0, hxF⟩ := (Finset.mem_erase.mp hx).imp_right mem_points.mp
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with h | h
  · exact h.symm ▸ mem_points.mpr ⟨hx0, hxF⟩
  · rw [h]
    exact mem_points.mpr ⟨fun he => hxr (add_right_cancel (he.trans (binary_add_self r).symm)),
      F.add_mem hxF hr⟩

namespace Section

variable (K : Section V)

set_option maxHeartbeats 800000 in
/-- A missed nonzero quotient point contributes a missed radical pair in the flat. -/
theorem shadow_bound_of_isotropic_covers_meet
    (hV : Module.finrank Binary V = 6) (hr : K.Focus F r)
    (q : V →ₗ[Binary] W) (hW : Module.finrank Binary W = 4)
    (hqsurj : Function.Surjective (q.comp F.subtype))
    (hk : ∀ x ∈ F, q x = 0 ↔ x = 0 ∨ x = r)
    {b : LinearMap.BilinForm Binary V} (hb : b.IsAlt)
    (c : LinearMap.BilinForm Binary W) (hc : c.IsAlt) (hck : LinearMap.ker c = ⊥)
    (hq : ∀ x ∈ F, ∀ y ∈ F, c (q x) (q y) = b x y)
    (hinner : ∀ B ∈ K.inner F, ∀ x ∈ B, ∀ y ∈ B, b x y = 0)
    (htrace : K.traces F = K.isotropicEligible F r b)
    (hspread : IsotropicCoversMeet c) :
    ∀ a ∈ outside F, 2 ≤ ((radicalPairs F r).filter
      (fun p => ∀ x ∈ p, a ∉ K.neighborhood F x)).card := by
  intro a ha
  let I := (K.outer F).filter (a ∈ ·)
  let S := (K.inner F).image (fun B => B.map q)
  let T := I.image (fun B => (B ⊓ F).map q)
  let Ls := T.image points
  let P := points (⊤ : Submodule Binary W)
  have hI : I.card = 5 := by
    have ha0 := (mem_points.mp (Finset.mem_sdiff.mp ha).1).1
    have haF : a ∉ F := fun h => (Finset.mem_sdiff.mp ha).2 (mem_points.mpr ⟨ha0, h⟩)
    have he : I = K.blocks.filter (a ∈ ·) := by
      ext B
      simp only [I, Finset.mem_filter, K.mem_outer]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hBF => haF (hBF h.2)⟩, h.2⟩⟩
    rw [he, K.regular a ha0]
  have hS (L : Submodule Binary W) (hL : L ∈ S) :
      dim L = 2 ∧ ∀ x ∈ L, ∀ y ∈ L, c x y = 0 := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    have hBF := (K.mem_inner.mp hB).2
    exact ⟨quotient_dim_map_plane q hk hBF (hr.2.2.2 B hB) hr.2.1
      (K.block_dim B (K.mem_inner.mp hB).1),
      quotient_map_isotropic q hq hBF (hinner B hB)⟩
  have hT (L : Submodule Binary W) (hL : L ∈ T) :
      dim L = 2 ∧ ∀ x ∈ L, ∀ y ∈ L, c x y = 0 := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    exact K.outer_projected_line hV hr (Finset.mem_filter.mp hB).1 q hk hb hq htrace
  have hScover : S.biUnion points = P := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨L, _, hL⟩ := Finset.mem_biUnion.mp hz
      exact points_mono le_top hL
    · intro z hz
      have hz0 := (mem_points.mp hz).1
      obtain ⟨x, hx⟩ := hqsurj z
      change q x.val = z at hx
      have hx0 : x.val ≠ 0 := fun h => hz0 (by simpa [h] using hx.symm)
      have hxr : x.val ≠ r := fun h =>
        hz0 (hx.symm.trans ((hk x.val x.property).mpr (Or.inr h)))
      obtain ⟨B, hB, hxB⟩ := K.inner_exists_mem hV hr
        (Finset.mem_erase.mpr ⟨hxr, mem_points.mpr ⟨hx0, x.property⟩⟩)
      exact Finset.mem_biUnion.mpr ⟨B.map q, Finset.mem_image.mpr ⟨B, hB, rfl⟩,
        mem_points.mpr ⟨hz0, Submodule.mem_map.mpr ⟨x.val, hxB, hx⟩⟩⟩
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro L hLS hLT
    obtain ⟨B, hB, eB⟩ := Finset.mem_image.mp hLS
    obtain ⟨C, hC, eC⟩ := Finset.mem_image.mp hLT
    have hCo := (Finset.mem_filter.mp hC).1
    have hElig := K.mem_eligibleLines.mp (K.traces_eligible hV hr
      (Finset.mem_image.mpr ⟨C, hCo, rfl⟩))
    apply hElig.2.2 B hB
    intro x hx
    obtain ⟨hx0, hxC, hxF⟩ := mem_points.mp hx
    have hm : q x ∈ B.map q := (eC.trans eB.symm) ▸ Submodule.mem_map.mpr ⟨x, ⟨hxC, hxF⟩, rfl⟩
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hm
    have hxy := (quotient_eq_iff q hk hxF ((K.mem_inner.mp hB).2 hy)).mp he.symm
    exact mem_points.mpr ⟨hx0,
      hxy.elim (fun h => h.symm ▸ hy) (fun h => h.symm ▸ B.add_mem hy (hr.2.2.2 B hB))⟩
  have hTc : T.card = 5 := by
    rw [Finset.card_image_of_injOn (K.outer_projected_inj_at_exterior hV hr q hk ha), hI]
  have hLc : Ls.card = 5 := by
    have hinj : Function.Injective (points : Submodule Binary W → Finset W) := by
      intro B C he
      ext z
      by_cases hz : z = 0
      · simp [hz]
      · exact ⟨fun h => (mem_points.mp (he ▸ mem_points.mpr ⟨hz, h⟩)).2,
          fun h => (mem_points.mp (he.symm ▸ mem_points.mpr ⟨hz, h⟩)).2⟩
    rw [Finset.card_image_of_injective T hinj, hTc]
  have hcontra : Ls.biUnion id ≠ P := by
    intro he
    have hSc : S.card ≤ 5 := Finset.card_image_le.trans_eq (K.card_inner_outer hV hr.1).1
    apply hspread S T hSc hTc.le hS hT hScover _ hdis
    ext z
    constructor
    · intro hz
      obtain ⟨L, _, hL⟩ := Finset.mem_biUnion.mp hz
      exact points_mono le_top hL
    · intro hz
      have hz' : z ∈ Ls.biUnion id := he.symm ▸ hz
      obtain ⟨l, hl, hzl⟩ := Finset.mem_biUnion.mp hz'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_biUnion.mpr ⟨L, hL, hzl⟩
  let perp := fun z => (points (LinearMap.ker (c z))).erase z
  have hmiss := projected_shadow_misses_at_least_two P Ls perp hLc
    (by
      intro l hl
      obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hl
      exact points_mono le_top) hcontra
    (by
      intro z hz
      exact ⟨card_other_perpendicular hW c hc hck (mem_points.mp hz).1,
        (Finset.erase_subset _ _).trans (points_mono le_top), Finset.notMem_erase _ _⟩)
    (by
      intro z hz l hl hzl
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hl
      exact isotropic_quotient_line_meets_perp_at_most_one hW c hc hck (hT L hL).1 (hT L hL).2
        (fun h => hzl (mem_points.mpr ⟨(mem_points.mp hz).1, h⟩)))
  apply hmiss.trans
  let missing := P \ Ls.biUnion id
  let pairs := (radicalPairs F r).filter (fun p => ∀ x ∈ p, a ∉ K.neighborhood F x)
  have hrep (z : missing) : ∃ x ∈ (points F).erase r, q x = z.val := by
    have hz0 := (mem_points.mp (Finset.mem_sdiff.mp z.property).1).1
    obtain ⟨x, hx⟩ := hqsurj z.val
    change q x.val = z.val at hx
    have hx0 : x.val ≠ 0 := fun h => hz0 (by simpa [h] using hx.symm)
    have hxr : x.val ≠ r := fun h =>
      hz0 (hx.symm.trans ((hk x.val x.property).mpr (Or.inr h)))
    exact ⟨x.val, Finset.mem_erase.mpr ⟨hxr, mem_points.mpr ⟨hx0, x.property⟩⟩, hx⟩
  choose repr hrep hre using hrep
  have hq_r : q r = 0 := (hk r hr.2.2.1).mpr (Or.inr rfl)
  have hp (z : missing) : ({repr z, repr z + r} : Finset V) ∈ pairs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨repr z, hrep z, rfl⟩, ?_⟩
    intro x hx haO
    have hxp := pair_mem_of_rep hr.2.2.1 (hrep z) x hx
    have hxq : q x = z.val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact hre z
      · rw [h, map_add, hq_r, add_zero]; exact hre z
    have hs := (K.shadow_mem_neighborhood ha hxp).mpr haO
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hs
    apply (Finset.mem_sdiff.mp z.property).2
    apply Finset.mem_biUnion.mpr
    let L := (B ⊓ F).map q
    refine ⟨points L, Finset.mem_image.mpr ⟨L, Finset.mem_image.mpr ⟨B, hB, rfl⟩, rfl⟩, ?_⟩
    exact mem_points.mpr ⟨(mem_points.mp (Finset.mem_sdiff.mp z.property).1).1,
      Submodule.mem_map.mpr ⟨x, (mem_points.mp hxB).2, hxq⟩⟩
  let assign (z : missing) : pairs := ⟨{repr z, repr z + r}, hp z⟩
  have hinj : Function.Injective assign := by
    intro z w h
    apply Subtype.ext
    have hm : repr z ∈ (assign z).val := Finset.mem_insert_self _ _
    rw [h] at hm
    change repr z ∈ ({repr w, repr w + r} : Finset V) at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [← hre z, ← hre w]
    rcases hm with h | h
    · rw [h]
    · rw [h, map_add, hq_r, add_zero]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign hinj

/-- The remaining input for the flat equality case is the dimension-four
isotropic spread obstruction, independent of the section. -/
private theorem no_equality_in_beta_flat_of_spread_obstruction
    (hsp : ∀ (W : Type u) [AddCommGroup W] [Module Binary W] [Fintype W],
      Module.finrank Binary W = 4 → ∀ c : LinearMap.BilinForm Binary W,
      c.IsAlt → LinearMap.ker c = ⊥ → IsotropicCoversMeet c)
    (hV : Module.finrank Binary V = 6) (hr : K.Focus F r)
    (hcontained : K.foci ⊆ points F) : K.nonfocal.card ≠ 41 := by
  intro he
  let : Module.Finite Binary V := Module.Finite.of_finite
  obtain ⟨b, hb, hker, _, hrad, hpol, hinner, hdegree, htraces⟩ :=
    K.exists_rigid_trace_polarity hV he hr hcontained
  have hinter := K.neighborhood_inter_of_rigid_traces hV hr b hb hker hrad hinner htraces
  obtain ⟨W, _, _, _, q, c, hc4, hcalt, hck, hsurj, hqker, hq⟩ :=
    exists_focal_quotient hr.1 hr.2.2.1 hr.2.1 b hb hker
  have hshadow := K.shadow_bound_of_isotropic_covers_meet hV hr q hc4 hsurj hqker hb c
    hcalt hck hq hinner htraces (hsp W hc4 c hcalt hck)
  exact K.no_equality_with_flat_geometry hV hr hcontained b hb hrad hpol hdegree hinter hshadow he

end Section
end Kurz42
end

section
open scoped Classical BigOperators

namespace Kurz42

variable {W : Type*} [AddCommGroup W] [Module Binary W] [Fintype W]

private theorem cover_is_spread (hW : Module.finrank Binary W = 4)
    {S : Finset (Submodule Binary W)} (hn : S.card ≤ 5)
    (hs : ∀ L ∈ S, dim L = 2) (hcover : S.biUnion points = points ⊤) :
    BinarySpread (S.image points) := by
  let pairs := S.sigma (fun L => points L)
  have himage : pairs.image Sigma.snd = S.biUnion points := by
    ext x
    simp [pairs]
  have hpoints : (points (⊤ : Submodule Binary W)).card = 15 := by
    rw [card_points, show dim (⊤ : Submodule Binary W) = _ from finrank_top Binary W, hW]
    decide
  have hcard : pairs.card = S.card * 3 := by
    unfold pairs
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => (3 : ℕ))]
    · simp
    · intro L hL
      rw [card_points, hs L hL]
      decide
  have himageCard : (pairs.image Sigma.snd).card = pairs.card := by
    have hle := Finset.card_image_le (s := pairs) (f := Sigma.snd)
    rw [himage, hcover, hpoints] at hle ⊢
    omega
  have hinj := Finset.card_image_iff.mp himageCard
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hl
    exact isLine_points L (hs L hL)
  · intro a ha b hb hab
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (show a ∈ S.image points from ha)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (show b ∈ S.image points from hb)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hAx : (⟨A, x⟩ : Σ _ : Submodule Binary W, W) ∈ pairs :=
      Finset.mem_sigma.mpr ⟨hA, hx⟩
    have hBx : (⟨B, x⟩ : Σ _ : Submodule Binary W, W) ∈ pairs :=
      Finset.mem_sigma.mpr ⟨hB, hy⟩
    have he := hinj hAx hBx rfl
    exact hab (congrArg (fun p : Σ _ : Submodule Binary W, W => points p.1) he)
  · intro x
    rw [show (S.image points).biUnion id = S.biUnion points by ext y; simp, hcover]
    simp

/-- Two covers of all 15 nonzero points by at most five totally isotropic lines share a line. -/
theorem isotropic_covers_meet_four (hW : Module.finrank Binary W = 4)
    (c : LinearMap.BilinForm Binary W) (hc : c.IsAlt) (hk : LinearMap.ker c = ⊥) :
    IsotropicCoversMeet c := by
  let : Module.Finite Binary W := Module.Finite.of_finite
  have hnd : c.Nondegenerate := by
    have hleft (x : W) (hx : ∀ y, c x y = 0) : x = 0 := by
      have h : x ∈ LinearMap.ker c := LinearMap.mem_ker.mpr (LinearMap.ext hx)
      simpa [hk] using h
    exact ⟨hleft, fun x hx => hleft x (fun y => hc.isRefl y x (hx y))⟩
  intro S T hnS hnT hs ht hSc hTc hd
  have hi (U : Finset (Submodule Binary W))
      (hu : ∀ L ∈ U, dim L = 2 ∧ ∀ x ∈ L, ∀ y ∈ L, c x y = 0) :
      ∀ l ∈ U.image points, IsotropicLine (fun x y => c x y) l := by
    intro l hl
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hl
    exact fun x hx y hy => (hu L hL).2 x (mem_points.mp hx).2 y (mem_points.mp hy).2
  apply symplectic_spreads_four_not_disjoint hW c hc hnd
    (cover_is_spread hW hnS (fun L hL => (hs L hL).1) hSc)
    (cover_is_spread hW hnT (fun L hL => (ht L hL).1) hTc) (hi S hs) (hi T ht)
  apply Finset.disjoint_left.mpr
  intro l hS hT
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨B, hB, he⟩ := Finset.mem_image.mp hT
  have hAB : A = B := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · have hx' : x ∈ points A ↔ x ∈ points B := by rw [he]
      simpa [mem_points, hx] using hx'
  exact Finset.disjoint_left.mp hd hA (hAB.symm ▸ hB)

namespace Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

/-- Equality at 41 is impossible when all foci lie in a β-flat. -/
theorem no_equality_in_beta_flat (K : Section V)
    (hV : Module.finrank Binary V = 6) {F : Submodule Binary V} {r : V}
    (hr : K.Focus F r) (hcontained : K.foci ⊆ points F) :
    K.nonfocal.card ≠ 41 :=
  K.no_equality_in_beta_flat_of_spread_obstruction
    (fun _ _ _ _ hW c hc hk => isotropic_covers_meet_four hW c hc hk) hV hr hcontained

end Section
end Kurz42
end
