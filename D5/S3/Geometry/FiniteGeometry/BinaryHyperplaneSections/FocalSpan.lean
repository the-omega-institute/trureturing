/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FocalSpan
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FocalSpan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A large proper focal span is a beta-flat. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.FocalForms
import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.ExteriorIncidence

/-!
# A large proper focal span is a beta-flat
-/

section
open scoped Classical
open LinearMap (BilinForm)

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]
variable (K : Section V) (hV : Module.finrank Binary V = 6)

include hV in
private theorem card_foci_le_rank_with_complement {F : Submodule Binary V}
    (hsub : K.foci ⊆ points F) (b : BilinForm Binary F)
    (hpol : ∀ (x : F) (G : Submodule Binary V), K.Focus G x →
      ∀ y : F, b x y = 0 ↔ (y : V) ∈ G)
    (z : V) (hz : F ⊔ Submodule.span Binary ({z} : Set V) = ⊤) :
    K.foci.card ≤ 2 ^ dim b.range * 2 := by
  let q (x : K.foci) : F := ⟨x, (mem_points.mp (hsub x.property)).2⟩
  have hG (x : K.foci) : ∃ G, K.Focus G (x : V) := K.mem_foci_iff.mp x.property
  let G (x : K.foci) := (hG x).choose
  have hg (x : K.foci) : K.Focus (G x) (x : V) := (hG x).choose_spec
  let a (x : K.foci) := (exists_focus_functional hV (hg x).1).choose
  have ha (x : K.foci) : LinearMap.ker (a x) = G x :=
    (exists_focus_functional hV (hg x).1).choose_spec
  let f (x : K.foci) : b.range × Binary := (⟨b (q x), ⟨q x, rfl⟩⟩, a x z)
  have hf : Function.Injective f := by
    intro x y he
    have hrows : b (q x) = b (q y) := congrArg (fun t : b.range × Binary => t.1.val) he
    have hz' : a x z = a y z := congrArg Prod.snd he
    have heq (w : F) : a x w = a y w := by
      apply binary_eq_of_zero_iff
      change (w : V) ∈ (a x).ker ↔ (w : V) ∈ (a y).ker
      rw [ha x, ha y, ← hpol (q x) (G x) (hg x), ← hpol (q y) (G y) (hg y), hrows]
    have hmaps : a x = a y := by
      ext w
      have hw : w ∈ F ⊔ Submodule.span Binary ({z} : Set V) :=
        hz.symm ▸ Submodule.mem_top
      obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      simp [heq ⟨v, hv⟩, hz']
    apply Subtype.ext
    apply K.focus_point_unique hV (hg x)
    rw [← ha x, hmaps, ha y]
    exact hg y
  let : Fintype b.range := Fintype.ofFinite _
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, Module.card_eq_pow_finrank (K := Binary),
    ZMod.card] at hc
  simpa only using hc

include hV in
theorem card_foci_le_rank_top (b : BilinForm Binary (⊤ : Submodule Binary V))
    (hpol : ∀ (x : (⊤ : Submodule Binary V)) (G : Submodule Binary V), K.Focus G x →
      ∀ y : (⊤ : Submodule Binary V), b x y = 0 ↔ (y : V) ∈ G) :
    K.foci.card ≤ 2 ^ dim b.range := by
  let q (x : K.foci) : (⊤ : Submodule Binary V) := ⟨x, Submodule.mem_top⟩
  let f (x : K.foci) : b.range := ⟨b (q x), ⟨q x, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨F, hF⟩ := K.mem_foci_iff.mp x.property
    obtain ⟨G, hG⟩ := K.mem_foci_iff.mp y.property
    have eFG : F = G := by
      ext w
      let w' : (⊤ : Submodule Binary V) := ⟨w, Submodule.mem_top⟩
      change (w' : V) ∈ F ↔ (w' : V) ∈ G
      rw [← hpol (q x) F hF, ← hpol (q y) G hG]
      exact iff_of_eq (congrArg (fun p : b.range => (p.val w' = 0)) he)
    exact Subtype.ext (K.focus_point_unique hV hF (eFG.symm ▸ hG))
  let : Fintype b.range := Fintype.ofFinite _
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := Binary), ZMod.card] at hc
  exact hc

include hV in
theorem focal_form_rank_four {F : Submodule Binary V}
    (hF : dim F = 5) (hlarge : 22 ≤ K.foci.card) (hsub : K.foci ⊆ points F)
    (b : BilinForm Binary F) (ha : b.IsAlt)
    (hpol : ∀ (x : F) (G : Submodule Binary V), K.Focus G x →
      ∀ y : F, b x y = 0 ↔ (y : V) ∈ G) :
    dim b.range = 4 ∧ dim b.ker = 1 := by
  have ht : F ≠ ⊤ := by
    intro he
    have hd : dim F = 6 := (congrArg dim he).trans ((finrank_top Binary V).trans hV)
    omega
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ F := by
    by_contra! h
    exact ht (Submodule.eq_top_iff'.mpr h)
  have hz' : F ⊔ Submodule.span Binary ({z} : Set V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hz]
    change dim F + 1 = _
    omega
  have hc := K.card_foci_le_rank_with_complement hV hsub b hpol z hz'
  have hl : 4 ≤ dim b.range := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (n := 2) (by decide)
      (show dim b.range ≤ 3 by omega)
    omega
  obtain ⟨n, hn⟩ := even_finrank_range_alternating ha
  have hr := b.finrank_range_add_finrank_ker
  change dim b.range + dim b.ker = dim F at hr
  omega

end Kurz42.Section
end

section
open scoped BigOperators Classical
open LinearMap (BilinForm)

namespace Kurz42

variable {W : Type*} [AddCommGroup W] [Module Binary W] [FiniteDimensional Binary W]

theorem dim_restrict_ker_le_one_of_not_alt_zero (b : BilinForm Binary W)
    (ha : b.IsAlt) (B : Submodule Binary W) (hd : dim B = 3)
    (h : b.restrict B ≠ 0) : dim (b.restrict B).ker ≤ 1 := by
  have hr := (b.restrict B).finrank_range_add_finrank_ker
  change dim (b.restrict B).range + dim (b.restrict B).ker = dim B at hr
  obtain ⟨n, hn⟩ := even_finrank_range_alternating (b := b.restrict B) (fun x => ha x)
  have hp : dim (b.restrict B).range ≠ 0 := by
    intro he
    exact h (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he))
  omega

private theorem ker_le_isotropic_three_in_five (b : BilinForm Binary W)
    (ha : b.IsAlt) (hW : Module.finrank Binary W = 5) (hk : dim b.ker = 1)
    {B : Submodule Binary W} (hd : dim B = 3) (hi : b.restrict B = 0) :
    b.ker ≤ B := by
  have hle : B ≤ b.orthogonal B := by
    intro x hx y hy
    exact DFunLike.congr_fun (DFunLike.congr_fun hi ⟨y, hy⟩) ⟨x, hx⟩
  have hr := b.finrank_add_finrank_orthogonal ha.isRefl B
  rw [b.orthogonal_top_eq_ker ha.isRefl] at hr
  change dim B + dim (b.orthogonal B) = Module.finrank Binary W + dim (B ⊓ b.ker) at hr
  have hl : dim B ≤ dim (b.orthogonal B) := Submodule.finrank_mono hle
  have hc : dim (B ⊓ b.ker) ≤ dim b.ker := Submodule.finrank_mono inf_le_right
  have he : B ⊓ b.ker = b.ker :=
    Submodule.eq_of_le_of_finrank_le inf_le_right (show dim b.ker ≤ dim (B ⊓ b.ker) by omega)
  exact he ▸ inf_le_left

namespace Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

/-- Lemma 6.2(a), using the radical point and a block omitting it. -/
private theorem foci_le_twenty_one_of_nonbeta (K : Section V) (hV : Module.finrank Binary V = 6)
    {F : Submodule Binary V} (hF : dim F = 5) (hsub : K.foci ⊆ points F)
    (hnot : ∀ r, ¬ K.Focus F r) : K.foci.card ≤ 21 := by
  classical
  by_contra! hlarge
  have hspan : Submodule.span Binary (K.foci : Set V) = F := by
    have hl : Submodule.span Binary (K.foci : Set V) ≤ F :=
      Submodule.span_le.mpr (fun x hx => (mem_points.mp (hsub hx)).2)
    refine Submodule.eq_of_le_of_finrank_le hl ?_
    have hp : Submodule.span Binary (K.foci : Set V) ≠ ⊤ := by
      intro he
      have htop : F = ⊤ := top_le_iff.mp (he ▸ hl)
      have hd : dim F = 6 := (congrArg dim htop).trans ((finrank_top Binary V).trans hV)
      omega
    have hd := K.focus_span_dim_of_large_proper hV (by omega) hp
    change dim F ≤ dim (Submodule.span Binary (K.foci : Set V))
    omega
  obtain ⟨b, ha, hpol⟩ := K.exists_focal_form hV hspan
  obtain ⟨_, hker⟩ := K.focal_form_rank_four hV hF (by omega) hsub b ha hpol
  let : Fintype F := Fintype.ofFinite F
  have hc : (points b.ker).card = 1 := by rw [card_points, hker]; decide
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
  have hr' : r ≠ 0 ∧ r ∈ b.ker := mem_points.mp (by rw [hr]; simp)
  have hrV : (r : V) ≠ 0 := fun h => hr'.1 (Subtype.ext h)
  have hrn : (r : V) ∉ K.foci := by
    intro hrq
    obtain ⟨G, hG⟩ := K.mem_foci_iff.mp hrq
    have hFG : F ≤ G := by
      intro y hy
      exact (hpol r G hG ⟨y, hy⟩).mp
        (DFunLike.congr_fun (LinearMap.mem_ker.mp hr'.2) ⟨y, hy⟩)
    exact hnot r ((Submodule.eq_of_le_of_finrank_le hFG
      (show dim G ≤ dim F by rw [hG.1, hF])).symm ▸ hG)
  obtain ⟨E, hE, hrE⟩ : ∃ E ∈ K.inner F, (r : V) ∉ E := by
    by_contra! h
    exact hnot r ⟨hF, hrV, r.property, h⟩
  let D (B : Submodule Binary V) := B.comap F.subtype
  have hD (B : Submodule Binary V) (hB : B ∈ K.inner F) : dim (D B) = 3 := by
    obtain ⟨hBk, hBF⟩ := K.mem_inner.mp hB
    exact (Submodule.comapSubtypeEquivOfLe hBF).finrank_eq.trans (K.block_dim B hBk)
  let xs (B : Submodule Binary V) := K.foci.filter (· ∈ B)
  have hxs (B : Submodule Binary V) (hB : B ∈ K.inner F) :
      (xs B).card ≤ if b.restrict (D B) = 0 then 5 else 1 := by
    split
    next hi =>
      have hrad := ker_le_isotropic_three_in_five b ha hF hker (hD B hB) hi
      have hrB : (r : V) ∈ B := hrad hr'.2
      have hBE : B ≠ E := fun he => hrE (he ▸ hrB)
      have hdim := K.block_inf_in_hyperplane hF hB hE hBE
      obtain ⟨p, hp⟩ := Finset.card_pos.mp
        (show 0 < (points (B ⊓ E)).card by rw [card_points, hdim]; decide)
      obtain ⟨hp0, hpB, hpE⟩ := mem_points.mp hp
      have hpr : p ≠ r := fun he => hrE (he ▸ hpE)
      have hpn : p ∉ K.foci := by
        intro hpf
        obtain ⟨G, hG⟩ := K.mem_foci_iff.mp hpf
        obtain ⟨C, _, hu⟩ := K.existsUnique_inner_block_of_focus_other hV hF
          ((K.mem_inner.mp hB).2 hpB) hG (fun he => hnot p (he.symm ▸ hG))
        exact hBE ((hu B ⟨hB, hpB⟩).trans (hu E ⟨hE, hpE⟩).symm)
      have hrP : (r : V) ∈ points B := mem_points.mpr ⟨hrV, hrB⟩
      have hpP : p ∈ (points B).erase (r : V) :=
        Finset.mem_erase.mpr ⟨hpr, mem_points.mpr ⟨hp0, hpB⟩⟩
      have hle : xs B ⊆ ((points B).erase (r : V)).erase p := by
        intro q hq
        obtain ⟨hqf, hqB⟩ := Finset.mem_filter.mp hq
        have hq0 := (mem_points.mp (hsub hqf)).1
        exact Finset.mem_erase.mpr ⟨fun h => hpn (h ▸ hqf),
          Finset.mem_erase.mpr ⟨fun h => hrn (h ▸ hqf), mem_points.mpr ⟨hq0, hqB⟩⟩⟩
      have hh := Finset.card_le_card hle
      rw [Finset.card_erase_of_mem hpP, Finset.card_erase_of_mem hrP, card_points,
        K.block_dim B (K.mem_inner.mp hB).1] at hh
      simpa using hh
    next hn =>
      have hdim := dim_restrict_ker_le_one_of_not_alt_zero b ha (D B) (hD B hB) hn
      let : Fintype (D B) := Fintype.ofFinite _
      have hmap (q : xs B) : (q : V) ∈ B := (Finset.mem_filter.mp q.property).2
      have hqf (q : xs B) : (q : V) ∈ K.foci := (Finset.mem_filter.mp q.property).1
      let g (q : xs B) : D B := ⟨⟨q, (K.mem_inner.mp hB).2 (hmap q)⟩, hmap q⟩
      have hg (q : xs B) : g q ∈ points (b.restrict (D B)).ker := by
        obtain ⟨G, hG⟩ := K.mem_foci_iff.mp (hqf q)
        have hBG : B ≤ G := by
          have hbq : B ∈ K.blocks.filter ((q : V) ∈ ·) :=
            Finset.mem_filter.mpr ⟨(K.mem_inner.mp hB).1, hmap q⟩
          rw [K.focus_blocks_inner hV hG] at hbq
          exact (K.mem_inner.mp hbq).2
        refine mem_points.mpr ⟨?_, LinearMap.mem_ker.mpr (LinearMap.ext fun y => ?_)⟩
        · intro he
          exact hG.2.1 (congrArg (fun v : D B => (v.val : V)) he)
        · exact (hpol (g q).val G hG y.val).mpr (hBG y.property)
      have hle := Fintype.card_le_of_injective
        (fun q => (⟨g q, hg q⟩ : points (b.restrict (D B)).ker))
        (fun _ _ he => Subtype.ext (congrArg (fun v : points (b.restrict (D B)).ker =>
          (v.val.val : V)) he))
      rw [Fintype.card_coe, Fintype.card_coe, card_points] at hle
      have hp := Nat.pow_le_pow_right (n := 2) (by decide) hdim
      omega
  have hEN : b.restrict (D E) ≠ 0 := fun hi =>
    hrE (ker_le_isotropic_three_in_five b ha hF hker (hD E hE) hi hr'.2)
  have hcover : K.foci ⊆ (K.inner F).biUnion xs := by
    intro x hx
    obtain ⟨G, hG⟩ := K.mem_foci_iff.mp hx
    obtain ⟨B, hB, _⟩ := K.existsUnique_inner_block_of_focus_other hV hF
      (mem_points.mp (hsub hx)).2 hG (fun he => hnot x (he.symm ▸ hG))
    exact Finset.mem_biUnion.mpr ⟨B, hB.1, Finset.mem_filter.mpr ⟨hx, hB.2⟩⟩
  have hsum : (∑ B ∈ K.inner F, (xs B).card) ≤ 21 := by
    rw [← Finset.sum_erase_add _ _ hE]
    have ht : (∑ B ∈ (K.inner F).erase E, (xs B).card) ≤ 20 := by
      calc
        _ ≤ ∑ _ ∈ (K.inner F).erase E, (5 : ℕ) := by
          apply Finset.sum_le_sum
          intro B hB
          exact (hxs B (Finset.mem_erase.mp hB).2).trans (by split <;> decide)
        _ = _ := by rw [Finset.sum_const, Finset.card_erase_of_mem hE,
                    (K.card_inner_outer hV hF).1]; decide
    have hOne := hxs E hE
    rw [ite_eq_right hEN] at hOne
    omega
  have hh := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  omega

end Section
end Kurz42
end

section
open scoped Classical

namespace Kurz42.Section

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Fintype V]

/-- A proper focal span with at least 22 foci is itself a beta-flat. -/
theorem focus_of_large_proper_span (K : Section V) (hV : Module.finrank Binary V = 6)
    (hlarge : 22 ≤ K.foci.card) (hproper : Submodule.span Binary (K.foci : Set V) ≠ ⊤) :
    ∃ r, K.Focus (Submodule.span Binary (K.foci : Set V)) r := by
  by_contra! hn
  exact (show ¬ K.foci.card ≤ 21 by omega)
    (K.foci_le_twenty_one_of_nonbeta hV (K.focus_span_dim_of_large_proper hV hlarge hproper)
      K.foci_subset_points_span hn)

/-- Below 42 nonfoci, a proper focal span is a beta-flat with at most nine nonfoci in it. -/
private theorem large_proper_flat_data (K : Section V) (hV : Module.finrank Binary V = 6)
    (hsmall : K.nonfocal.card ≤ 41) (hproper : Submodule.span Binary (K.foci : Set V) ≠ ⊤) :
    ∃ r, K.Focus (Submodule.span Binary (K.foci : Set V)) r ∧
      K.foci ⊆ points (Submodule.span Binary (K.foci : Set V)) ∧
      (points (Submodule.span Binary (K.foci : Set V)) \ K.foci).card ≤ 9 := by
  have hc := K.card_foci_add_nonfocal hV
  obtain ⟨r, hr⟩ := K.focus_of_large_proper_span hV (by omega) hproper
  refine ⟨r, hr, K.foci_subset_points_span, ?_⟩
  rw [Finset.card_sdiff_of_subset K.foci_subset_points_span, card_points, hr.1]
  omega

/-- The endpoint follows from the spanning case and the beta-flat case at up to nine defects. -/
private theorem bound42_of_spanning_and_flat
    (hspan : ∀ K : Section V, Module.finrank Binary V = 6 →
      Submodule.span Binary (K.foci : Set V) = ⊤ → 42 ≤ K.nonfocal.card)
    (hflat : ∀ (K : Section V), Module.finrank Binary V = 6 →
      ∀ r, K.Focus (Submodule.span Binary (K.foci : Set V)) r →
        (points (Submodule.span Binary (K.foci : Set V)) \ K.foci).card ≤ 9 → False) :
    Bound42 V := by
  intro hV K
  by_cases he : Submodule.span Binary (K.foci : Set V) = ⊤
  · exact hspan K hV he
  · by_contra! hh
    obtain ⟨r, hr, _, hs⟩ := K.large_proper_flat_data hV (by omega) he
    exact hflat K hV r hr hs

/-- With the prior 41 bound, the flat obligation only needs to cover exactly 22 foci. -/
theorem bound42_of_41_spanning_and_22_focus_flat
    (h41 : ∀ K : Section V, Module.finrank Binary V = 6 → 41 ≤ K.nonfocal.card)
    (hspan : ∀ K : Section V, Module.finrank Binary V = 6 →
      Submodule.span Binary (K.foci : Set V) = ⊤ → 42 ≤ K.nonfocal.card)
    (hflat : ∀ (K : Section V), Module.finrank Binary V = 6 →
      ∀ r, K.Focus (Submodule.span Binary (K.foci : Set V)) r →
        K.foci.card = 22 → False) :
    Bound42 V := by
  apply bound42_of_spanning_and_flat hspan
  intro K hV r hr hsmall
  have hc := K.card_foci_add_nonfocal hV
  have hprior := h41 K hV
  rw [Finset.card_sdiff_of_subset K.foci_subset_points_span, card_points, hr.1] at hsmall
  exact hflat K hV r hr (by omega)

end Kurz42.Section
end
