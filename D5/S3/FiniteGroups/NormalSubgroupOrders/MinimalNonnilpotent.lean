/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/MinimalNonnilpotent
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/MinimalNonnilpotent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normal subgroups of finite groups whose proper subgroups are nilpotent. -/

import Mathlib.GroupTheory.Nilpotent

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

open Subgroup MulAction
open scoped Pointwise

set_option autoImplicit false

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private theorem coatom_normalizer (M : Subgroup G) (hM : IsCoatom M) (hn : ¬ M.Normal) :
    normalizer (M : Set G) = M := by
  by_contra h
  exact hn (normalizer_eq_top_iff.mp (hM.2 _ (lt_of_le_of_ne M.le_normalizer (Ne.symm h))))

omit [Finite G] in
private theorem lt_inf_normalizer {L M : Subgroup G} (hLM : L < M)
    (hM : Group.IsNilpotent M) : L < (normalizer (L : Set G) ⊓ M) := by
  let := hM
  let K := L.subgroupOf M
  have hK : K < ⊤ := lt_top_iff_ne_top.mpr
    (fun h => hLM.not_ge (subgroupOf_eq_top.mp h))
  have h := Group.normalizerCondition_of_isNilpotent (G := M) K hK
  have hh := Subgroup.map_subtype_lt_map_subtype.mpr h
  rwa [show K = L.subgroupOf M from rfl, ← subgroupOf_normalizer_eq hLM.le,
    map_subgroupOf_eq_of_le hLM.le, subgroupOf_map_subtype] at hh

private theorem exists_normal_of_intersection
    (hnil : ∀ M : Subgroup G, M < ⊤ → Group.IsNilpotent M)
    (hne : ∃ M N : Subgroup G, IsCoatom M ∧ IsCoatom N ∧ M ≠ N ∧ M ⊓ N ≠ ⊥) :
    ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊥ ∧ L ≠ ⊤ := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  let candidates := Finset.univ.filter fun z : Subgroup G × Subgroup G =>
    IsCoatom z.1 ∧ IsCoatom z.2 ∧ z.1 ≠ z.2 ∧ z.1 ⊓ z.2 ≠ ⊥
  have hne' : candidates.Nonempty := by
    obtain ⟨M, N, h⟩ := hne
    exact ⟨(M, N), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨⟨M, N⟩, hmem, hmax⟩ := candidates.exists_max_image
    (fun z => Nat.card ↥(z.1 ⊓ z.2)) hne'
  obtain ⟨hM, hN, hMN, hbot⟩ := (Finset.mem_filter.mp hmem).2
  let L := M ⊓ N
  have hLM : L < M := lt_of_le_of_ne inf_le_left (fun he =>
    hN.1 (hM.2 _ (lt_of_le_of_ne (he ▸ inf_le_right) hMN)))
  have hLN : L < N := lt_of_le_of_ne inf_le_right (fun he =>
    hM.1 (hN.2 _ (lt_of_le_of_ne (he ▸ inf_le_left) hMN.symm)))
  have htop : normalizer (L : Set G) = ⊤ := by
    rcases eq_top_or_exists_le_coatom (normalizer (L : Set G)) with he | ⟨J, hJ, hj⟩
    · exact he
    · exfalso
      have hJM : L < J ⊓ M :=
        (lt_inf_normalizer hLM (hnil M hM.lt_top)).trans_le (inf_le_inf_right _ hj)
      have hJN : L < J ⊓ N :=
        (lt_inf_normalizer hLN (hnil N hN.lt_top)).trans_le (inf_le_inf_right _ hj)
      have hJM' : J ≠ M := fun he => hJN.ne (he ▸ rfl)
      have hjbot : J ⊓ M ≠ ⊥ := (bot_le.trans_lt hJM).ne'
      have hbound := hmax (J, M) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hJ, hM, hJM', hjbot⟩)
      exact (not_lt_of_ge hbound) (Subgroup.card_lt_of_lt hJM)
  exact ⟨L, normalizer_eq_top_iff.mp htop, hbot, (hLM.trans_le le_top).ne⟩

omit [Finite G] in
private theorem coatom_orbit (M K : Subgroup G) (hM : IsCoatom M)
    (hK : K ∈ orbit (ConjAct G) M) : IsCoatom K := by
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hK
  exact ((MulAut.conj (ConjAct.ofConjAct g)).mapSubgroup.isCoatom_iff M).2 hM

private theorem card_nonidentity (H : Type*) [One H] [Finite H] :
    Nat.card {x : H // x ≠ 1} = Nat.card H - 1 := by
  classical
  let := Fintype.ofFinite H
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype_eq] using
    Fintype.card_subtype_compl (fun x : H => x = 1)

private abbrev OrbitElements (M : Subgroup G) :=
  Σ K : orbit (ConjAct G) M, {x : K.val // x ≠ 1}

private theorem orbit_elements_card (M : Subgroup G)
    (hnorm : normalizer (M : Set G) = M) :
    Nat.card (OrbitElements M) = M.index * (Nat.card M - 1) := by
  classical
  let := Fintype.ofFinite (orbit (ConjAct G) M)
  let e : G ≃* ConjAct G := ConjAct.toConjAct
  have hfix : stabilizer (ConjAct G) M = M.map (e : G →* ConjAct G) := by
    ext g
    obtain ⟨x, rfl⟩ := e.surjective g
    rw [mem_stabilizer_iff]
    have hm : e x ∈ M.map (e : G →* ConjAct G) ↔ x ∈ M :=
      Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective
    exact (Subgroup.conjAct_pointwise_smul_iff.trans (by rw [hnorm])).trans hm.symm
  have ho : Nat.card (orbit (ConjAct G) M) = M.index := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) M), ← Subgroup.index_eq_card, hfix]
    exact Subgroup.index_map_equiv M e
  have hk (K : orbit (ConjAct G) M) : Nat.card K.val = Nat.card M := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp K.property
    have he := Nat.card_congr (Subgroup.equivSMul g M).toEquiv
    exact (congrArg (fun J : Subgroup G => Nat.card J) hg).symm.trans he.symm
  change Nat.card (Σ K : orbit (ConjAct G) M, {x : K.val // x ≠ 1}) = _
  rw [Nat.card_sigma]
  calc
    _ = ∑ _K : orbit (ConjAct G) M, (Nat.card M - 1) := by
      exact Finset.sum_congr rfl fun K _ => (card_nonidentity K.val).trans
        (congrArg (fun a : ℕ => a - 1) (hk K))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact congrArg (fun a : ℕ => a * (Nat.card M - 1))
        (Nat.card_eq_fintype_card.symm.trans ho)

omit [Finite G] in
private theorem coatom_ne_bot (hncyc : ¬ IsCyclic G) {M : Subgroup G}
    (hM : IsCoatom M) : M ≠ ⊥ := by
  intro he
  apply hncyc
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  have hn : ∃ x : G, x ≠ 1 := by
    by_contra! h
    have ht : (⊥ : Subgroup G) = ⊤ := top_unique (fun x _ => Subgroup.mem_bot.mpr (h x))
    exact hM.1 (he.trans ht)
  obtain ⟨x, hx⟩ := hn
  refine ⟨x, hM.2 _ (lt_of_le_of_ne (he.symm ▸ bot_le) ?_)⟩
  rw [he]
  intro ht
  exact hx (Subgroup.mem_bot.mp (ht.symm ▸ Subgroup.mem_zpowers x))

private theorem impossible_disjoint_coatoms (hncyc : ¬ IsCyclic G)
    (hnorm : ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal)
    (hdisj : ∀ M N : Subgroup G, IsCoatom M → IsCoatom N → M ≠ N → M ⊓ N = ⊥) :
    False := by
  classical
  let Target := {x : G // x ≠ 1}
  let read (M : Subgroup G) (x : OrbitElements M) : Target :=
    ⟨x.2.val.val, fun h => x.2.property (Subtype.ext h)⟩
  have unique (M N : Subgroup G) (hM : IsCoatom M) (hN : IsCoatom N)
      (x : M) (y : N) (hx : (x : G) ≠ 1) (he : (x : G) = (y : G)) : M = N := by
    by_contra h
    have hm : (x : G) ∈ M ⊓ N := ⟨x.property, he ▸ y.property⟩
    rw [hdisj M N hM hN h] at hm
    exact hx (Subgroup.mem_bot.mp hm)
  have hinj (M : Subgroup G) (hM : IsCoatom M) : Function.Injective (read M) := by
    rintro ⟨K, x⟩ ⟨L, y⟩ h
    have he := congrArg Subtype.val h
    have hKL : K = L := Subtype.ext
      (unique K.val L.val (coatom_orbit M K.val hM K.property)
        (coatom_orbit M L.val hM L.property) x.val y.val ((read M ⟨K, x⟩).property) he)
    subst L
    exact congrArg (Sigma.mk K) (Subtype.ext (Subtype.ext he))
  have cover (x : Target) : ∃ M : Subgroup G, IsCoatom M ∧ x.val ∈ M := by
    rcases eq_top_or_exists_le_coatom (zpowers x.val) with h | ⟨M, hM, hle⟩
    · exact (hncyc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x.val, h⟩)).elim
    · exact ⟨M, hM, hle (mem_zpowers _)⟩
  have hbound (M : Subgroup G) (hM : IsCoatom M) :
      Nat.card (OrbitElements M) + Nat.card (OrbitElements M) ≥ Nat.card G := by
    rw [orbit_elements_card M (coatom_normalizer M hM (hnorm M hM)), ← M.index_mul_card]
    have hm := (M.one_lt_card_iff_ne_bot).2 (coatom_ne_bot hncyc hM)
    have hle : Nat.card M ≤ (Nat.card M - 1) + (Nat.card M - 1) := by omega
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left M.index hle
  have hne : (⊥ : Subgroup G) ≠ ⊤ := by
    intro h
    exact hncyc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨1, by rwa [zpowers_one_eq_bot]⟩)
  obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left hne
  by_cases hsingle : ∀ N : Subgroup G, IsCoatom N → N ∈ orbit (ConjAct G) M
  · have hsurj : Function.Surjective (read M) := by
      intro x
      obtain ⟨N, hN, hx⟩ := cover x
      exact ⟨⟨⟨N, hsingle N hN⟩, ⟨⟨x.val, hx⟩, fun h => x.property (congrArg Subtype.val h)⟩⟩, rfl⟩
    have h := Nat.card_eq_of_bijective (read M) ⟨hinj M hM, hsurj⟩
    change Nat.card (OrbitElements M) = Nat.card {x : G // x ≠ 1} at h
    rw [orbit_elements_card M (coatom_normalizer M hM (hnorm M hM)), card_nonidentity,
      ← M.index_mul_card, Nat.mul_sub, Nat.mul_one] at h
    have hi := M.one_lt_index_of_ne_top hM.ne_top
    have hpos : 0 < Nat.card M := Nat.card_pos
    have hle := Nat.le_mul_of_pos_right M.index hpos
    omega
  · push Not at hsingle
    obtain ⟨N, hN, hNM⟩ := hsingle
    let f : OrbitElements M ⊕ OrbitElements N → Target := Sum.elim (read M) (read N)
    have hf : Function.Injective f := by
      have disjoint (x : OrbitElements M) (y : OrbitElements N) : read M x ≠ read N y := by
        intro he
        have he' := unique x.1.val y.1.val (coatom_orbit M _ hM x.1.property)
          (coatom_orbit N _ hN y.1.property) x.2.val y.2.val (read M x).property
          (congrArg Subtype.val he)
        have horbit : orbit (ConjAct G) M = orbit (ConjAct G) N :=
          ((orbit_eq_iff.mpr x.1.property).symm.trans
            ((congrArg (orbit (ConjAct G)) he').trans (orbit_eq_iff.mpr y.1.property)))
        exact hNM (horbit.symm ▸ mem_orbit_self N)
      intro a b h
      cases a with
      | inl x =>
        cases b with
        | inl y => exact congrArg Sum.inl (hinj M hM h)
        | inr y => exact (disjoint x y h).elim
      | inr x =>
        cases b with
        | inl y => exact (disjoint y x h.symm).elim
        | inr y => exact congrArg Sum.inr (hinj N hN h)
    have hle := Nat.card_le_card_of_injective f hf
    change Nat.card (OrbitElements M ⊕ OrbitElements N) ≤ Nat.card {x : G // x ≠ 1} at hle
    rw [Nat.card_sum, card_nonidentity] at hle
    have hm := hbound M hM
    have hn := hbound N hN
    have hpos : 0 < Nat.card G := Nat.card_pos
    omega

/-- A finite nonnilpotent group with all proper subgroups nilpotent has a
nontrivial proper normal subgroup. -/
theorem exists_proper_normal_of_minimal_nonnilpotent (hnon : ¬ Group.IsNilpotent G)
    (hproper : ∀ M : Subgroup G, M < ⊤ → Group.IsNilpotent M) :
    ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊥ ∧ L ≠ ⊤ := by
  classical
  have hncyc : ¬ IsCyclic G := by
    intro h
    let := h
    let := IsCyclic.commGroup (α := G)
    exact hnon inferInstance
  by_cases he : ∃ M : Subgroup G, IsCoatom M ∧ M.Normal
  · obtain ⟨M, hM, hn⟩ := he
    exact ⟨M, hn, coatom_ne_bot hncyc hM, hM.ne_top⟩
  · push Not at he
    by_cases hi : ∃ M N : Subgroup G, IsCoatom M ∧ IsCoatom N ∧ M ≠ N ∧ M ⊓ N ≠ ⊥
    · exact exists_normal_of_intersection hproper hi
    · push Not at hi
      exact (impossible_disjoint_coatoms hncyc he hi).elim

end D5.S3.FiniteGroups.NormalSubgroupOrders
