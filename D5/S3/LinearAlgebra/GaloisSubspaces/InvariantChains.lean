/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/InvariantChains
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/InvariantChains
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Number of invariant subspaces, length of the longest invariant chain and complete invariant flags of a cyclic Galois extension. -/

/-
admission_basis: escape-witness
invariant_subspaces_count: content.  escape_witness: every irreducible factor of `X ^ n - 1` has
  the same multiplicity `ν`, so invariant subspaces are vectors of `r` exponents between `0` and
  `ν`.  Consumer: the module `FrobeniusLattice` of this directory.
exists_invariant_flag_iff: content.  escape_witness: consecutive members of a flag differ by a
  linear factor of `X ^ n - 1`.  Consumer: the module `FrobeniusLattice` of this directory.
-/

import D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Separable

/-!
# Counting invariant subspaces and chains

Let `L/K` be a cyclic Galois extension of degree `n` with generator `σ`, let `ν` be the largest
power of the characteristic exponent of `K` dividing `n`, and let `r` be the number of monic
irreducible divisors of `X ^ n - 1` over `K`.  There are `(ν + 1) ^ r` invariant subspaces, and the
longest chains of invariant subspaces have `ν * r + 1` members.  A complete flag of invariant
subspaces exists exactly when `X ^ n - 1` splits over `K`.
-/

set_option autoImplicit false

open Polynomial Module UniqueFactorizationMonoid

namespace D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains

open CyclicExtensions

section Factors
variable {K : Type*} [Field K]

open Classical in
/-- The monic irreducible factors of `X ^ n - 1`, with multiplicity. -/
private noncomputable def factors (K : Type*) [Field K] (n : ℕ) : Multiset K[X] :=
  normalizedFactors (X ^ n - 1 : K[X])

private lemma monic_X_pow_sub_one {n : ℕ} (hn : n ≠ 0) : (X ^ n - 1 : K[X]).Monic := by
  simpa using monic_X_pow_sub_C (1 : K) hn

private lemma mem_factors_iff {n : ℕ} (hn : n ≠ 0) (P : K[X]) :
    P ∈ factors K n ↔ P.Monic ∧ Irreducible P ∧ P ∣ X ^ n - 1 := by
  classical
  have h0 : (X ^ n - 1 : K[X]) ≠ 0 := (monic_X_pow_sub_one hn).ne_zero
  constructor
  · intro h
    refine ⟨?_, irreducible_of_normalized_factor P h, dvd_of_mem_normalizedFactors h⟩
    rw [← normalize_normalized_factor P h]
    exact monic_normalize (irreducible_of_normalized_factor P h).ne_zero
  · rintro ⟨hm, hi, hd⟩
    obtain ⟨Q, hQ, hPQ⟩ := exists_mem_normalizedFactors_of_dvd h0 hi hd
    have hQm : Q.Monic := by
      rw [← normalize_normalized_factor Q hQ]
      exact monic_normalize (irreducible_of_normalized_factor Q hQ).ne_zero
    rw [eq_of_monic_of_associated hm hQm hPQ]
    exact hQ

private lemma monic_prod {n : ℕ} (hn : n ≠ 0) {s : Multiset K[X]} (hs : s ≤ factors K n) :
    s.prod.Monic := by
  have := monic_multiset_prod_of_monic s id fun P hP =>
    ((mem_factors_iff hn P).1 (Multiset.mem_of_le hs hP)).1
  rwa [Multiset.map_id] at this

private lemma prod_factors {n : ℕ} (hn : n ≠ 0) : (factors K n).prod = X ^ n - 1 := by
  classical
  have hm := monic_X_pow_sub_one (K := K) hn
  exact eq_of_monic_of_associated (monic_prod hn le_rfl) hm (prod_normalizedFactors hm.ne_zero)

private lemma prod_dvd {n : ℕ} (hn : n ≠ 0) {s : Multiset K[X]} (hs : s ≤ factors K n) :
    s.prod ∣ X ^ n - 1 := by
  rw [← prod_factors hn]; exact Multiset.prod_dvd_prod_of_le hs

private lemma normalizedFactors_prod_self [DecidableEq K] {n : ℕ} (hn : n ≠ 0) {s : Multiset K[X]}
    (hs : s ≤ factors K n) : normalizedFactors s.prod = s := by
  rw [normalizedFactors_prod_eq s fun P hP =>
    ((mem_factors_iff hn P).1 (Multiset.mem_of_le hs hP)).2.1]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl fun P hP =>
    ((mem_factors_iff hn P).1 (Multiset.mem_of_le hs hP)).1.normalize_eq_self

private lemma prod_dvd_prod_iff {n : ℕ} (hn : n ≠ 0) {s t : Multiset K[X]} (hs : s ≤ factors K n)
    (ht : t ≤ factors K n) : s.prod ∣ t.prod ↔ s ≤ t := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (monic_prod hn hs).ne_zero
    (monic_prod hn ht).ne_zero, normalizedFactors_prod_self hn hs,
    normalizedFactors_prod_self hn ht]

private lemma exists_factors_of_dvd {n : ℕ} (hn : n ≠ 0) {d : K[X]} (hd : d.Monic)
    (hdf : d ∣ X ^ n - 1) : ∃ s ≤ factors K n, s.prod = d := by
  classical
  have hle : normalizedFactors d ≤ factors K n := by
    have := (dvd_iff_normalizedFactors_le_normalizedFactors hd.ne_zero
      (monic_X_pow_sub_one hn).ne_zero).1 hdf
    unfold factors
    convert this
  exact ⟨_, hle,
    eq_of_monic_of_associated (monic_prod hn hle) hd (prod_normalizedFactors hd.ne_zero)⟩

private lemma cast_ordCompl_ne_zero (p : ℕ) [ExpChar K p] {n : ℕ} (hn : n ≠ 0) :
    ((ordCompl[p] n : ℕ) : K) ≠ 0 := by
  cases ‹ExpChar K p› with
  | zero => simpa using hn
  | prime hp =>
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_ordCompl hp hn

open Classical in
/-- Every irreducible factor of `X ^ n - 1` has multiplicity `ν`. -/
private lemma factors_eq_nsmul (p : ℕ) [ExpChar K p] {n : ℕ} (hn : n ≠ 0) :
    ∃ t : Multiset K[X], t.Nodup ∧ factors K n = ordProj[p] n • t := by
  have hsep : (X ^ ordCompl[p] n - 1 : K[X]).Separable := by
    simpa using separable_X_pow_sub_C (1 : K) (cast_ordCompl_ne_zero p hn) one_ne_zero
  refine ⟨normalizedFactors (X ^ ordCompl[p] n - 1 : K[X]), ?_, ?_⟩
  · exact (squarefree_iff_nodup_normalizedFactors hsep.ne_zero).1 hsep.squarefree
  · have : (X ^ n - 1 : K[X]) = (X ^ ordCompl[p] n - 1) ^ ordProj[p] n := by
      rw [sub_pow_expChar_pow, one_pow, ← pow_mul, Nat.div_mul_cancel (Nat.ordProj_dvd n p)]
    rw [factors, this, normalizedFactors_pow]

open Classical in
private lemma ncard_irreducible_eq {n : ℕ} (hn : n ≠ 0) :
    {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ X ^ n - 1}.ncard = (factors K n).toFinset.card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext P
  simp [mem_factors_iff hn]

open Classical in
private lemma count_factors (p : ℕ) [ExpChar K p] {n : ℕ} (hn : n ≠ 0) {P : K[X]}
    (hP : P ∈ factors K n) : (factors K n).count P = ordProj[p] n := by
  obtain ⟨t, ht, hst⟩ := factors_eq_nsmul (K := K) p hn
  rw [hst] at hP ⊢
  rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem ht (Multiset.mem_of_mem_nsmul hP), mul_one]

end Factors

section Lattice
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The invariant subspace belonging to a multiset of irreducible factors. -/
private noncomputable def layer (σ : Gal(L/K)) (s : Multiset K[X]) : Submodule K L :=
  LinearMap.ker (aeval σ.toLinearMap s.prod)

private lemma layer_invariant (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    {s : Multiset K[X]} (hs : s ≤ factors K (finrank K L)) :
    ∀ x ∈ layer σ s, σ x ∈ layer σ s :=
  ((cyclic_invariant_subspaces σ hσ).1 _ (monic_prod finrank_pos.ne' hs)
    (prod_dvd finrank_pos.ne' hs)).1

private lemma layer_le_iff (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    {s t : Multiset K[X]} (hs : s ≤ factors K (finrank K L)) (ht : t ≤ factors K (finrank K L)) :
    layer σ s ≤ layer σ t ↔ s ≤ t :=
  ((cyclic_invariant_subspaces σ hσ).2.2 _ _ (monic_prod finrank_pos.ne' hs)
    (prod_dvd finrank_pos.ne' hs)).trans (prod_dvd_prod_iff finrank_pos.ne' hs ht)

private lemma layer_injective (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    {s t : Multiset K[X]} (hs : s ≤ factors K (finrank K L)) (ht : t ≤ factors K (finrank K L))
    (h : layer σ s = layer σ t) : s = t :=
  le_antisymm ((layer_le_iff σ hσ hs ht).1 h.le) ((layer_le_iff σ hσ ht hs).1 h.ge)

private lemma exists_layer (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (V : Submodule K L) (hV : ∀ x ∈ V, σ x ∈ V) :
    ∃ s ≤ factors K (finrank K L), V = layer σ s := by
  obtain ⟨d, ⟨hd, hdf, rfl⟩, -⟩ := (cyclic_invariant_subspaces σ hσ).2.1 V hV
  obtain ⟨s, hs, rfl⟩ := exists_factors_of_dvd finrank_pos.ne' hd hdf
  exact ⟨s, hs, rfl⟩

private lemma isGreatest_chain (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    IsGreatest {m : ℕ∞ | ∃ c : Set (Submodule K L), (∀ V ∈ c, ∀ x ∈ V, σ x ∈ V) ∧
      IsChain (· ≤ ·) c ∧ c.encard = m} ((factors K (finrank K L)).card + 1 : ℕ) := by
  classical
  set S := factors K (finrank K L)
  constructor
  · obtain ⟨l, hl⟩ : ∃ l : List K[X], (l : Multiset K[X]) = S := ⟨_, S.coe_toList⟩
    have hlen : l.length = S.card := by rw [← hl, Multiset.coe_card]
    have hsub : ∀ i, ((l.take i : List K[X]) : Multiset K[X]) ≤ S := fun i => by
      rw [← hl]; exact Multiset.coe_le.2 (List.take_sublist i l).subperm
    let f : Fin (S.card + 1) → Submodule K L := fun i => layer σ (l.take i)
    have hmono : Monotone f := fun i j hij => (layer_le_iff σ hσ (hsub i) (hsub j)).2
      (Multiset.coe_le.2 (List.take_sublist_take_left hij).subperm)
    have hinj : Function.Injective f := fun i j hij => by
      have h := congrArg Multiset.card (layer_injective σ hσ (hsub i) (hsub j) hij)
      simp only [Multiset.coe_card, List.length_take, hlen] at h
      ext; omega
    refine ⟨Set.range f, ?_, hmono.isChain_range, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact layer_invariant σ hσ (hsub i)
    · rw [← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ]; simp
  · rintro m ⟨c, hc, hchain, rfl⟩
    choose! g hg hgV using fun V (hV : V ∈ c) => exists_layer σ hσ V (hc V hV)
    have hinj : Set.InjOn (fun V => (g V).card) c := by
      intro V hV W hW hVW
      have hVW : (g V).card = (g W).card := hVW
      by_contra hne
      rcases hchain hV hW hne with h | h
      · rw [hgV V hV, hgV W hW, layer_le_iff σ hσ (hg V hV) (hg W hW)] at h
        exact hne (by rw [hgV V hV, hgV W hW, Multiset.eq_of_le_of_card_le h hVW.ge])
      · change W ≤ V at h
        rw [hgV V hV, hgV W hW, layer_le_iff σ hσ (hg W hW) (hg V hV)] at h
        exact hne (by rw [hgV V hV, hgV W hW, Multiset.eq_of_le_of_card_le h hVW.le])
    have hmaps : Set.MapsTo (fun V => (g V).card) c (Finset.range (S.card + 1) : Set ℕ) := by
      intro V hV
      simpa [Nat.lt_succ_iff] using Multiset.card_le_card (hg V hV)
    refine (Set.encard_le_encard_of_injOn hmaps hinj).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- **Number of invariant subspaces and longest chains.**  Let `L/K` be a cyclic Galois extension of
degree `n` with generator `σ`, let `ν` be the largest power of the characteristic exponent `p`
dividing `n`, and let `r` be the number of monic irreducible divisors of `X ^ n - 1` over `K`.  Then
exactly `(ν + 1) ^ r` subspaces of `L` are invariant under `σ`, and the longest chains of invariant
subspaces have `ν * r + 1` members. -/
theorem invariant_subspaces_count (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    Nat.card {V : Submodule K L // ∀ x ∈ V, σ x ∈ V} =
        (ordProj[p] (finrank K L) + 1) ^
          {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ X ^ finrank K L - 1}.ncard ∧
      IsGreatest {m : ℕ∞ | ∃ c : Set (Submodule K L), (∀ V ∈ c, ∀ x ∈ V, σ x ∈ V) ∧
          IsChain (· ≤ ·) c ∧ c.encard = m}
        (ordProj[p] (finrank K L) *
          {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ X ^ finrank K L - 1}.ncard + 1 : ℕ) := by
  classical
  have hn0 : finrank K L ≠ 0 := finrank_pos.ne'
  rw [ncard_irreducible_eq hn0]
  constructor
  · let e : {s // s ∈ Finset.Iic (factors K (finrank K L))} →
        {V : Submodule K L // ∀ x ∈ V, σ x ∈ V} :=
      fun s => ⟨layer σ s.1, layer_invariant σ hσ (Finset.mem_Iic.1 s.2)⟩
    have he : Function.Bijective e := by
      constructor
      · intro s t h
        exact Subtype.ext (layer_injective σ hσ (Finset.mem_Iic.1 s.2) (Finset.mem_Iic.1 t.2)
          (congrArg Subtype.val h))
      · rintro ⟨V, hV⟩
        obtain ⟨s, hs, rfl⟩ := exists_layer σ hσ V hV
        exact ⟨⟨s, Finset.mem_Iic.2 hs⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card, Fintype.card_coe,
      Multiset.card_Iic, Finset.prod_congr rfl fun P hP => by
        rw [count_factors p hn0 (Multiset.mem_toFinset.1 hP)], Finset.prod_const]
  · have hcard : (factors K (finrank K L)).card =
        ordProj[p] (finrank K L) * (factors K (finrank K L)).toFinset.card := by
      rw [← Multiset.toFinset_sum_count_eq, Finset.sum_congr rfl fun P hP =>
        count_factors p hn0 (Multiset.mem_toFinset.1 hP), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hcard]
    exact isGreatest_chain σ hσ

/-! ### Complete flags -/

private lemma prod_X_sub_C_monic_natDegree (s : List K) :
    (s.map (fun r => X - C r)).prod.Monic ∧
      (s.map (fun r => X - C r)).prod.natDegree = s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨(monic_X_sub_C a).mul ih.1, ?_⟩
    rw [(monic_X_sub_C a).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]; ring

/-- **Complete invariant flags.**  Let `L/K` be a cyclic Galois extension of degree `n` with
generator `σ`.  A complete flag of `σ`-invariant subspaces, one subspace of each dimension from `0`
to `n`, exists if and only if `X ^ n - 1` is a product of linear factors over `K`. -/
theorem exists_invariant_flag_iff (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    (∃ V : Fin (finrank K L + 1) → Submodule K L, Monotone V ∧ (∀ i, ∀ x ∈ V i, σ x ∈ V i) ∧
        ∀ i, finrank K (V i) = i) ↔ (X ^ finrank K L - 1 : K[X]).Splits := by
  classical
  obtain ⟨hker, hex, hle⟩ := cyclic_invariant_subspaces σ hσ
  set n := finrank K L with hn
  have hn0 : n ≠ 0 := Module.finrank_pos.ne'
  have hfm : (X ^ n - 1 : K[X]).Monic := monic_X_pow_sub_one hn0
  have hfdeg : (X ^ n - 1 : K[X]).natDegree = n := by rw [← C_1, natDegree_X_pow_sub_C]
  constructor
  · rintro ⟨V, hmono, hinv, hdim⟩
    choose d hd _ using fun i => hex (V i) (hinv i)
    have hdeg : ∀ i, (d i).natDegree = i := fun i => by
      rw [← (hker (d i) (hd i).1 (hd i).2.1).2, ← (hd i).2.2, hdim i]
    have hsplit : ∀ i : ℕ, ∀ hi : i < n + 1, (d ⟨i, hi⟩).Splits := by
      intro i
      induction i with
      | zero =>
        intro hi
        rw [eq_one_of_monic_natDegree_zero (hd _).1 (hdeg _)]
        exact Splits.one
      | succ i ih =>
        intro hi
        have hVle : V ⟨i, by omega⟩ ≤ V ⟨i + 1, hi⟩ := hmono (Fin.mk_le_mk.2 (Nat.le_succ i))
        rw [(hd ⟨i, by omega⟩).2.2, (hd ⟨i + 1, hi⟩).2.2] at hVle
        obtain ⟨e, he⟩ := (hle _ _ (hd _).1 (hd _).2.1).1 hVle
        have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact (hd _).1.ne_zero he
        have hedeg : e.natDegree = 1 := by
          have := congrArg natDegree he
          rw [natDegree_mul (hd _).1.ne_zero he0, hdeg, hdeg] at this
          simp only at this
          omega
        rw [he]
        exact (ih (by omega)).mul (Splits.of_natDegree_eq_one hedeg)
    have hlast : (X ^ n - 1 : K[X]) = d (Fin.last n) := by
      apply eq_of_monic_of_dvd_of_natDegree_le (hd _).1 hfm (hd _).2.1
      rw [hdeg, hfdeg]; simp
    rw [hlast]; exact hsplit n (by omega)
  · intro hs
    set l := (X ^ n - 1 : K[X]).roots.toList
    have hl : l.length = n := by
      rw [Multiset.length_toList, splits_iff_card_roots.1 hs, hfdeg]
    have hprod : (l.map (fun r => X - C r)).prod = X ^ n - 1 := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe,
        show (l : Multiset K) = (X ^ n - 1 : K[X]).roots from Multiset.coe_toList _]
      exact (hs.eq_prod_roots_of_monic hfm).symm
    let d : ℕ → K[X] := fun i => ((l.take i).map (fun r => X - C r)).prod
    have hdm : ∀ i, (d i).Monic := fun i => (prod_X_sub_C_monic_natDegree _).1
    have hdd : ∀ {i j}, i ≤ j → d i ∣ d j := by
      intro i j hij
      apply List.Sublist.prod_dvd_prod
      exact (List.take_sublist_take_left hij).map (fun r => X - C r)
    have hdf : ∀ i, d i ∣ X ^ n - 1 := fun i => by
      rw [← hprod]
      exact List.Sublist.prod_dvd_prod ((List.take_sublist i l).map (fun r => X - C r))
    refine ⟨fun i => LinearMap.ker (aeval σ.toLinearMap (d i)), ?_,
      fun i => (hker _ (hdm i) (hdf i)).1, fun i => ?_⟩
    · intro i j hij
      exact (hle _ _ (hdm i) (hdf i)).2 (hdd (Fin.le_def.1 hij))
    · rw [(hker _ (hdm i) (hdf i)).2, (prod_X_sub_C_monic_natDegree _).2, List.length_take, hl]
      have := i.2; omega

end Lattice

end D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains
