/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The Frobenius-stable subspaces of a finite field, their number, their chains and flags, and the zeros of the iterates of x^q - x. -/

/-
admission_basis: escape-witness
powSubSelf: definition; consumers: the modules `ShiftWords`, `LayerRigidity` and `CantorBases` of
  this directory.
frobenius_stable_subspaces: content.  escape_witness: the irreducible factors of `X ^ n - 1` over a
  field with `q` elements correspond to the orbits of multiplication by `q` on the residues modulo
  `m`, where `m` is the part of `n` prime to the characteristic, and all of them have degree one
  exactly when `m` divides `q - 1`.
zeros_iterate_pow_sub_self: content.  escape_witness: the zeros of the iterates of `z ↦ z ^ q - z`
  in the finite field stop growing at the largest power of the characteristic dividing the degree.
  If the iterate of order `n - 1` is the trace, then the one of order `n` vanishes, and the degree
  is such a power.  Consumers: the modules `ShiftWords`, `LayerRigidity`, `CantorBases` and
  `CornerCubes` of this directory.
-/

import D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains
import D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree
import D5.S3.LinearAlgebra.GaloisSubspaces.StableChains
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# The Frobenius map of a finite field

Let `K` be a finite field with `q` elements and characteristic `p`, and let `L/K` be an extension of
degree `n = ν * m` with `ν` a power of `p` and `m` prime to `p`.  The `K`-subspaces of `L` stable
under `z ↦ z ^ q` are counted, their longest chains are measured, and the cases with a single chain
and with a complete flag are determined.  The second theorem describes the zeros in `L` of the
iterates of the polynomial map `z ↦ z ^ q - z`.
-/

set_option autoImplicit false

open Polynomial Module

namespace D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice

open CyclicExtensions InvariantChains StableChains PrimePowerDegree

/-! ### Irreducible factors of `X ^ n - 1` over a finite field -/

section Factors
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Finite K] [CharP K p]

omit [Fact p.Prime] [Finite K] in
private lemma cast_ne_zero {d : ℕ} (hd : ¬ p ∣ d) : (d : K) ≠ 0 := by
  rwa [Ne, CharP.cast_eq_zero_iff K p]

private lemma ncard_cyclotomic {d : ℕ} (hd : ¬ p ∣ d) :
    {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ cyclotomic d K}.ncard =
      d.totient / orderOf ((Nat.card K : ℕ) : ZMod d) := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨f, -, hf⟩ := FiniteField.card K p
  have hcop : p.Coprime d := (Fact.out : p.Prime).coprime_iff_not_dvd.2 hd
  have hset : {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ cyclotomic d K} =
      ((UniqueFactorizationMonoid.normalizedFactors (cyclotomic d K)).toFinset : Set K[X]) := by
    ext P
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff
      (cyclotomic_ne_zero d K)]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  rw [hset, Set.ncard_coe_finset, normalizedFactors_cyclotomic_card hf hcop, ← orderOf_units,
    ZMod.coe_unitOfCoprime, Nat.card_eq_fintype_card, hf]

omit [Fact p.Prime] [Finite K] in
private lemma cyclotomic_disjoint {d e : ℕ} (hd : ¬ p ∣ d) (he : ¬ p ∣ e) {P : K[X]}
    (hP : Irreducible P) (h1 : P ∣ cyclotomic d K) (h2 : P ∣ cyclotomic e K) : d = e := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) P hP.degree_pos.ne'
  have key : ∀ {c : ℕ}, ¬ p ∣ c → P ∣ cyclotomic c K → IsPrimitiveRoot x c := by
    intro c hc h
    have : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap' K p
    have : NeZero ((c : ℕ) : AlgebraicClosure K) := ⟨cast_ne_zero p hc⟩
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic c (algebraMap K (AlgebraicClosure K)), IsRoot,
      eval_map_algebraMap]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero h hx
  exact (key hd h1).unique (key he h2)

private lemma ncard_irreducible {n : ℕ} (hn : n ≠ 0) :
    {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ X ^ n - 1}.ncard =
      ∑ d ∈ (ordCompl[p] n).divisors, d.totient / orderOf ((Nat.card K : ℕ) : ZMod d) := by
  classical
  have hp : p.Prime := Fact.out
  set m := ordCompl[p] n
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hpm (h ▸ dvd_zero p)
  have hpd : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h =>
    hpm (h.trans (Nat.dvd_of_mem_divisors hd))
  have hfac : (X ^ n - 1 : K[X]) = (∏ d ∈ m.divisors, cyclotomic d K) ^ ordProj[p] n := by
    rw [prod_cyclotomic_eq_X_pow_sub_one hm, sub_pow_expChar_pow, one_pow, ← pow_mul,
      Nat.div_mul_cancel (Nat.ordProj_dvd n p)]
  have hset : {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ X ^ n - 1} =
      ⋃ d ∈ m.divisors, {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ cyclotomic d K} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hfac] at h3
      obtain ⟨d, hd, hPd⟩ := (h2.prime.dvd_finsetProd_iff _).1 (h2.prime.dvd_of_dvd_pow h3)
      exact ⟨d, hd, h1, h2, hPd⟩
    · rintro ⟨d, hd, h1, h2, h3⟩
      refine ⟨h1, h2, h3.trans ?_⟩
      rw [hfac]
      exact (Finset.dvd_prod_of_mem (fun d => cyclotomic d K) hd).trans
        (dvd_pow_self _ (Nat.ordProj_pos n p).ne')
  have hfin : ∀ d, {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ cyclotomic d K}.Finite := fun d =>
    (UniqueFactorizationMonoid.normalizedFactors (cyclotomic d K)).toFinset.finite_toSet.subset
      fun P hP => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff
          (cyclotomic_ne_zero d K)]
        exact ⟨hP.2.1, hP.1, hP.2.2⟩
  have hsum : (⋃ d ∈ m.divisors,
      {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ cyclotomic d K}).ncard =
      ∑ d ∈ m.divisors, {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ cyclotomic d K}.ncard := by
    have : (⋃ d ∈ m.divisors, {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ cyclotomic d K}) =
        ((m.divisors.biUnion fun d => (hfin d).toFinset : Finset K[X]) : Set K[X]) := by
      ext P; simp
    rw [this, Set.ncard_coe_finset, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun d _ => (Set.ncard_eq_toFinset_card _ (hfin d)).symm
    · intro d hd e he hde
      rw [Function.onFun, Finset.disjoint_left]
      intro P hP hP'
      rw [Set.Finite.mem_toFinset] at hP hP'
      exact hde (cyclotomic_disjoint p (hpd d hd) (hpd e he) hP.2.1 hP.2.2 hP'.2.2)
  rw [hset, hsum]
  exact Finset.sum_congr rfl fun d hd => ncard_cyclotomic p (hpd d hd)

private lemma X_pow_sub_one_splits_iff {n : ℕ} (hn : n ≠ 0) :
    (X ^ n - 1 : K[X]).Splits ↔ ordCompl[p] n ∣ Nat.card K - 1 := by
  classical
  have := Fintype.ofFinite K
  have hp : p.Prime := Fact.out
  set m := ordCompl[p] n
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn
  have hm0 : (m : K) ≠ 0 := cast_ne_zero p hpm
  have hm : m ≠ 0 := fun h => hm0 (by rw [h, Nat.cast_zero])
  have hfac : (X ^ n - 1 : K[X]) = (X ^ m - 1) ^ ordProj[p] n := by
    rw [sub_pow_expChar_pow, one_pow, ← pow_mul, Nat.div_mul_cancel (Nat.ordProj_dvd n p)]
  have hmon : (X ^ m - 1 : K[X]).Monic := by simpa using monic_X_pow_sub_C (1 : K) hm
  have hsplit : (X ^ n - 1 : K[X]).Splits ↔ (X ^ m - 1 : K[X]).Splits := by
    rw [hfac]
    exact ⟨fun h => h.of_dvd (pow_ne_zero _ hmon.ne_zero)
      (dvd_pow_self _ (Nat.ordProj_pos n p).ne'), fun h => h.pow _⟩
  rw [hsplit, Nat.card_eq_fintype_card]
  constructor
  · intro h
    have : NeZero m := ⟨hm⟩
    have hsep : (X ^ m - C (1 : K)).Separable := separable_X_pow_sub_C 1 hm0 one_ne_zero
    have hnd : (nthRoots m (1 : K)).Nodup := nodup_roots hsep
    have hcard : Multiset.card (nthRoots m (1 : K)) = m := by
      have := splits_iff_card_roots.1 h
      rw [nthRoots, C_1, this, ← C_1, natDegree_X_pow_sub_C]
    have hru : Nat.card (rootsOfUnity m K) = m := by
      rw [Nat.card_congr (rootsOfUnityEquivNthRoots K m),
        Nat.card_congr (Equiv.subtypeEquivRight (fun x => (Multiset.mem_toFinset).symm)),
        Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd, hcard]
    have := Subgroup.card_subgroup_dvd_card (rootsOfUnity m K)
    rwa [hru, Nat.card_eq_fintype_card, Fintype.card_units] at this
  · rintro ⟨c, hc⟩
    have h1 : (X ^ m - 1 : K[X]) ∣ X ^ (Fintype.card K - 1) - 1 := by
      rw [hc, pow_mul]; simpa using sub_dvd_pow_sub_pow (X ^ m : K[X]) 1 c
    have h2 : (X ^ (Fintype.card K - 1) - 1 : K[X]) ∣ X ^ Fintype.card K - X :=
      ⟨X, by rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]⟩
    have h3 : (X ^ Fintype.card K - X : K[X]).Splits := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
      rfl
    exact h3.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card) (h1.trans h2)

end Factors

/-! ### The Frobenius map -/

/-- For a finite field `K` with `q` elements and a field `L` over `K`, the `K`-linear map
`z ↦ z ^ q - z` of `L`. -/
noncomputable def powSubSelf (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite K] :
    Module.End K L where
  toFun z := z ^ Nat.card K - z
  map_add' x y := by
    have := Fintype.ofFinite K
    have h := map_add (FiniteField.frobeniusAlgHom K L) x y
    simp only [FiniteField.frobeniusAlgHom_apply] at h
    rw [Nat.card_eq_fintype_card, h]; ring
  map_smul' c x := by
    have := Fintype.ofFinite K
    have h := map_smul (FiniteField.frobeniusAlgHom K L) c x
    simp only [FiniteField.frobeniusAlgHom_apply] at h
    rw [Nat.card_eq_fintype_card, h, RingHom.id_apply, smul_sub]

section Frobenius
variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]
  [CharP K p]

omit [Finite L] in
private lemma exists_frobenius (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite L] :
    ∃ σ : Gal(L/K), (∀ x, σ x = x ^ Nat.card K) ∧ ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have := Fintype.ofFinite K
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic K L, fun x => ?_, fun τ => ?_⟩
  · rw [Nat.card_eq_fintype_card, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  · obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 τ
    exact Subgroup.npow_mem_zpowers _ _

/-- **Frobenius-stable subspaces.**  Let `K` be a finite field with `q` elements and characteristic
`p`, and let `L/K` be an extension of degree `n = ν * m`, where `ν` is the largest power of `p`
dividing `n`.  Let `r` be the sum of `φ(d) / ord_d(q)` over the divisors `d` of `m`, where
`ord_d(q)` is the order of `q` modulo `d`.  Consider the `K`-subspaces `V` of `L` with `x ^ q ∈ V`
for all `x ∈ V`.  Their number is `(ν + 1) ^ r`.  Their longest chains have `ν * r + 1` members.
They form a single chain if and only if `n` is a power of `p`.  A complete flag of such subspaces
exists if and only if `m` divides `q - 1`. -/
theorem frobenius_stable_subspaces :
    Nat.card {V : Submodule K L // ∀ x ∈ V, x ^ Nat.card K ∈ V} =
        (ordProj[p] (finrank K L) + 1) ^ ∑ d ∈ (ordCompl[p] (finrank K L)).divisors,
          d.totient / orderOf ((Nat.card K : ℕ) : ZMod d) ∧
      IsGreatest {c : ℕ∞ | ∃ C : Set (Submodule K L), (∀ V ∈ C, ∀ x ∈ V, x ^ Nat.card K ∈ V) ∧
          IsChain (· ≤ ·) C ∧ C.encard = c}
        (ordProj[p] (finrank K L) * ∑ d ∈ (ordCompl[p] (finrank K L)).divisors,
          d.totient / orderOf ((Nat.card K : ℕ) : ZMod d) + 1 : ℕ) ∧
      (IsChain (· ≤ ·) {V : Submodule K L | ∀ x ∈ V, x ^ Nat.card K ∈ V} ↔
        ∃ a, finrank K L = p ^ a) ∧
      ((∃ V : Fin (finrank K L + 1) → Submodule K L, Monotone V ∧
          (∀ i, ∀ x ∈ V i, x ^ Nat.card K ∈ V i) ∧ ∀ i, finrank K (V i) = i) ↔
        ordCompl[p] (finrank K L) ∣ Nat.card K - 1) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hn : finrank K L ≠ 0 := finrank_pos.ne'
  obtain ⟨σ, hσ, hgen⟩ := exists_frobenius K L
  have hcount := invariant_subspaces_count p σ hgen
  have hflag := exists_invariant_flag_iff σ hgen
  simp only [hσ] at hcount hflag
  rw [ncard_irreducible p hn] at hcount
  refine ⟨hcount.1, hcount.2, ?_, hflag.trans (X_pow_sub_one_splits_iff p hn)⟩
  have hset : {V : Submodule K L | ∀ x ∈ V, x ^ Nat.card K ∈ V} =
      {V : Submodule K L | ∀ g : Gal(L/K), ∀ x ∈ V, g x ∈ V} := by
    ext V
    refine ⟨fun h g => ?_, fun h x hx => hσ x ▸ h σ x hx⟩
    have hstab : V.map σ.toLinearMap ≤ V := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hσ x).symm ▸ h x hx
    obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers.2 (hgen g))
    change ∀ x ∈ V, (σ ^ k) x ∈ V
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', AlgEquiv.mul_apply]
      exact hstab ⟨_, ih x hx, rfl⟩
  rw [hset, galois_stable_isChain_iff p, show Nat.card Gal(L/K) = finrank K L from
    IsGalois.card_aut_eq_finrank K L]
  exact and_iff_right inferInstance

omit [Finite L] in
private lemma sub_one_pow_apply {σ : Gal(L/K)} (hσ : ∀ x, σ x = x ^ Nat.card K) (k : ℕ) (z : L) :
    ((σ.toLinearMap - 1) ^ k) z = (fun z : L => z ^ Nat.card K - z)^[k] z := by
  rw [Module.End.pow_apply]
  congr 1
  funext y
  simp [hσ]

/-- **Zeros of the iterates of `z ↦ z ^ q - z`.**  Let `K` be a finite field with `q` elements and
characteristic `p`, let `L/K` be an extension of degree `n`, let `ν` be the largest power of `p`
dividing `n`, and put `N z = z ^ q - z`.  The `k`-th iterate of `N` has exactly `q ^ min k ν` zeros
in `L`.  For a power `s` of `p`, the zeros of the `s`-th iterate are the elements with
`z ^ (q ^ s) = z`.  The iterate of order `n - 1` is the trace of `L/K` if and only if `n` is a power
of `p`. -/
theorem zeros_iterate_pow_sub_self :
    (∀ k : ℕ, Nat.card {z : L // (fun z : L => z ^ Nat.card K - z)^[k] z = 0} =
        Nat.card K ^ min k (ordProj[p] (finrank K L))) ∧
      (∀ (j : ℕ) (z : L), (fun z : L => z ^ Nat.card K - z)^[p ^ j] z = 0 ↔
        z ^ Nat.card K ^ p ^ j = z) ∧
      ((∃ a, finrank K L = p ^ a) ↔ ∀ z : L, algebraMap K L (Algebra.trace K L z) =
        (fun z : L => z ^ Nat.card K - z)^[finrank K L - 1] z) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  obtain ⟨σ, hσ, hgen⟩ := exists_frobenius K L
  obtain ⟨hdim, hfix⟩ := ker_sub_one_pow p σ hgen
  have hcount : ∀ k : ℕ, Nat.card {z : L // (fun z : L => z ^ Nat.card K - z)^[k] z = 0} =
      Nat.card K ^ min k (ordProj[p] (finrank K L)) := fun k => by
    rw [← hdim k, ← Module.natCard_eq_pow_finrank]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      rw [LinearMap.mem_ker, sub_one_pow_apply hσ])
  refine ⟨hcount, fun j z => ?_, ?_, fun h => ?_⟩
  · have hpow : ∀ i : ℕ, (σ ^ i) z = z ^ Nat.card K ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hσ, ← pow_mul, pow_succ]
    rw [← sub_one_pow_apply hσ, ← LinearMap.mem_ker, hfix j, ← hpow,
      Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
      IntermediateField.mem_fixedField_iff]
    constructor
    · intro h; exact h _ (Subgroup.mem_zpowers _)
    · intro h τ hτ
      have hst : σ ^ p ^ j ∈ MulAction.stabilizer Gal(L/K) z := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h
      have := (Subgroup.zpowers_le.mpr hst) hτ
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
  · rintro ⟨a, ha⟩ z
    rw [(tower_eq_ker_and_trace p σ hgen ha K).2 z, finrank_self, sub_one_pow_apply hσ]
  · have hpos : 0 < finrank K L := finrank_pos
    have hz : ∀ z : L, (fun z : L => z ^ Nat.card K - z)^[finrank K L] z = 0 := fun z => by
      have := Fintype.ofFinite K
      rw [← Nat.succ_pred_eq_of_pos hpos, Function.iterate_succ_apply', Nat.pred_eq_sub_one, ← h z]
      simp only [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
    have hc := hcount (finrank K L)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hz), Module.natCard_eq_pow_finrank (K := K)] at hc
    have h1 := Nat.pow_right_injective (Finite.one_lt_card (α := K)) hc
    exact ⟨_, le_antisymm (h1.le.trans (min_le_right _ _))
      (Nat.le_of_dvd hpos (Nat.ordProj_dvd _ _))⟩

end Frobenius

end D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
