/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Invariant subspaces of a cyclic Galois extension of degree n are the kernels of the monic divisors of x^n - 1; which kernels of powers of sigma - 1 are fields. -/

/-
admission_basis: escape-witness
cyclic_invariant_subspaces: content.  escape_witness: the lattice of invariant subspaces of a cyclic
  Galois extension equals the lattice of monic divisors of `X ^ n - 1`.  Consumers:
  `ker_sub_one_pow` and the modules `InvariantChains` and `StableChains` of this directory.
ker_sub_one_pow: content.  escape_witness: the dimensions of `ker (σ - 1) ^ k` stop growing at the
  largest power of the characteristic dividing the degree.  Consumers:
  `ker_sub_one_pow_isField_iff` and the modules `PrimePowerDegree` and `FrobeniusLattice` of this
  directory.
ker_sub_one_pow_isField_iff: content.  escape_witness: a field among the proper members of the
  growing part of the chain lies in the fixed field of `σ ^ ν`, whose degree is `ν`, so its own
  degree `k` divides the prime power `ν`.  Consumer: the module `LayerRigidity` of this directory.
Frozen neighbours: `D5.S3.LinearAlgebra.InvariantTrajectoryDimensions` bounds dimensions of
  trajectories of one subspace under an arbitrary linear equivalence.  No frozen declaration
  classifies the invariant subspaces of a field extension.
-/

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Invariant subspaces of a cyclic Galois extension

Let `L/K` be a cyclic Galois extension of degree `n` with generator `σ`, let `p` be the
characteristic exponent of `K` and put `N = σ - 1`.  A normal basis makes `L` a cyclic module over
`K[X]` with annihilator `X ^ n - 1`.  Hence the `σ`-invariant `K`-subspaces of `L` are the kernels
`ker d(σ)` of the monic divisors `d` of `X ^ n - 1`, with `dim ker d(σ) = deg d` and with inclusion
corresponding to divisibility.  The kernels of the powers of `N` have dimension
`dim ker N ^ k = min k ν`, where `ν` is the largest power of `p` dividing `n`.  Such a kernel is a
field exactly when `k` is a power of `p` or `k ≥ ν`.

The assumption that `σ` generates the group loses nothing.  For an arbitrary element `σ` of the
group of a finite Galois extension the results apply to `L` over the fixed field of `σ`.
-/

set_option autoImplicit false

open Polynomial Module

namespace D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions

section Cyclic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `T` has cyclic vector `θ`, and the polynomials `g` with `g(T) θ = 0` are the multiples of the
monic polynomial `f`. -/
private structure CyclicData (T : Module.End K V) (θ : V) (f : K[X]) : Prop where
  monic : f.Monic
  surj : ∀ v, ∃ g : K[X], aeval T g θ = v
  ker : ∀ g : K[X], aeval T g θ = 0 ↔ f ∣ g

variable {T : Module.End K V} {θ : V} {f : K[X]}

private lemma aeval_mul_apply' (T : Module.End K V) (h g : K[X]) (θ : V) :
    aeval T (h * g) θ = aeval T h (aeval T g θ) := by
  rw [map_mul, Module.End.mul_apply]

private lemma CyclicData.mem_ker_iff (H : CyclicData T θ f) {d e : K[X]} (hde : d * e = f)
    (hd : d.Monic) (v : V) :
    v ∈ LinearMap.ker (aeval T d) ↔ ∃ g, aeval T (e * g) θ = v := by
  constructor
  · intro hv
    obtain ⟨g, rfl⟩ := H.surj v
    rw [LinearMap.mem_ker, ← aeval_mul_apply', H.ker, ← hde] at hv
    obtain ⟨c, rfl⟩ := (mul_dvd_mul_iff_left hd.ne_zero).mp hv
    exact ⟨c, rfl⟩
  · rintro ⟨g, rfl⟩
    rw [LinearMap.mem_ker, ← aeval_mul_apply', H.ker, ← mul_assoc, hde]
    exact dvd_mul_right _ _

private lemma CyclicData.finrank_ker (H : CyclicData T θ f) {d : K[X]} (hd : d.Monic)
    (hdf : d ∣ f) : finrank K (LinearMap.ker (aeval T d)) = d.natDegree := by
  obtain ⟨e, hde⟩ := hdf
  have hde' : d * e = f := hde.symm
  have he0 : e ≠ 0 := by
    rintro rfl; rw [mul_zero] at hde'; exact H.monic.ne_zero hde'.symm
  let Φ : (degreeLT K d.natDegree) →ₗ[K] LinearMap.ker (aeval T d) :=
    { toFun := fun g => ⟨aeval T (e * g.1) θ, ((CyclicData.mem_ker_iff H) hde' hd _).2 ⟨g.1, rfl⟩⟩
      map_add' := by intro a b; ext; simp [mul_add]
      map_smul' := by intro a b; ext; simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have h0 : aeval T (e * g.1) θ = 0 := congrArg Subtype.val hg
    rw [H.ker, ← hde', mul_comm d e] at h0
    have hdg : d ∣ g.1 := (mul_dvd_mul_iff_left he0).mp h0
    have hdeg : g.1.degree < d.degree := by
      have := g.2
      rw [mem_degreeLT] at this
      rw [degree_eq_natDegree hd.ne_zero]; exact this
    ext1
    exact eq_zero_of_dvd_of_degree_lt hdg hdeg
  have hsurj : Function.Surjective Φ := by
    rintro ⟨v, hv⟩
    obtain ⟨c, rfl⟩ := ((CyclicData.mem_ker_iff H) hde' hd v).1 hv
    refine ⟨⟨c %ₘ d, ?_⟩, ?_⟩
    · rw [mem_degreeLT, ← degree_eq_natDegree hd.ne_zero]
      exact degree_modByMonic_lt _ hd
    · ext1
      show aeval T (e * (c %ₘ d)) θ = aeval T (e * c) θ
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, H.ker]
      have : e * (c %ₘ d) - e * c = f * (-(c /ₘ d)) := by
        have key := modByMonic_add_div c d
        linear_combination e * key - (c /ₘ d) * hde'
      rw [this]; exact dvd_mul_right _ _
  rw [← (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq,
    (degreeLTEquiv K d.natDegree).finrank_eq, finrank_fin_fun]

private lemma CyclicData.ker_le_iff (H : CyclicData T θ f) {d d' : K[X]} (hd : d.Monic)
    (hdf : d ∣ f) : LinearMap.ker (aeval T d) ≤ LinearMap.ker (aeval T d') ↔ d ∣ d' := by
  obtain ⟨e, hde⟩ := hdf
  have hde' : d * e = f := hde.symm
  have he0 : e ≠ 0 := by
    rintro rfl; rw [mul_zero] at hde'; exact H.monic.ne_zero hde'.symm
  constructor
  · intro hle
    have hmem : aeval T (e * 1) θ ∈ LinearMap.ker (aeval T d) :=
      ((CyclicData.mem_ker_iff H) hde' hd _).2 ⟨1, rfl⟩
    have := hle hmem
    rw [LinearMap.mem_ker, ← aeval_mul_apply', H.ker, ← hde', mul_one, mul_comm d' e,
      mul_comm d e] at this
    exact (mul_dvd_mul_iff_left he0).mp this
  · rintro ⟨c, rfl⟩ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [mul_comm, map_mul, Module.End.mul_apply, hv, map_zero]

/-- every `T`-invariant subspace is `ker d(T)` for a monic divisor `d` of `f`. -/
private lemma CyclicData.exists_of_invariant (H : CyclicData T θ f) (U : Submodule K V)
    (hU : ∀ v ∈ U, T v ∈ U) :
    ∃ d : K[X], d.Monic ∧ d ∣ f ∧ U = LinearMap.ker (aeval T d) := by
  classical
  have hpoly : ∀ (q : K[X]) v, v ∈ U → aeval T q v ∈ U := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => intro v hv; simpa using U.smul_mem a hv
    | add p q hp hq => intro v hv; simpa using U.add_mem (hp v hv) (hq v hv)
    | monomial n a ih =>
      intro v hv
      have : aeval T (C a * X ^ (n + 1)) v = aeval T (C a * X ^ n) (T v) := by
        rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
      rw [this]; exact ih _ (hU v hv)
  -- the ideal of polynomials sending θ into U
  let I : Ideal K[X] :=
    { carrier := {g | aeval T g θ ∈ U}
      add_mem' := by intro a b ha hb; simpa using U.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c g hg
        simp only [Set.mem_ofPred_eq, smul_eq_mul, aeval_mul_apply'] at hg ⊢
        exact hpoly c _ hg }
  have hfI : f ∈ I := by show aeval T f θ ∈ U; rw [(H.ker f).2 dvd_rfl]; exact U.zero_mem
  obtain ⟨g0, hg0⟩ := (IsPrincipalIdealRing.principal I).principal
  have hg0' : I = Ideal.span {g0} := hg0
  have hg0ne : g0 ≠ 0 := by
    rintro rfl
    rw [hg0', Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hfI
    exact H.monic.ne_zero hfI
  set h := normalize g0 with hh
  have hmon : h.Monic := Polynomial.monic_normalize hg0ne
  have hspan : I = Ideal.span {h} := by
    rw [hg0', hh, Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize g0)]
  have hmemI : ∀ g, aeval T g θ ∈ U ↔ h ∣ g := by
    intro g
    rw [← Ideal.mem_span_singleton, ← hspan]; rfl
  obtain ⟨d, hd⟩ : h ∣ f := (hmemI f).1 hfI
  have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hd; exact H.monic.ne_zero hd
  have hdmon : d.Monic := by
    have := H.monic; rw [hd] at this; exact hmon.of_mul_monic_left this
  refine ⟨d, hdmon, ⟨h, by rw [hd, mul_comm]⟩, ?_⟩
  ext v
  rw [(CyclicData.mem_ker_iff H) (show d * h = f by rw [hd, mul_comm]) hdmon]
  constructor
  · intro hv
    obtain ⟨g, rfl⟩ := H.surj v
    obtain ⟨c, rfl⟩ := (hmemI g).1 hv
    exact ⟨c, rfl⟩
  · rintro ⟨g, rfl⟩
    exact (hmemI _).2 (dvd_mul_right _ _)

end Cyclic

/-! ### The factor `X - 1` of `X ^ n - 1` -/

section Arithmetic
variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]

/-- The cofactor `m = n / ν` is nonzero in `K`. -/
private lemma cast_ordCompl_ne_zero {n : ℕ} (hn : n ≠ 0) : ((ordCompl[p] n : ℕ) : K) ≠ 0 := by
  cases ‹ExpChar K p› with
  | zero => simpa using hn
  | prime hp =>
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_ordCompl hp hn

/-- `Φ = 1 + X + ⋯ + X ^ (m - 1)` with `m = n / ν`. -/
private noncomputable def cofactor (K : Type*) [Field K] (p n : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (ordCompl[p] n), (X : K[X]) ^ i

private lemma X_pow_sub_one_factor (n : ℕ) :
    (X ^ n - 1 : K[X]) = (X - 1) ^ ordProj[p] n * cofactor K p n ^ ordProj[p] n := by
  rw [← mul_pow, cofactor, mul_comm, geom_sum_mul, sub_pow_expChar_pow, one_pow, ← pow_mul,
    Nat.div_mul_cancel (Nat.ordProj_dvd n p)]

private lemma isCoprime_cofactor {n : ℕ} (hn : n ≠ 0) (j k : ℕ) :
    IsCoprime (cofactor K p n ^ j) ((X - 1 : K[X]) ^ k) := by
  have h1 : IsCoprime (X - 1 : K[X]) (cofactor K p n) := by
    rw [show (X - 1 : K[X]) = X - C 1 by simp, (irreducible_X_sub_C 1).coprime_iff_not_dvd,
      dvd_iff_isRoot, IsRoot, show (cofactor K p n).eval 1 = ((ordCompl[p] n : ℕ) : K) by
        simp [cofactor, eval_geom_sum]]
    exact cast_ordCompl_ne_zero p hn
  exact (h1.symm.pow_left).pow_right

end Arithmetic

/-! ### Cyclic Galois extensions -/

section Galois
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma toLinearMap_pow_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : Gal(L/K)) (i : ℕ) (x : L) : (σ.toLinearMap ^ i) x = (σ ^ i) x := by
  rw [← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply]

private lemma orderOf_generator (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    orderOf σ = finrank K L := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]

private lemma aeval_X_pow_sub_one_generator (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    aeval σ.toLinearMap (X ^ finrank K L - 1 : K[X]) = 0 := by
  ext x
  simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, LinearMap.zero_apply,
    Module.End.one_apply, toLinearMap_pow_apply, ← orderOf_generator σ hσ, pow_orderOf_eq_one,
    AlgEquiv.one_apply, sub_self]

private lemma cyclicData_generator (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    CyclicData σ.toLinearMap (IsGalois.normalBasis K L 1) (X ^ finrank K L - 1) := by
  classical
  set n := finrank K L with hn
  set b := IsGalois.normalBasis K L
  have hn0 : n ≠ 0 := Module.finrank_pos.ne'
  have hord := orderOf_generator σ hσ
  have hf : (X ^ n - 1 : K[X]).Monic := monic_X_pow_sub_C 1 hn0
  have hfdeg : (X ^ n - 1 : K[X]).natDegree = n := by rw [← C_1, natDegree_X_pow_sub_C]
  have hb : ∀ i : ℕ, aeval σ.toLinearMap (X ^ i : K[X]) (b 1) = b (σ ^ i) := by
    intro i
    rw [map_pow, aeval_X, toLinearMap_pow_apply]
    exact (IsGalois.normalBasis_apply (σ ^ i)).symm
  refine ⟨hf, ?_, ?_⟩
  · intro v
    let ε : K[X] →ₗ[K] L := (LinearMap.applyₗ (b 1)) ∘ₗ (aeval σ.toLinearMap).toLinearMap
    have hrange : LinearMap.range ε = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨τ, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp
        ((mem_zpowers_iff_mem_range_orderOf (x := σ) (y := τ)).mp (hσ τ))
      exact ⟨X ^ i, hb i⟩
    obtain ⟨g, hg⟩ := LinearMap.range_eq_top.mp hrange v
    exact ⟨g, hg⟩
  · intro g
    constructor
    · intro hg
      rw [← modByMonic_eq_zero_iff_dvd hf]
      set r := g %ₘ (X ^ n - 1)
      have hr : aeval σ.toLinearMap r (b 1) = 0 := by
        have := modByMonic_add_div g (X ^ n - 1 : K[X])
        rw [← this, map_add, map_mul, aeval_X_pow_sub_one_generator σ hσ, zero_mul,
          add_zero] at hg
        exact hg
      have hdeg : r.natDegree < n := by
        have := natDegree_modByMonic_lt g hf (by
          intro h1
          have := congrArg natDegree h1
          rw [hfdeg, natDegree_one] at this
          exact hn0 this)
        rwa [hfdeg] at this
      rw [aeval_eq_sum_range' hdeg] at hr
      simp only [LinearMap.sum_apply, LinearMap.smul_apply] at hr
      have hr' : ∑ i : Fin n, r.coeff i • b (σ ^ (i : ℕ)) = 0 := by
        rw [← hr, Finset.sum_range (fun i => r.coeff i • (σ.toLinearMap ^ i) (b 1))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toLinearMap_pow_apply, ← IsGalois.normalBasis_apply]
      have hinj : Function.Injective fun i : Fin n => σ ^ (i : ℕ) := by
        intro i j hij
        have := (pow_eq_pow_iff_modEq).mp hij
        rw [hord] at this
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this i.2 j.2)
      have hli := b.linearIndependent.comp _ hinj
      have hc := Fintype.linearIndependent_iff.mp hli (fun i => r.coeff i) hr'
      ext i
      rw [coeff_zero]
      by_cases hi : i < n
      · exact hc ⟨i, hi⟩
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rintro ⟨c, rfl⟩
      rw [map_mul, aeval_X_pow_sub_one_generator σ hσ, zero_mul, LinearMap.zero_apply]

private lemma ker_aeval_invariant {V : Type*} [AddCommGroup V] [Module K V] (T : Module.End K V)
    (d : K[X]) : ∀ x ∈ LinearMap.ker (aeval T d), T x ∈ LinearMap.ker (aeval T d) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have : aeval T d (T x) = aeval T (d * X) x := by rw [map_mul, aeval_X, Module.End.mul_apply]
  rw [this, mul_comm, map_mul, aeval_X, Module.End.mul_apply, hx, map_zero]

/-- **Invariant subspaces of a cyclic Galois extension.**  Let `L/K` be a cyclic Galois extension
of degree `n` with generator `σ`.  Then `d ↦ ker d(σ)` is an isomorphism from the monic divisors of
`X ^ n - 1`, ordered by divisibility, onto the `σ`-invariant `K`-subspaces of `L`, ordered by
inclusion, and `dim ker d(σ) = deg d`. -/
theorem cyclic_invariant_subspaces (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    (∀ d : K[X], d.Monic → d ∣ X ^ finrank K L - 1 →
        (∀ x ∈ LinearMap.ker (aeval σ.toLinearMap d),
          σ x ∈ LinearMap.ker (aeval σ.toLinearMap d)) ∧
        finrank K (LinearMap.ker (aeval σ.toLinearMap d)) = d.natDegree) ∧
    (∀ V : Submodule K L, (∀ x ∈ V, σ x ∈ V) →
        ∃! d : K[X], d.Monic ∧ d ∣ X ^ finrank K L - 1 ∧
          V = LinearMap.ker (aeval σ.toLinearMap d)) ∧
    (∀ d d' : K[X], d.Monic → d ∣ X ^ finrank K L - 1 →
        (LinearMap.ker (aeval σ.toLinearMap d) ≤ LinearMap.ker (aeval σ.toLinearMap d') ↔
          d ∣ d')) := by
  have H := cyclicData_generator σ hσ
  refine ⟨fun d hd hdf => ⟨ker_aeval_invariant _ d, (CyclicData.finrank_ker H) hd hdf⟩, ?_,
    fun d d' hd hdf => (CyclicData.ker_le_iff H) hd hdf⟩
  intro V hV
  obtain ⟨d, hd, hdf, rfl⟩ := (CyclicData.exists_of_invariant H) V hV
  refine ⟨d, ⟨hd, hdf, rfl⟩, ?_⟩
  rintro d' ⟨hd', hd'f, heq⟩
  have h1 : d ∣ d' := ((CyclicData.ker_le_iff H) hd hdf).1 heq.le
  have h2 : d' ∣ d := ((CyclicData.ker_le_iff H) hd' hd'f).1 heq.ge
  exact eq_of_monic_of_associated hd' hd (associated_of_dvd_dvd h2 h1)

private lemma aeval_X_sub_one_pow {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : Gal(L/K)) (k : ℕ) :
    aeval σ.toLinearMap ((X - 1 : K[X]) ^ k) = (σ.toLinearMap - 1) ^ k := by
  simp

private lemma CyclicData.mem_ker_iff_dvd {V : Type*} [AddCommGroup V] [Module K V]
    {T : Module.End K V} {θ : V} {f : K[X]} (H : CyclicData T θ f) (h g : K[X]) :
    aeval T g θ ∈ LinearMap.ker (aeval T h) ↔ f ∣ h * g := by
  rw [LinearMap.mem_ker, ← aeval_mul_apply', H.ker]

private lemma ker_sub_one_pow_eq (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {k : ℕ} (hk : ordProj[p] (finrank K L) ≤ k) :
    LinearMap.ker ((σ.toLinearMap - 1) ^ k) =
      LinearMap.ker ((σ.toLinearMap - 1) ^ ordProj[p] (finrank K L)) := by
  have H := cyclicData_generator σ hσ
  have hn0 : finrank K L ≠ 0 := Module.finrank_pos.ne'
  ext v
  obtain ⟨g, rfl⟩ := H.surj v
  rw [← aeval_X_sub_one_pow, ← aeval_X_sub_one_pow, CyclicData.mem_ker_iff_dvd H,
    CyclicData.mem_ker_iff_dvd H, X_pow_sub_one_factor p (finrank K L)]
  constructor
  · intro h
    have h1 := dvd_trans (dvd_mul_left _ _) h
    have h2 := (isCoprime_cofactor p hn0 _ k).dvd_of_dvd_mul_left h1
    exact mul_dvd_mul_left _ h2
  · intro h
    exact h.trans (mul_dvd_mul_right (pow_dvd_pow _ hk) _)

/-- Let `N = σ - 1` for a generator `σ` of the group of the cyclic Galois extension `L/K`, and let
`p` be the characteristic exponent of `K`.  Then `dim ker N ^ k = min k ν` for every `k`, where `ν`
is the largest power of `p` dividing `[L : K]`.  For every power `q` of `p` the kernel of `N ^ q` is
the fixed field of `σ ^ q`.  This second statement does not depend on `σ` being a generator. -/
theorem ker_sub_one_pow (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    (∀ k : ℕ, finrank K (LinearMap.ker ((σ.toLinearMap - 1) ^ k)) =
      min k (ordProj[p] (finrank K L))) ∧
    ∀ j : ℕ, LinearMap.ker ((σ.toLinearMap - 1) ^ p ^ j) =
      Subalgebra.toSubmodule
        (IntermediateField.fixedField (Subgroup.zpowers (σ ^ p ^ j))).toSubalgebra := by
  refine ⟨fun k => ?_, fun j => ?_⟩
  · have key : ∀ j ≤ ordProj[p] (finrank K L),
        finrank K (LinearMap.ker ((σ.toLinearMap - 1) ^ j)) = j := by
      intro j hj
      have hmon : ((X - 1 : K[X]) ^ j).Monic := by simpa using (monic_X_sub_C (1 : K)).pow j
      rw [← aeval_X_sub_one_pow, ((cyclic_invariant_subspaces σ hσ).1 _ hmon ?_).2, natDegree_pow,
        show (X - 1 : K[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
      rw [X_pow_sub_one_factor p (finrank K L)]
      exact (pow_dvd_pow _ hj).trans (dvd_mul_right _ _)
    rcases le_total k (ordProj[p] (finrank K L)) with h | h
    · rw [min_eq_left h, key k h]
    · rw [min_eq_right h, ker_sub_one_pow_eq p σ hσ h, key _ le_rfl]
  · have hpow : (σ.toLinearMap - 1) ^ p ^ j = σ.toLinearMap ^ p ^ j - 1 := by
      rw [← aeval_X_sub_one_pow, sub_pow_expChar_pow, one_pow]; simp
    ext x
    rw [hpow, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, toLinearMap_pow_apply,
      sub_eq_zero, Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
      IntermediateField.mem_fixedField_iff]
    constructor
    · intro hx τ hτ
      have hst : σ ^ p ^ j ∈ MulAction.stabilizer Gal(L/K) x := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hx
      have := (Subgroup.zpowers_le.mpr hst) hτ
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    · intro h; exact h _ (Subgroup.mem_zpowers _)

/-- **Which kernels are fields.**  Let `σ` generate the group of the cyclic Galois extension `L/K`,
let `p` be the characteristic exponent of `K`, and let `ν` be the largest power of `p` dividing
`[L : K]`.  The kernel of `(σ - 1) ^ k` is an intermediate field of `L/K` if and only if `k` is a
power of `p` or `k ≥ ν`.  In other words, the dimension `min k ν` of the kernel is a power of `p`.
For `k ≥ ν` the kernel is the fixed field of `σ ^ ν`. -/
theorem ker_sub_one_pow_isField_iff (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) (k : ℕ) :
    (∃ E : IntermediateField K L,
        Subalgebra.toSubmodule E.toSubalgebra = LinearMap.ker ((σ.toLinearMap - 1) ^ k)) ↔
      (∃ j, k = p ^ j) ∨ ordProj[p] (finrank K L) ≤ k := by
  obtain ⟨hdim, hfix⟩ := ker_sub_one_pow p σ hσ
  constructor
  · rintro ⟨E, hE⟩
    refine or_iff_not_imp_right.2 fun hk => ?_
    rw [not_le] at hk
    have hEk : finrank K E = k := by
      rw [← IntermediateField.finrank_eq_finrank_subalgebra, ← Subalgebra.finrank_toSubmodule, hE,
        hdim, min_eq_left hk.le]
    have hF := hfix ((finrank K L).factorization p)
    set F := IntermediateField.fixedField
      (Subgroup.zpowers (σ ^ p ^ (finrank K L).factorization p))
    have hFk : finrank K F = ordProj[p] (finrank K L) := by
      rw [← IntermediateField.finrank_eq_finrank_subalgebra, ← Subalgebra.finrank_toSubmodule,
        ← hF, hdim, min_self]
    have hEF : E ≤ F := fun x hx => by
      have h1 : x ∈ Subalgebra.toSubmodule E.toSubalgebra := hx
      rw [hE] at h1
      have h2 := (σ.toLinearMap - 1).iterateKer.monotone hk.le h1
      change x ∈ LinearMap.ker _ at h2
      rw [hF] at h2
      exact h2
    have hdvd : k ∣ p ^ (finrank K L).factorization p := by
      rw [← hFk, ← hEk]
      exact IntermediateField.finrank_dvd_of_le_right hEF
    cases ‹ExpChar K p› with
    | zero => exact ⟨0, by simpa using hdvd⟩
    | prime hp => obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hdvd; exact ⟨j, hj⟩
  · rintro (⟨j, rfl⟩ | hk)
    · exact ⟨_, (hfix j).symm⟩
    · refine ⟨_, (hfix ((finrank K L).factorization p)).symm.trans ?_⟩
      exact Submodule.eq_of_le_of_finrank_eq ((σ.toLinearMap - 1).iterateKer.monotone hk) (by
        change finrank K (LinearMap.ker _) = finrank K (LinearMap.ker _)
        rw [hdim, hdim, min_self, min_eq_right hk])

end Galois

end D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
