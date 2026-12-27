/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/PrimePowerDegree
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/PrimePowerDegree
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: In cyclic degree p^a and characteristic p the powers of sigma - 1 give the subfields, the relative traces and the trace duality. -/

/-
admission_basis: escape-witness
tower_eq_ker_and_trace: content.  escape_witness: the geometric sum of the automorphisms fixing an
  intermediate field `E` equals `(σ - 1) ^ (n - [E : K])` in characteristic `p`.  Consumer: the
  module `FrobeniusLattice` of this directory.
orthogonal_ker_sub_one_pow: content.  escape_witness: the adjoint of `σ - 1` for the trace form is
  `σ⁻¹ - 1`, which differs from `σ - 1` by an invertible factor, and `ker N ^ k` is the image of
  `N ^ (n - k)`.
-/

import D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Trace.Basic

/-!
# Cyclic extensions of degree `p ^ a` in characteristic `p`

Let `L/K` be a cyclic Galois extension of degree `n = p ^ a`, where `p` is the characteristic
exponent of `K`.  Let `σ` generate its group and put `N = σ - 1`.  The invariant subspaces are the
kernels `ker N ^ k` with `0 ≤ k ≤ n`.  Among them are the intermediate fields `E`, with
`E = ker N ^ [E : K]`, and the relative trace from `L` to `E` is `N ^ (n - [E : K])`.  The trace
form exchanges `ker N ^ k` and `ker N ^ (n - k)`.
-/

set_option autoImplicit false

open Polynomial Module

namespace D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree

open CyclicExtensions

section Sums
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma aeval_X_sub_one_pow (σ : Gal(L/K)) (k : ℕ) :
    aeval σ.toLinearMap ((X - 1 : K[X]) ^ k) = (σ.toLinearMap - 1) ^ k := by
  simp

private lemma sum_zpowers_apply (τ : Gal(L/K)) [Fintype (Subgroup.zpowers τ)]
    [Finite Gal(L/K)] (x : L) :
    ∑ g : Subgroup.zpowers τ, (g : Gal(L/K)) x = ∑ i ∈ Finset.range (orderOf τ), (τ ^ i) x := by
  classical
  rw [Finset.sum_range]
  let e : Fin (orderOf τ) → Subgroup.zpowers τ :=
    fun i => ⟨τ ^ (i : ℕ), Subgroup.npow_mem_zpowers _ _⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      have := (pow_eq_pow_iff_modEq).mp (congrArg Subtype.val hij)
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this i.2 j.2)
    · rintro ⟨g, hg⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((mem_zpowers_iff_mem_range_orderOf).mp hg)
      exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
  exact (Fintype.sum_bijective e he _ _ (fun i => rfl)).symm

/-- `Σ_{i<r} X^(q i) = (X - 1)^(n - q)` when `n = q r` and both exponents
`q` and `n` commute with subtraction. -/
private lemma geom_sum_pow_eq (K : Type*) [Field K] {q r n : ℕ} (hqr : n = q * r)
    (hq : (X - 1 : K[X]) ^ q = X ^ q - 1) (hn : (X - 1 : K[X]) ^ n = X ^ n - 1) :
    ∑ i ∈ Finset.range r, (X : K[X]) ^ (q * i) = (X - 1) ^ (n - q) := by
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [mul_zero] at hqr; subst hqr
    have := congrArg (fun f : K[X] => f.eval 0) hn
    simp at this
  have hle : q ≤ n := by rw [hqr]; exact Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hr0)
  have hne : ((X - 1 : K[X]) ^ q) ≠ 0 := pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : K))
  apply mul_left_cancel₀ hne
  rw [← pow_add, Nat.add_sub_cancel' hle, hn, hq]
  simp_rw [pow_mul]
  rw [mul_comm, geom_sum_mul, ← pow_mul, ← hqr]

end Sums

section Arithmetic
variable (K : Type*) [Field K] (p : ℕ) [ExpChar K p]

include K in
private lemma ordProj_pow_self (a : ℕ) : ordProj[p] (p ^ a) = p ^ a := by
  cases ‹ExpChar K p› with
  | zero => simp
  | prime hp => simp [hp.factorization_self]

include K in
private lemma exists_eq_pow_of_dvd {a q : ℕ} (h : q ∣ p ^ a) : ∃ j, q = p ^ j := by
  cases ‹ExpChar K p› with
  | zero => exact ⟨0, by simpa using h⟩
  | prime hp => obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h; exact ⟨j, hj⟩

private lemma X_sub_one_pow_eq (j : ℕ) : (X - 1 : K[X]) ^ p ^ j = X ^ p ^ j - 1 := by
  rw [sub_pow_expChar_pow, one_pow]

end Arithmetic

section PPow
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma finrank_ker (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {a : ℕ} (ha : finrank K L = p ^ a) {k : ℕ}
    (hk : k ≤ finrank K L) : finrank K (LinearMap.ker ((σ.toLinearMap - 1) ^ k)) = k := by
  have h : ordProj[p] (finrank K L) = finrank K L := by rw [ha, ordProj_pow_self K p a]
  rw [(ker_sub_one_pow p σ hσ).1 k, h, min_eq_left hk]

/-- The automorphisms fixing a field `E` between `K` and `L` are the powers of `σ ^ [E : K]`. -/
private lemma range_restrictScalars (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (E : Type*) [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] :
    (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range =
      Subgroup.zpowers (σ ^ finrank K E) := by
  have : FiniteDimensional K E := FiniteDimensional.left K E L
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have hmul : finrank K E * finrank E L = finrank K L := Module.finrank_mul_finrank K E L
  have hq : finrank K E ≠ 0 := finrank_pos.ne'
  have hr : 0 < finrank E L := finrank_pos
  have hord : orderOf σ = finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers hσ).trans (IsGalois.card_aut_eq_finrank K L)
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨τ, rfl⟩
    obtain ⟨i, hi⟩ := (Subgroup.mem_zpowers_iff).1 (hσ (AlgEquiv.restrictScalarsHom K τ))
    have h1 : σ ^ (i * finrank E L) = 1 := by
      rw [zpow_mul, hi, zpow_natCast, ← map_pow, ← IsGalois.card_aut_eq_finrank E L,
        pow_card_eq_one', map_one]
    rw [← orderOf_dvd_iff_zpow_eq_one, hord, ← hmul, Nat.cast_mul] at h1
    obtain ⟨c, rfl⟩ := (Int.mul_dvd_mul_iff_right (by exact_mod_cast hr.ne')).1 h1
    rw [← hi]
    exact Subgroup.mem_zpowers_iff.2 ⟨c, by rw [← zpow_natCast, ← zpow_mul]⟩
  · rw [Nat.card_zpowers, orderOf_pow_of_dvd hq (hord ▸ Dvd.intro _ hmul), hord, ← hmul,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq), ← IsGalois.card_aut_eq_finrank E L]
    exact (Nat.card_congr (MonoidHom.ofInjective
      (AlgEquiv.restrictScalars_injective K)).toEquiv).le

/-- **Intermediate fields and relative traces.**  Let `p` be the characteristic exponent of `K`, let
`L/K` be a cyclic Galois extension of degree `n = p ^ a` with generator `σ`, and put `N = σ - 1`.
Let `E` be a field between `K` and `L`.  Then the image of `E` in `L` is the kernel of
`N ^ [E : K]`, and the trace from `L` to `E` is `N ^ (n - [E : K])`.  For `E = K` this says that the
trace of `L/K` is `N ^ (n - 1)`.  This case forces the hypothesis on the degree.  It gives
`N ^ n = 0`, and by `ker_sub_one_pow` the kernel of `N ^ n` is all of `L` only if `n` is a power of
`p`. -/
theorem tower_eq_ker_and_trace (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {a : ℕ} (ha : finrank K L = p ^ a)
    (E : Type*) [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] :
    LinearMap.range (IsScalarTower.toAlgHom K E L).toLinearMap =
        LinearMap.ker ((σ.toLinearMap - 1) ^ finrank K E) ∧
      ∀ x : L, algebraMap E L (Algebra.trace E L x) =
        ((σ.toLinearMap - 1) ^ (finrank K L - finrank K E)) x := by
  classical
  have : FiniteDimensional K E := FiniteDimensional.left K E L
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have hmul : finrank K E * finrank E L = finrank K L := Module.finrank_mul_finrank K E L
  have hq : finrank K E ≠ 0 := finrank_pos.ne'
  have hle : finrank K E ≤ finrank K L := Nat.le_of_dvd finrank_pos (Dvd.intro _ hmul)
  have hord : orderOf σ = finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers hσ).trans (IsGalois.card_aut_eq_finrank K L)
  have hrange := range_restrictScalars σ hσ E
  obtain ⟨j, hj⟩ := exists_eq_pow_of_dvd K p (q := finrank K E)
    (by rw [← ha]; exact Dvd.intro _ hmul)
  have hpq : (X - 1 : K[X]) ^ finrank K E = X ^ finrank K E - 1 := by
    rw [hj]; exact X_sub_one_pow_eq K p j
  have hpn : (X - 1 : K[X]) ^ finrank K L = X ^ finrank K L - 1 := by
    rw [ha]; exact X_sub_one_pow_eq K p a
  constructor
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨e, rfl⟩
      obtain ⟨τ, hτ⟩ : σ ^ finrank K E ∈
          (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range :=
        hrange ▸ Subgroup.mem_zpowers _
      rw [LinearMap.mem_ker, ← aeval_X_sub_one_pow, hpq, map_sub, map_pow, aeval_X, map_one,
        LinearMap.sub_apply, ← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply, ← hτ,
        Module.End.one_apply, sub_eq_zero]
      exact τ.commutes e
    · rw [LinearMap.finrank_range_of_inj (algebraMap E L).injective, finrank_ker p σ hσ ha hle]
  · intro x
    have hdvd : finrank K E ∣ finrank K L := Dvd.intro _ hmul
    have hsum : ∑ τ : Gal(L/E), τ x =
        ∑ g : Subgroup.zpowers (σ ^ finrank K E), (g : Gal(L/K)) x := by
      refine Fintype.sum_bijective (fun τ => ⟨AlgEquiv.restrictScalarsHom K τ,
        by rw [← hrange]; exact ⟨τ, rfl⟩⟩) ⟨fun τ τ' h => ?_, fun g => ?_⟩ _ _ fun τ => rfl
      · exact AlgEquiv.restrictScalars_injective K (congrArg Subtype.val h)
      · obtain ⟨τ, hτ⟩ : (g : Gal(L/K)) ∈
            (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range := by
          rw [hrange]; exact g.2
        exact ⟨τ, Subtype.ext hτ⟩
    rw [trace_eq_sum_automorphisms, hsum, sum_zpowers_apply,
      orderOf_pow_of_dvd hq (hord ▸ hdvd), hord, ← aeval_X_sub_one_pow,
      ← geom_sum_pow_eq K (Nat.mul_div_cancel' hdvd).symm hpq hpn, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, aeval_X, ← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply, pow_mul]

/-! ### The trace form -/

private lemma trace_algEquiv_apply (σ : Gal(L/K)) (x : L) :
    Algebra.trace K L (σ x) = Algebra.trace K L x := by
  apply (algebraMap K L).injective
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => rfl)

private lemma trace_mul_sub_one (σ : Gal(L/K)) (w v : L) :
    Algebra.trace K L (w * (σ v - v)) = Algebra.trace K L (((σ⁻¹ : Gal(L/K)) w - w) * v) := by
  have h : w * σ v = σ ((σ⁻¹ : Gal(L/K)) w * v) := by
    rw [map_mul, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [mul_sub, sub_mul, map_sub, map_sub, h, trace_algEquiv_apply]

private lemma trace_mul_sub_one_pow (σ : Gal(L/K)) (k : ℕ) (u v : L) :
    Algebra.trace K L (u * ((σ.toLinearMap - 1) ^ k) v) =
      Algebra.trace K L ((((σ⁻¹ : Gal(L/K)).toLinearMap - 1) ^ k) u * v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgEquiv.toLinearMap_apply]
    exact trace_mul_sub_one σ _ v

private lemma sub_one_pow_finrank (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {a : ℕ} (ha : finrank K L = p ^ a) :
    (σ.toLinearMap - 1) ^ finrank K L = 0 := by
  rw [← aeval_X_sub_one_pow, ha, X_sub_one_pow_eq K p a, ← ha]
  ext x
  have hord : orderOf σ = finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers hσ).trans (IsGalois.card_aut_eq_finrank K L)
  simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
    ← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply, LinearMap.zero_apply, sub_eq_zero]
  rw [← hord, pow_orderOf_eq_one, AlgEquiv.one_apply]

/-- **Duality for the trace form.**  Let `p` be the characteristic exponent of `K`, let `L/K` be a
cyclic Galois extension of degree `n = p ^ a` with generator `σ`, and put `N = σ - 1`.  The
orthogonal complement of `ker N ^ k` for the form `(x, y) ↦ Tr (x * y)` is `ker N ^ (n - k)`.  For
`k ≥ n` both sides are zero.  That the complement is the image of `N ^ k` holds for every element
`σ` of the group of a finite Galois extension.  The hypothesis on the degree is needed to identify
this image with a kernel: for `k = n` the complement is zero only if `n` is a power of `p`. -/
theorem orthogonal_ker_sub_one_pow (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {a : ℕ} (ha : finrank K L = p ^ a) (k : ℕ) :
    (Algebra.traceForm K L).orthogonal (LinearMap.ker ((σ.toLinearMap - 1) ^ k)) =
      LinearMap.ker ((σ.toLinearMap - 1) ^ (finrank K L - k)) := by
  have hNn := sub_one_pow_finrank p σ hσ ha
  wlog hk : k ≤ finrank K L generalizing k
  · have hz : (σ.toLinearMap - 1) ^ k = (σ.toLinearMap - 1) ^ finrank K L := by
      rw [← Nat.sub_add_cancel (le_of_not_ge hk), pow_add, hNn, mul_zero]
    rw [hz, this _ le_rfl, Nat.sub_self, Nat.sub_eq_zero_of_le (le_of_not_ge hk)]
  have hdim : ∀ i ≤ finrank K L, finrank K (LinearMap.ker ((σ.toLinearMap - 1) ^ i)) = i :=
    fun i hi => finrank_ker p σ hσ ha hi
  have hrange : LinearMap.range ((σ.toLinearMap - 1) ^ k) =
      LinearMap.ker ((σ.toLinearMap - 1) ^ (finrank K L - k)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hk, hNn,
        LinearMap.zero_apply]
    · have := LinearMap.finrank_range_add_finrank_ker ((σ.toLinearMap - 1) ^ k)
      rw [hdim k hk] at this
      rw [hdim _ (Nat.sub_le _ _)]
      omega
  have hcomm : Commute (-(σ⁻¹ : Gal(L/K)).toLinearMap) (σ.toLinearMap - 1) := by
    refine Commute.neg_left (Commute.sub_right ?_ (Commute.one_right _))
    ext x; simp
  have hM : ((σ⁻¹ : Gal(L/K)).toLinearMap - 1) ^ k =
      (-(σ⁻¹ : Gal(L/K)).toLinearMap) ^ k * (σ.toLinearMap - 1) ^ k := by
    rw [← hcomm.mul_pow]; congr 1; ext x; simp
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    rw [← hrange] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    rw [Algebra.traceForm_apply, trace_mul_sub_one_pow, hM, Module.End.mul_apply,
      LinearMap.mem_ker.mp hx, map_zero, zero_mul, map_zero]
  · rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate K L), hdim k hk,
      hdim _ (Nat.sub_le _ _)]

end PPow

end D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree
