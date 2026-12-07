/- GID: D5/S3/Factorization/Galois/FrobeniusAffineTraceDescent
   generality: G
   mirror-B: D5/B/S3/Factorization/Galois/FrobeniusAffineTraceDescent
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Trace-one affine orbit sums give companion descent in every characteristic. -/

import D5.S3.Factorization.Galois.FrobeniusCompanionDescent
import D5.S3.FiniteGroups.GroupAlgebra.SemilinearKernelNorm

/-!
Trace-one affine descent at the positive exact order of a field automorphism.
The companion and iterate APIs are supplied by FrobeniusCompanionDescent.
Dedekind independence and normalization by an invariant nonzero trace are reused
from SemilinearKernelNorm. No inverse of the matrix or of the order is required.
This is the classical trace-one mechanism applied to the inhomogeneous companion
construction, not a novelty claim for Artin independence or homogeneous descent.
-/

noncomputable section
open scoped BigOperators Matrix

namespace D5.S3.Factorization.Galois.FrobeniusAffineTraceDescent

open FrobeniusCompanionDescent

variable {K : Type*} [Field K]

/-- A trace-one weighted affine orbit sum, valid in modular characteristic. -/
def weightedOrbitAverage (τ : K ≃+* K) (M : Matrix (Fin 2) (Fin 2) K)
    (u : Fin 2 → K) (n : ℕ) (b : K) (v : Fin 2 → K) : Fin 2 → K :=
  ∑ i ∈ Finset.range n, ((τ.symm ^ i) b) • (step τ M u)^[i] v

/-- Trace-one weights preserve the affine forcing and turn periodic states into
fixed states. Neither the matrix nor the period needs to be invertible in K. -/
theorem step_weighted_orbit_average (τ : K ≃+* K)
    (M : Matrix (Fin 2) (Fin 2) K) (u v : Fin 2 → K) (n : ℕ)
    (hτ : τ ^ n = 1) (b : K)
    (hb : (∑ i ∈ Finset.range n, (τ.symm ^ i) b) = 1)
    (hv : (step τ M u)^[n] v = v) :
    step τ M u (weightedOrbitAverage τ M u n b v) =
      weightedOrbitAverage τ M u n b v := by
  have hinv : τ.symm ^ n = 1 := by
    change (τ⁻¹) ^ n = 1
    rw [inv_pow, hτ, inv_one]
  let f := fun i => ((τ.symm ^ i) b) • (step τ M u)^[i] v
  have hshift : (∑ i ∈ Finset.range n, f (i + 1)) = ∑ i ∈ Finset.range n, f i := by
    have h := Finset.sum_range_succ' f n
    rw [Finset.sum_range_succ] at h
    have hend : f n = f 0 := by
      simp only [f, hinv, hv, pow_zero, RingAut.one_apply, Function.iterate_zero_apply]
    rw [hend] at h
    exact add_right_cancel h.symm
  have hlin : M *ᵥ (∑ i ∈ Finset.range n, f i) + u =
      ∑ i ∈ Finset.range n, ((τ.symm ^ i) b) •
        (M *ᵥ (step τ M u)^[i] v + u) := by
    simp only [smul_add, Finset.sum_add_distrib, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_sum, ← Finset.sum_smul, hb, one_smul]
    rfl
  change step τ M u (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, f i
  apply Eq.trans (b := ∑ i ∈ Finset.range n, f (i + 1))
  · change (fun j => τ.symm ((M *ᵥ (∑ i ∈ Finset.range n, f i) + u) j)) = _
    rw [hlin]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      f, pow_succ', RingAut.mul_apply, Function.iterate_succ_apply', step]
  · exact hshift

/-- Dedekind independence on the faithful cyclic image supplies trace one.
The existing semilinear trace theorem normalizes a nonzero trace by its fixed value. -/
theorem exists_inverse_trace_one (τ : K ≃+* K) (n : ℕ) (hn : 0 < n)
    (hτ_exact : orderOf τ = n) :
    ∃ b : K, (∑ i ∈ Finset.range n, (τ.symm ^ i) b) = 1 := by
  classical
  have ho : orderOf τ.symm = n := (orderOf_inv τ).trans hτ_exact
  have hf : IsOfFinOrder τ.symm := orderOf_pos_iff.mp (ho.symm ▸ hn)
  let e : Fin n ≃ Subgroup.zpowers τ.symm :=
    (finCongr ho.symm).trans (finEquivZPowers hf)
  let : Fintype (Subgroup.zpowers τ.symm) := Fintype.ofEquiv (Fin n) e
  let γ := (Subgroup.zpowers τ.symm).subtype
  obtain ⟨b, hb⟩ :=
    (D5.S3.FiniteGroups.GroupAlgebra.SemilinearKernelNorm.exists_semilinearScalarTraceOne_iff
      γ).mpr (by simp [γ, Subgroup.ker_subtype])
  refine ⟨b, ?_⟩
  have he := e.sum_comp (fun g : Subgroup.zpowers τ.symm => (g : K ≃+* K) b)
  have hp (i : Fin n) : (e i : K ≃+* K) = τ.symm ^ (i : ℕ) := rfl
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [γ, hp] using he.trans hb

/-- For the actual positive automorphism order, scalar solvability is exactly
ordinary companion consistency, including when the characteristic divides n. -/
theorem scalar_solvable_iff_linear_system_of_order (τ : K ≃+* K) (W A B t : K)
    (hB : B ≠ 0) (n : ℕ) (hn : 0 < n) (hτ_exact : orderOf τ = n) :
    (∃ x : K, W * x + A * τ x + B * τ (τ x) = t) ↔
      ∃ v : Fin 2 → K,
        (1 - forwardMatrix τ (companionMatrix W A B) n) *ᵥ v =
          forwardOffset τ (companionMatrix W A B) (companionOffset B t) n := by
  have hτ : τ ^ n = 1 := hτ_exact ▸ pow_orderOf_eq_one τ
  constructor
  · rintro ⟨x, hx⟩
    let v : Fin 2 → K := ![x, τ x]
    have hf : step τ (companionMatrix W A B) (companionOffset B t) v = v :=
      (companion_fixed_iff τ W A B t hB v).mpr ⟨rfl, hx⟩
    exact ⟨v, (periodic_iff_linear_system τ _ _ v n hτ).mp
      (Function.iterate_fixed hf n)⟩
  · rintro ⟨v, hv⟩
    obtain ⟨b, hb⟩ := exists_inverse_trace_one τ n hn hτ_exact
    have hp := (periodic_iff_linear_system τ _ _ v n hτ).mpr hv
    have hf := step_weighted_orbit_average τ _ _ v n hτ b hb hp
    exact ⟨_, ((companion_fixed_iff τ W A B t hB _).mp hf).2⟩


end D5.S3.Factorization.Galois.FrobeniusAffineTraceDescent
