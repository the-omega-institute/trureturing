/- GID: D5/S3/Factorization/Galois/FrobeniusCompanionDescent
   generality: G
   mirror-B: D5/B/S3/Factorization/Galois/FrobeniusCompanionDescent
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Forward twisted companion products and affine cyclic averaging recover scalar roots. -/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
Omega original.

McGuire and Sheekey (arXiv:1806.05853, sections 2.3 and 3.3) give the
homogeneous companion product and root counts. This proof uses the column
companion convention and includes the explicit inhomogeneous affine lift.

The live companion recurrence for a cyclic field automorphism. The affine lift
uses division by the period, so the period must be nonzero in the field. This
includes period 17 in characteristic two, hence the GF(4^17)/GF(4) application.
Signs in the companion matrix disappear in characteristic two. No inverse of
the companion matrix is used. Homogeneous invariant-basis descent is already
provided by `GaloisVectorDescent`; it is not reproved here.

All declarations concern symbolic identities and existence over arbitrary
fields, not certified instances, enumeration, checkers or numerical bounds.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace D5.S3.Factorization.Galois.FrobeniusCompanionDescent

variable {K : Type*} [Field K]

/-- One inverse-semilinear affine step on two coordinates. -/
def step (τ : K ≃+* K) (M : Matrix (Fin 2) (Fin 2) K) (u v : Fin 2 → K) :
    Fin 2 → K := fun j => τ.symm ((M *ᵥ v + u) j)

/-- Forward product: the new twisted matrix multiplies on the left. -/
def forwardMatrix (τ : K ≃+* K) (M : Matrix (Fin 2) (Fin 2) K) :
    ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | i + 1 => M.map (τ ^ i) * forwardMatrix τ M i

/-- Forward inhomogeneous recurrence with the same twist and multiplication order. -/
def forwardOffset (τ : K ≃+* K) (M : Matrix (Fin 2) (Fin 2) K)
    (u : Fin 2 → K) : ℕ → (Fin 2 → K)
  | 0 => 0
  | i + 1 => M.map (τ ^ i) *ᵥ forwardOffset τ M u i + fun j => (τ ^ i) (u j)

private theorem forward_iterate (τ : K ≃+* K) (M : Matrix (Fin 2) (Fin 2) K)
    (u v : Fin 2 → K) (i : ℕ) :
    (fun j => (τ ^ i) ((step τ M u)^[i] v j)) =
      forwardMatrix τ M i *ᵥ v + forwardOffset τ M u i := by
  induction i with
  | zero => simp [forwardMatrix, forwardOffset]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have he : (fun j => (τ ^ (i + 1)) (step τ M u ((step τ M u)^[i] v) j)) =
        M.map (τ ^ i) *ᵥ (fun j => (τ ^ i) ((step τ M u)^[i] v j)) +
          fun j => (τ ^ i) (u j) := by
      funext j
      simp only [step, pow_succ, RingAut.mul_apply, RingEquiv.apply_symm_apply,
        Pi.add_apply, map_add]
      exact congrArg (fun a => a + (τ ^ i) (u j))
        (RingHom.map_mulVec (τ ^ i).toRingHom M _ j)
    rw [he, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    simp only [forwardMatrix, forwardOffset, add_assoc]

/-- Exact cyclic companion induction: S^i(v) = τ^(-i)(P_i v + q_i). -/
theorem iterate_eq_inverse_twist (τ : K ≃+* K)
    (M : Matrix (Fin 2) (Fin 2) K) (u v : Fin 2 → K) (i : ℕ) :
    (step τ M u)^[i] v =
      fun j => (τ ^ i).symm ((forwardMatrix τ M i *ᵥ v + forwardOffset τ M u i) j) := by
  have h := forward_iterate τ M u v i
  funext j
  exact (τ ^ i).injective (by
    simpa only [RingEquiv.apply_symm_apply] using congrFun h j)

/-- After a full field period the periodic locus is an ordinary two-coordinate
linear system, with coefficient matrix I - P_n and right side q_n. -/
theorem periodic_iff_linear_system (τ : K ≃+* K)
    (M : Matrix (Fin 2) (Fin 2) K) (u v : Fin 2 → K) (n : ℕ)
    (hτ : τ ^ n = 1) :
    (step τ M u)^[n] v = v ↔
      (1 - forwardMatrix τ M n) *ᵥ v = forwardOffset τ M u n := by
  rw [iterate_eq_inverse_twist, hτ]
  change (forwardMatrix τ M n *ᵥ v + forwardOffset τ M u n = v) ↔ _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact ⟨fun h => sub_eq_iff_eq_add.mpr (by simpa [add_comm] using h.symm),
    fun h => by simpa [add_comm] using (sub_eq_iff_eq_add.mp h).symm⟩

/-- The affine orbit average; defined only as a formula, with nonzero period
required by the fixed-point theorem below. -/
def orbitAverage (τ : K ≃+* K) (M : Matrix (Fin 2) (Fin 2) K)
    (u : Fin 2 → K) (n : ℕ) (v : Fin 2 → K) : Fin 2 → K :=
  (n : K)⁻¹ • ∑ i ∈ Finset.range n, (step τ M u)^[i] v

/-- Every periodic point has an explicit one-step fixed affine average, even
when the companion matrix is singular. The field period is not needed here. -/
theorem step_orbit_average (τ : K ≃+* K) (M : Matrix (Fin 2) (Fin 2) K)
    (u v : Fin 2 → K) (n : ℕ) (hn : (n : K) ≠ 0)
    (hv : (step τ M u)^[n] v = v) :
    step τ M u (orbitAverage τ M u n v) = orbitAverage τ M u n v := by
  have hshift : (∑ i ∈ Finset.range n, (step τ M u)^[i + 1] v) =
      ∑ i ∈ Finset.range n, (step τ M u)^[i] v := by
    have h := Finset.sum_range_succ' (fun i => (step τ M u)^[i] v) n
    rw [Finset.sum_range_succ, hv, Function.iterate_zero_apply] at h
    exact add_right_cancel h.symm
  have hsum : M *ᵥ (∑ i ∈ Finset.range n, (step τ M u)^[i] v) +
      (n : K) • u =
      fun j => τ ((∑ i ∈ Finset.range n, (step τ M u)^[i + 1] v) j) := by
    rw [Matrix.mulVec_sum]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sum]
    simp only [Function.iterate_succ_apply', step, RingEquiv.apply_symm_apply,
      Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hshift] at hsum
  funext j
  apply τ.injective
  simp only [step, RingEquiv.apply_symm_apply, orbitAverage, Pi.smul_apply,
    smul_eq_mul, map_mul, map_inv₀, map_natCast]
  have hj := congrFun hsum j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  rw [Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [← hj]
  field_simp

/-- The companion matrix for W x + A τ(x) + B τ²(x) = t. -/
def companionMatrix (W A B : K) : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; -(W / B), -(A / B)]

/-- The affine companion forcing. -/
def companionOffset (B t : K) : Fin 2 → K := ![0, t / B]

/-- One-step companion fixed states are exactly consecutive conjugates of
scalar roots. B is nonzero; W and A may vanish. -/
theorem companion_fixed_iff (τ : K ≃+* K) (W A B t : K) (hB : B ≠ 0)
    (v : Fin 2 → K) :
    step τ (companionMatrix W A B) (companionOffset B t) v = v ↔
      v 1 = τ (v 0) ∧ W * v 0 + A * τ (v 0) + B * τ (τ (v 0)) = t := by
  have hcoord : step τ (companionMatrix W A B) (companionOffset B t) v = v ↔
      v 1 = τ (v 0) ∧ -(W / B) * v 0 - (A / B) * v 1 + t / B = τ (v 1) := by
    simp only [funext_iff, Fin.forall_fin_two, step, companionMatrix, companionOffset,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply,
      Pi.add_apply, zero_mul, one_mul, zero_add, add_zero,
      RingEquiv.symm_apply_eq, ← sub_eq_add_neg, neg_mul]
  rw [hcoord]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [h0] at h1
    field_simp [hB] at h1
    linear_combination -h1
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [h0]
    field_simp [hB]
    linear_combination -h1

/-- Explicit lift of every solution of the ordinary companion system. Its
averaged first coordinate solves the original scalar equation. -/
theorem companion_average_solves (τ : K ≃+* K) (W A B t : K)
    (hB : B ≠ 0) (n : ℕ) (hτ : τ ^ n = 1) (hn : (n : K) ≠ 0)
    (v : Fin 2 → K)
    (hv : (1 - forwardMatrix τ (companionMatrix W A B) n) *ᵥ v =
      forwardOffset τ (companionMatrix W A B) (companionOffset B t) n) :
    let a := orbitAverage τ (companionMatrix W A B) (companionOffset B t) n v
    a 1 = τ (a 0) ∧ W * a 0 + A * τ (a 0) + B * τ (τ (a 0)) = t := by
  have hp := (periodic_iff_linear_system τ _ _ v n hτ).mpr hv
  exact (companion_fixed_iff τ W A B t hB _).mp
    (step_orbit_average τ _ _ v n hn hp)

/-- A scalar root exists iff the ordinary two-coordinate full-period system
is consistent. Any solution of that system yields a root by orbit averaging. -/
theorem scalar_solvable_iff_linear_system (τ : K ≃+* K) (W A B t : K)
    (hB : B ≠ 0) (n : ℕ) (hτ : τ ^ n = 1) (hn : (n : K) ≠ 0) :
    (∃ x : K, W * x + A * τ x + B * τ (τ x) = t) ↔
      ∃ v : Fin 2 → K,
        (1 - forwardMatrix τ (companionMatrix W A B) n) *ᵥ v =
          forwardOffset τ (companionMatrix W A B) (companionOffset B t) n := by
  constructor
  · rintro ⟨x, hx⟩
    let v : Fin 2 → K := ![x, τ x]
    have hf : step τ (companionMatrix W A B) (companionOffset B t) v = v :=
      (companion_fixed_iff τ W A B t hB v).mpr ⟨rfl, hx⟩
    refine ⟨v, (periodic_iff_linear_system τ _ _ v n hτ).mp ?_⟩
    exact Function.iterate_fixed hf n
  · rintro ⟨v, hv⟩
    exact ⟨_, (companion_average_solves τ W A B t hB n hτ hn v hv).2⟩

end D5.S3.Factorization.Galois.FrobeniusCompanionDescent
