/- GID: D5/S3/Quantum/Information/MultiEntropy/ReplicaProductInvariance
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent replica relabeling forces factorization of a coupling. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Quantum.Information.MultiEntropy.ReplicaProductInvariance

variable {I A B K : Type*} [Fintype I] [Field K]

private theorem prod_split_two [DecidableEq I] {i j : I} (hij : i ≠ j)
    (f : I → K) :
    ∏ k, f k = (f i * f j) * ∏ k ∈ ({i, j} : Finset I)ᶜ, f k := by
  rw [← Finset.prod_mul_prod_compl ({i, j} : Finset I) f]
  simp [hij]

/-- Invariance under a nonidentity permutation of one set of replica
coordinates characterizes the product couplings. The test uses two
different replica positions and one nonzero entry of the coupling. -/
theorem factorization_iff {M : A → B → K} (σ : Equiv.Perm I)
    (hσ : ∃ i, σ i ≠ i) {a₀ : A} {b₀ : B} (hpivot : M a₀ b₀ ≠ 0) :
    (∀ (a : I → A) (b : I → B), (∏ i, M (a i) (b i)) =
      ∏ i, M (a (σ i)) (b i)) ↔
    ∃ (L : A → K) (R : B → K), ∀ a b, M a b = L a * R b := by
  classical
  constructor
  · intro hinv
    obtain ⟨j, hj⟩ := hσ
    let i := σ j
    have hij : i ≠ j := hj
    let s : Finset I := ({i, j} : Finset I)ᶜ
    let common : K := ∏ k ∈ s, M a₀ b₀
    have hn : common ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hpivot)
    refine ⟨(fun a => M a b₀ / M a₀ b₀), (fun b => M a₀ b), ?_⟩
    intro a b
    let x : I → A := Function.update (fun _ => a₀) i a
    let y : I → B := Function.update (fun _ => b₀) i b
    have hx_i : x i = a := Function.update_self i _ _
    have hy_i : y i = b := Function.update_self i _ _
    have hx_j : x j = a₀ := Function.update_of_ne hij.symm _ _
    have hy_j : y j = b₀ := Function.update_of_ne hij.symm _ _
    have hx_σi : x (σ i) = a₀ := by
      apply Function.update_of_ne
      intro he
      exact hij (σ.injective (show σ i = σ j from he))
    have hleft : (∏ k ∈ s, M (x k) (y k)) = common := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk' : k ≠ i := by
        intro e
        subst k
        simp [s] at hk
      dsimp [x, y]
      rw [Function.update_of_ne hk', Function.update_of_ne hk']
    have hright : (∏ k ∈ s, M (x (σ k)) (y k)) = common := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk₁ : k ≠ i := by
        intro e
        subst k
        simp [s] at hk
      have hk₂ : k ≠ j := by
        intro e
        subst k
        simp [s] at hk
      have hk₃ : σ k ≠ i := fun e => hk₂ (σ.injective e)
      dsimp [x, y]
      rw [Function.update_of_ne hk₃, Function.update_of_ne hk₁]
    have h := hinv x y
    rw [prod_split_two hij, prod_split_two hij, hx_i, hy_i, hx_j, hy_j,
      hx_σi] at h
    change M a b * M a₀ b₀ * (∏ k ∈ s, M (x k) (y k)) =
      M a₀ b * M a b₀ * (∏ k ∈ s, M (x (σ k)) (y k)) at h
    rw [hleft, hright] at h
    have he := mul_right_cancel₀ hn h
    rw [div_mul_eq_mul_div, eq_div_iff hpivot]
    simpa [mul_comm] using he
  · rintro ⟨L, R, hM⟩ a b
    simp_rw [hM, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun i => L (a i))]

#print axioms factorization_iff

end D5.S3.Quantum.Information.MultiEntropy.ReplicaProductInvariance
