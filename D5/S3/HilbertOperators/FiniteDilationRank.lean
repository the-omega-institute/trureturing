/- GID: D5/S3/HilbertOperators/FiniteDilationRank
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/FiniteDilationRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite compressed power histories require one orthogonal defect range for each step. -/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix BigOperators
open scoped ComplexOrder

namespace D5.S3.HilbertOperators.FiniteDilationRank

private theorem orthogonal_rank_sum_le {m d n : ℕ}
    (W : Fin (m + 1) → Matrix (Fin n) (Fin d) ℂ)
    (hW : ∀ i j, i ≠ j → (W i)ᴴ * W j = 0) :
    (∑ i, (W i).rank) ≤ n := by
  let R := fun i => LinearMap.range (W i).mulVecLin
  let f : (∀ i, R i) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ i, (R i).subtype.comp (LinearMap.proj i)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    intro x hx
    funext i
    apply Subtype.ext
    change (x i : Fin n → ℂ) = 0
    obtain ⟨y, hy⟩ := (x i).property
    have hsum : (∑ j, (x j : Fin n → ℂ)) = 0 := by
      simpa [f, LinearMap.sum_apply] using hx
    have hzero := congrArg ((W i)ᴴ).mulVecLin hsum
    rw [map_sum, map_zero] at hzero
    have hsingle : ∀ j, j ≠ i →
        ((W i)ᴴ).mulVecLin (x j : Fin n → ℂ) = 0 := by
      intro j hji
      obtain ⟨z, hz⟩ := (x j).property
      rw [← hz]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [hW i j hji.symm, Matrix.zero_mulVec]
    rw [Finset.sum_eq_single i (fun j _ hji => hsingle j hji)
      (fun hi => (hi (Finset.mem_univ i)).elim)] at hzero
    rw [← hy] at hzero ⊢
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hzero
    exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero (W i) y).mp hzero
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_fin] at hdim

private theorem previous_orthogonal {m d n : ℕ}
    (K : Matrix (Fin d) (Fin d) ℂ)
    (V : Fin (m + 1) → Matrix (Fin n) (Fin d) ℂ)
    (h : ∀ i j, i ≤ j → (V i)ᴴ * V j = K ^ (j.val - i.val))
    (j : Fin m) (i : Fin (m + 1)) (hij : i ≤ j.castSucc) :
    (V i)ᴴ * (V j.succ - V j.castSucc * K) = 0 := by
  have hi : i ≤ j.succ := by
    change i.val ≤ j.val + 1
    change i.val ≤ j.val at hij
    omega
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, h i j.succ hi, h i j.castSucc hij]
  have hpow : j.succ.val - i.val = j.castSucc.val - i.val + 1 := by
    change j.val + 1 - i.val = j.val - i.val + 1
    change i.val ≤ j.val at hij
    omega
  rw [hpow, pow_succ, sub_self]

private theorem innovation_gram {m d n : ℕ}
    (K : Matrix (Fin d) (Fin d) ℂ)
    (V : Fin (m + 1) → Matrix (Fin n) (Fin d) ℂ)
    (h : ∀ i j, i ≤ j → (V i)ᴴ * V j = K ^ (j.val - i.val))
    (j : Fin m) :
    (V j.succ - V j.castSucc * K)ᴴ * (V j.succ - V j.castSucc * K) =
      1 - Kᴴ * K := by
  have hprev : (V j.castSucc)ᴴ * V j.castSucc = 1 := by
    simpa using h j.castSucc j.castSucc le_rfl
  have hnext : (V j.succ)ᴴ * V j.succ = 1 := by
    simpa using h j.succ j.succ le_rfl
  have hcross : (V j.castSucc)ᴴ * V j.succ = K := by
    have hj : j.castSucc ≤ j.succ := by
      change j.val ≤ j.val + 1
      omega
    have hd : j.succ.val - j.castSucc.val = 1 := by
      change j.val + 1 - j.val = 1
      omega
    simpa [hd] using h j.castSucc j.succ hj
  have hback : (V j.succ)ᴴ * V j.castSucc = Kᴴ := by
    simpa using congrArg Matrix.conjTranspose hcross
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_sub, hnext]
  rw [Matrix.mul_assoc Kᴴ (V j.castSucc)ᴴ (V j.succ), hcross,
    ← Matrix.mul_assoc (V j.succ)ᴴ (V j.castSucc) K, hback,
    Matrix.mul_assoc Kᴴ (V j.castSucc)ᴴ (V j.castSucc * K),
    ← Matrix.mul_assoc (V j.castSucc)ᴴ (V j.castSucc) K, hprev, one_mul, sub_self, sub_zero]

/-- Each time step in the compressed power history uses an orthogonal
innovation with Gram equal to the contraction defect. -/
theorem radiation_record_budget (m d n : ℕ)
    (K : Matrix (Fin d) (Fin d) ℂ)
    (V : Fin (m + 1) → Matrix (Fin n) (Fin d) ℂ)
    (h : ∀ i j, i ≤ j → (V i)ᴴ * V j = K ^ (j.val - i.val)) :
    d + m * (1 - Kᴴ * K).rank ≤ n := by
  let W : Fin (m + 1) → Matrix (Fin n) (Fin d) ℂ :=
    Fin.cases (V 0) (fun j => V j.succ - V j.castSucc * K)
  have hlt : ∀ i j, i < j → (W i)ᴴ * W j = 0 := by
    intro i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simpa [W] using previous_orthogonal K V h j 0 (Fin.zero_le _)
      | succ i =>
        have h1 : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          change i.val + 1 < j.val + 1 at hij
          omega
        have h2 : i.castSucc ≤ j.castSucc := by
          change i.val ≤ j.val
          change i.val + 1 < j.val + 1 at hij
          omega
        simp only [W, Fin.cases_succ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
          Matrix.sub_mul, Matrix.mul_assoc, previous_orthogonal K V h j i.succ h1,
          previous_orthogonal K V h j i.castSucc h2, mul_zero, sub_zero]
  have hW : ∀ i j, i ≠ j → (W i)ᴴ * W j = 0 := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hlt i j hij
    · simpa using congrArg Matrix.conjTranspose (hlt j i hji)
  have h0 : (W 0).rank = d := by
    rw [← Matrix.rank_conjTranspose_mul_self]
    simp [W, h 0 0 le_rfl]
  have hs : ∀ j : Fin m, (W j.succ).rank = (1 - Kᴴ * K).rank := by
    intro j
    rw [← Matrix.rank_conjTranspose_mul_self]
    simpa [W] using congrArg Matrix.rank (innovation_gram K V h j)
  have hb := orthogonal_rank_sum_le W hW
  rw [Fin.sum_univ_succ, h0] at hb
  have hsum : (∑ j : Fin m, (W j.succ).rank) = m * (1 - Kᴴ * K).rank := by
    simp [hs]
  rwa [hsum] at hb

end D5.S3.HilbertOperators.FiniteDilationRank
