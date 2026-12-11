/- GID: D5/S3/Quantum/Information/GramGeometry/AnchoredSignedSpectrum
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace and squared trace determine the two signed multiplicities. -/

import D5.S3.Quantum.Information.GramGeometry.CycleGramSupport
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! Omega original. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Information.GramGeometry.AnchoredSignedSpectrum

open Matrix

/-- A Hermitian matrix satisfying the signed cubic has eigenvalues in
the three allowed classes. -/
theorem eigenvalue_eq_zero_or_signed {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : A.IsHermitian) {q : ℝ}
    (hcubic : (A * A) * A = q ^ 2 • A) (i : n) :
    h.eigenvalues i = 0 ∨ h.eigenvalues i = q ∨ h.eigenvalues i = -q := by
  let v : n → ℝ := ⇑(h.eigenvectorBasis i)
  let eigenvalue := h.eigenvalues i
  have hm : A *ᵥ v = eigenvalue • v := h.mulVec_eigenvectorBasis i
  have hv : v ≠ 0 := by
    intro hz
    apply h.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun hz j
  have hidentity := congrArg (· *ᵥ v) hcubic
  repeat rw [← Matrix.mulVec_mulVec] at hidentity
  simp only [hm, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_assoc] at hidentity
  have he : eigenvalue * (eigenvalue * eigenvalue) = q ^ 2 * eigenvalue := by
    exact (smul_left_injective ℝ hv) hidentity
  have hf : eigenvalue * ((eigenvalue - q) * (eigenvalue + q)) = 0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hf with hz | hsign
  · exact Or.inl hz
  · rcases mul_eq_zero.mp hsign with hp | hn
    · exact Or.inr (Or.inl (sub_eq_zero.mp hp))
    · exact Or.inr (Or.inr (eq_neg_iff_add_eq_zero.mpr hn))

/-- The first two moments fix the sizes of the two nonzero classes. -/
theorem multiplicities_of_signed_spectrum {n : Type*} [Fintype n]
    (vals : n → ℝ) {q : ℝ} (hq : 0 < q)
    (hvalues : ∀ i, vals i = 0 ∨ vals i = q ∨ vals i = -q)
    (htrace : ∑ i, vals i = 0)
    (hsquare : ∑ i, (vals i) ^ 2 = 6 * q ^ 2) :
    ((Finset.univ.filter (fun i => vals i = q)).card = 3) ∧
      ((Finset.univ.filter (fun i => vals i = -q)).card = 3) := by
  classical
  let positive := Finset.univ.filter (fun i => vals i = q)
  let negative := Finset.univ.filter (fun i => vals i = -q)
  have hqne : q ≠ 0 := hq.ne'
  have hsign : q ≠ -q := by linarith only [hq]
  have hformula (i : n) :
      vals i = (if vals i = q then q else 0) - (if vals i = -q then q else 0) := by
    rcases hvalues i with hz | hp | hn
    · simp [hz, hqne, Ne.symm hqne]
    · simp [hp, hsign]
    · simp [hn, Ne.symm hsign]
  have hformula2 (i : n) :
      vals i ^ 2 = (if vals i = q then q ^ 2 else 0) + (if vals i = -q then q ^ 2 else 0) := by
    rcases hvalues i with hz | hp | hn
    · simp [hz, hqne, Ne.symm hqne]
    · simp [hp, hsign]
    · simp [hn, Ne.symm hsign]
  have hsum1 : (∑ i, vals i) =
      ∑ i, ((if vals i = q then q else 0) - (if vals i = -q then q else 0)) :=
    Finset.sum_congr rfl (fun i _ => hformula i)
  have hsum2 : (∑ i, vals i ^ 2) =
      ∑ i, ((if vals i = q then q ^ 2 else 0) + (if vals i = -q then q ^ 2 else 0)) :=
    Finset.sum_congr rfl (fun i _ => hformula2 i)
  rw [hsum1] at htrace
  rw [hsum2] at hsquare
  have h_first : (positive.card : ℝ) * q - (negative.card : ℝ) * q = 0 := by
    simpa [Finset.sum_sub_distrib, Finset.sum_ite, positive, negative] using htrace
  have h_second : (positive.card : ℝ) * q^2 + (negative.card : ℝ) * q^2 = 6 * q^2 := by
    simpa [Finset.sum_add_distrib, Finset.sum_ite, positive, negative] using hsquare
  rw [← sub_mul, mul_eq_zero] at h_first
  have hpq : (positive.card : ℝ) = negative.card :=
    sub_eq_zero.mp (h_first.resolve_right hqne)
  rw [← add_mul] at h_second
  have htotal : (positive.card : ℝ) + negative.card = 6 :=
    mul_right_cancel₀ (pow_ne_zero 2 hqne) h_second
  have hp : (positive.card : ℝ) = 3 := by linarith only [hpq, htotal]
  have hn : (negative.card : ℝ) = 3 := hpq ▸ hp
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hn⟩

namespace Internal

open D5.S3.Quantum.Information.GramGeometry.CycleGramSupport (rank_fromBlocks_schur)

variable {ρ : Type*} [Fintype ρ]

private theorem trace_squared_gram {κ : Type*} [Fintype κ] (A : Matrix ρ κ ℝ) :
    ((Aᵀ * A) * (Aᵀ * A)).trace = ((A * Aᵀ) * (A * Aᵀ)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᵀ]
  simp only [Matrix.mul_assoc]

theorem rectangular_gram_blocks
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (W : Matrix ρ Unit ℝ) (B : Matrix ρ (Fin 10) ℝ)
    (hW : Wᵀ * W = 1) (hBW : Bᵀ * W = 0)
    (hCov : G * Gᵀ = (5 : ℝ) • (W * Wᵀ) + (2 : ℝ) • (B * Bᵀ)) :
    ∃ A : Matrix ρ (Unit ⊕ Fin 10) ℝ, A * Aᵀ = G * Gᵀ ∧
      Aᵀ * A = fromBlocks ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0
        ((2 : ℝ) • (Bᵀ * B)) := by
  let S := (2 : ℝ) • (Bᵀ * B)
  let W' := Real.sqrt 5 • W
  let B' := Real.sqrt 2 • B
  let A := fromCols W' B'
  have hw : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hb : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hWB : Wᵀ * B = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hBW
  have hAA : A * Aᵀ = G * Gᵀ := by
    rw [hCov]
    simp [A, W', B', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hw, hb]
  have hAtA : Aᵀ * A = fromBlocks ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0 S := by
    dsimp only [A]
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
    simp [W', B', S, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_two, hw, hb, hW, hBW, hWB]
  exact ⟨A, hAA, hAtA⟩

theorem rectangular_gram_moments
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (W : Matrix ρ Unit ℝ) (B : Matrix ρ (Fin 10) ℝ)
    (hW : Wᵀ * W = 1) (hBW : Bᵀ * W = 0)
    (hCov : G * Gᵀ = (5 : ℝ) • (W * Wᵀ) + (2 : ℝ) • (B * Bᵀ)) :
    (Gᵀ * G).rank = 1 + ((2 : ℝ) • (Bᵀ * B)).rank ∧
    ((Gᵀ * G) * (Gᵀ * G)).trace =
      25 + (((2 : ℝ) • (Bᵀ * B)) * ((2 : ℝ) • (Bᵀ * B))).trace := by
  let S := (2 : ℝ) • (Bᵀ * B)
  obtain ⟨A, hAA, hAtA⟩ := rectangular_gram_blocks G W B hW hBW hCov
  have hunit : IsUnit ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) := by
    refine ⟨⟨_, (5⁻¹ : ℝ) • (1 : Matrix Unit Unit ℝ), ?_, ?_⟩, rfl⟩ <;>
      simp [smul_smul]
  constructor
  · calc
      (Gᵀ * G).rank = G.rank := Matrix.rank_transpose_mul_self G
      _ = (G * Gᵀ).rank := (Matrix.rank_self_mul_transpose G).symm
      _ = (A * Aᵀ).rank := by rw [hAA]
      _ = A.rank := Matrix.rank_self_mul_transpose A
      _ = (Aᵀ * A).rank := (Matrix.rank_transpose_mul_self A).symm
      _ = _ := by
        rw [hAtA, rank_fromBlocks_schur _ _ _ _ hunit]
        simp
  · rw [trace_squared_gram, ← hAA, ← trace_squared_gram, hAtA,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    norm_num [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks,
      smul_smul, S, Matrix.diag_apply]

end Internal

end D5.S3.Quantum.Information.GramGeometry.AnchoredSignedSpectrum
