/- GID: D5/S3/Quantum/PureState/TrineHeraldedCloning
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/TrineHeraldedCloning
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp uniform trine cloning Gram thresholds and attaining flags. -/

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.TrineHeraldedCloning

open Matrix
open scoped ComplexOrder InnerProductSpace TensorProduct

noncomputable section

/-- The outer product of a column with its adjoint. -/
def outerGram (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := vecMulVec v (star v)

/-- The failure Gram after subtracting the successful contribution from the input Gram. -/
def gramResidual (A B C : Matrix (Fin 3) (Fin 3) ℂ) (p : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  A - (p : ℂ) • B.hadamard C

private theorem outerGram_psd (v : Fin 3 → ℂ) : (outerGram v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

private theorem outerGram_mul (v : Fin 3 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    outerGram v * outerGram v = outerGram v := by
  simp [outerGram, vecMulVec_mul_vecMulVec, hv]

private theorem projection_trace_nonneg {P M : Matrix (Fin 3) (Fin 3) ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (hM : M.PosSemidef) :
    0 ≤ (P * M).trace.re := by
  have h := (hM.mul_mul_conjTranspose_same P).trace_nonneg
  rw [hP.eq, trace_mul_cycle, hPP] at h
  exact (Complex.nonneg_iff.mp h).1

private theorem flat_unit (v : Fin 3 → ℂ) (hv : ∀ i, v i * star (v i) = 1 / 3) :
    star v ⬝ᵥ v = 1 := by
  unfold dotProduct
  simp_rw [Pi.star_apply, mul_comm (star (_ : ℂ)), hv]
  norm_num [Fin.sum_univ_succ]

private def inputMatrix (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 / 4 : ℂ) • (1 + outerGram v)

private def outputMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  (9 / 8 : ℂ) • 1 - (1 / 8 : ℂ) • outerGram (fun _ => 1)

private theorem residual_formula (v : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ)
    (hC : ∀ i, C i i = 1) (p : ℝ) :
    gramResidual (inputMatrix v) outputMatrix C p =
      (3 / 4 - (p : ℂ) * (9 / 8)) • 1 +
        (3 / 4 : ℂ) • outerGram v + ((p : ℂ) / 8) • C := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [gramResidual, inputMatrix, outputMatrix, outerGram, vecMulVec_apply, hC]
    ring
  · simp [gramResidual, inputMatrix, outputMatrix, outerGram, vecMulVec_apply, Matrix.one_apply_ne hij]
    ring

private theorem unrestricted_bound (v : Fin 3 → ℂ)
    (hv : ∀ i, v i * star (v i) = 1 / 3)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (hC : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (p : ℝ) (hp : 0 ≤ p) (hR : (gramResidual (inputMatrix v) outputMatrix C p).PosSemidef) :
    p ≤ 4 / 5 := by
  let P := outerGram v
  let Q : Matrix (Fin 3) (Fin 3) ℂ := 1 - P
  have hP := outerGram_psd v
  have hPP : P * P = P := outerGram_mul v (flat_unit v hv)
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hPP]
  have hQQ : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPP]
  have hQ : Q.IsHermitian := isHermitian_one.sub hP.isHermitian
  have htrP : P.trace = 1 := by
    change (vecMulVec v (star v)).trace = 1
    rw [trace_vecMulVec, dotProduct_comm, flat_unit v hv]
  have htrQ : Q.trace = 2 := by norm_num [Q, trace_sub, trace_one, htrP]
  have htrC : C.trace = 3 := by simp [trace, diag, hd]
  have hPC := projection_trace_nonneg hP.isHermitian hPP hC
  have hQC : (Q * C).trace.re ≤ 3 := by
    simp [Q, sub_mul, trace_sub, htrC] at *
    linarith
  have hh := projection_trace_nonneg hQ hQQ hR
  rw [residual_formula v C hd, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    mul_one, hQP, smul_zero, add_zero, trace_add, trace_smul, trace_smul, htrQ] at hh
  norm_num [smul_eq_mul, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] at hh
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hQC)]

private theorem unrestricted_witness (v : Fin 3 → ℂ)
    (hv : ∀ i, v i * star (v i) = 1 / 3) :
    let C := (3 / 2 : ℂ) • (1 - outerGram v)
    C.PosSemidef ∧ (∀ i, C i i = 1) ∧
      gramResidual (inputMatrix v) outputMatrix C (4 / 5) = (3 / 5 : ℂ) • outerGram v := by
  let P := outerGram v
  let Q : Matrix (Fin 3) (Fin 3) ℂ := 1 - P
  have hPP : P * P = P := outerGram_mul v (flat_unit v hv)
  have hQ : Q.IsHermitian := isHermitian_one.sub (outerGram_psd v).isHermitian
  have hQQ : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPP]
  have hQpos : Q.PosSemidef := by
    simpa only [hQ.eq, hQQ] using posSemidef_conjTranspose_mul_self Q
  have hd : ∀ i, ((3 / 2 : ℂ) • Q) i i = 1 := by
    intro i
    simp only [Q, P, outerGram, Matrix.smul_apply, Matrix.sub_apply, one_apply_eq, vecMulVec_apply,
      Pi.star_apply, hv, smul_eq_mul]
    norm_num
  refine ⟨hQpos.smul (by norm_num [Complex.nonneg_iff]), hd, ?_⟩
  rw [residual_formula v _ hd]
  change _ • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (3 / 4 : ℂ) • P +
    _ • ((3 / 2 : ℂ) • (1 - P)) = _
  push_cast
  module

private theorem common_orthogonal (v z : Fin 3 → ℂ) :
    ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ star v ⬝ᵥ x = 0 ∧ star z ⬝ᵥ x = 0 := by
  let A : Matrix (Fin 2) (Fin 3) ℂ := of ![star v, star z]
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp hk
  have he : A *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  exact ⟨x, hn, congrFun he 0, congrFun he 1⟩

private theorem phase_bound (v z : Fin 3 → ℂ)
    (hz : ∀ i, z i * star (z i) = 1) (p : ℝ)
    (hR : (gramResidual (inputMatrix v) outputMatrix (outerGram z) p).PosSemidef) :
    p ≤ 2 / 3 := by
  have hd : ∀ i, outerGram z i i = 1 := hz
  obtain ⟨x, hx, hvx, hzx⟩ := common_orthogonal v z
  have h := hR.dotProduct_mulVec_nonneg x
  rw [residual_formula v _ hd] at h
  simp only [add_mulVec, smul_mulVec, one_mulVec, outerGram, vecMulVec_mulVec,
    hvx, hzx, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, dotProduct_smul,
    smul_eq_mul] at h
  have hxpos : 0 < star x ⬝ᵥ x := by
    simpa using (PosDef.one : (1 : Matrix (Fin 3) (Fin 3) ℂ).PosDef).dotProduct_mulVec_pos hx
  obtain ⟨hxr, hxi⟩ := Complex.lt_def.mp hxpos
  have hre := (Complex.nonneg_iff.mp h).1
  rw [Complex.mul_re, ← hxi, Complex.zero_im, mul_zero, sub_zero] at hre
  have ha := nonneg_of_mul_nonneg_left hre (show 0 < (star x ⬝ᵥ x).re from hxr)
  norm_num [Complex.mul_re, div_eq_mul_inv] at ha
  linarith

private theorem phase_witness (v z : Fin 3 → ℂ)
    (hz : ∀ i, z i * star (z i) = 1) :
    gramResidual (inputMatrix v) outputMatrix (outerGram z) (2 / 3) =
      (3 / 4 : ℂ) • outerGram v + (1 / 12 : ℂ) • outerGram z := by
  rw [residual_formula v _ hz]
  push_cast
  module

private theorem smaller_probability (A B C : Matrix (Fin 3) (Fin 3) ℂ) (p q : ℝ)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) (hA : A.PosSemidef)
    (hR : (gramResidual A B C q).PosSemidef) :
    (gramResidual A B C p).PosSemidef := by
  have hfrac : p / q ≤ 1 := (div_le_one hq).mpr hpq
  have he : gramResidual A B C p =
      ((1 - p / q : ℝ) : ℂ) • A + ((p / q : ℝ) : ℂ) • gramResidual A B C q := by
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    unfold gramResidual
    push_cast
    have hs : (↑p / ↑q : ℂ) * ↑q = ↑p := div_mul_cancel₀ _ hq'
    rw [smul_sub, smul_smul, hs, sub_smul]
    rw [one_smul]
    abel
  rw [he]
  exact (hA.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hfrac))).add
    (hR.smul (Complex.zero_le_real.mpr (div_nonneg hp hq.le)))

/-- The normalized qubit with components 1 and ωʲ before normalization. -/
def trineKet (ω : ℂ) (j : Fin 3) : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 ![1, ω ^ j.val]

/-- The normalized conjugate Fourier mode of the trine labels. -/
def trineMode (ω : ℂ) (j : Fin 3) : ℂ :=
  ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * star (ω ^ j.val)

/-- The Gram matrix of the two-copy trine kets. -/
def twoCopyGram (ω : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.gram ℂ fun j => trineKet ω j ⊗ₜ[ℂ] trineKet ω j

/-- The Gram matrix of the three-copy trine kets. -/
def threeCopyGram (ω : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.gram ℂ fun j => (trineKet ω j ⊗ₜ[ℂ] trineKet ω j) ⊗ₜ[ℂ] trineKet ω j

private theorem scale_sq (n : ℝ) (hn : 0 ≤ n) :
    (((Real.sqrt n : ℝ) : ℂ)⁻¹) ^ 2 = (n : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hn]

private theorem phase_unit (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3) :
    ω ^ j.val * star (ω ^ j.val) = 1 := by
  change ω ^ j.val * (starRingEnd ℂ) (ω ^ j.val) = 1
  rw [Complex.mul_conj', norm_pow, hw.norm'_eq_one (by decide)]
  simp

private theorem mode_entry (ω : ℂ) (i j : Fin 3) :
    outerGram (trineMode ω) i j = (star (ω ^ i.val) * ω ^ j.val) / 3 := by
  simp only [outerGram, vecMulVec_apply, Pi.star_apply, trineMode, star_mul',
    star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have hs := scale_sq 3 (by norm_num)
  norm_num only [Complex.ofReal_ofNat] at hs
  calc
    _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 *
        ((starRingEnd ℂ) (ω ^ i.val) * ω ^ j.val) := by ring
    _ = _ := by rw [hs]; ring

private theorem mode_flat (ω : ℂ) (hw : IsPrimitiveRoot ω 3) :
    ∀ j, trineMode ω j * star (trineMode ω j) = 1 / 3 := by
  intro j
  change outerGram (trineMode ω) j j = _
  rw [mode_entry, mul_comm, phase_unit ω hw j]

private theorem trine_inner (ω : ℂ) (i j : Fin 3) :
    ⟪trineKet ω i, trineKet ω j⟫_ℂ = (1 + star (ω ^ i.val) * ω ^ j.val) / 2 := by
  simp only [trineKet, inner_smul_left, inner_smul_right, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    map_one, one_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hs := scale_sq 2 (by norm_num)
  norm_num only [Complex.ofReal_ofNat] at hs
  calc
    _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 *
        (1 + (starRingEnd ℂ) (ω ^ i.val) * ω ^ j.val) := by ring
    _ = _ := by rw [hs]; ring

private theorem trine_offdiag (ω : ℂ) (hw : IsPrimitiveRoot ω 3) {i j : Fin 3}
    (hij : i ≠ j) :
    let t := star (ω ^ i.val) * ω ^ j.val
    (1 + t) ^ 2 = t ∧ (1 + t) ^ 3 = -1 := by
  let t := star (ω ^ i.val) * ω ^ j.val
  have ht : t ^ 3 = 1 := by
    change ((starRingEnd ℂ) (ω ^ i.val) * ω ^ j.val) ^ 3 = 1
    rw [mul_pow, ← map_pow, pow_right_comm ω i.val, pow_right_comm ω j.val, hw.pow_eq_one]
    simp
  have ht1 : t ≠ 1 := by
    intro h
    apply hij
    apply Fin.ext
    apply hw.pow_inj i.isLt j.isLt
    calc
      ω ^ i.val = ω ^ i.val * t := by rw [h, mul_one]
      _ = (ω ^ i.val * star (ω ^ i.val)) * ω ^ j.val := by rw [mul_assoc]
      _ = ω ^ j.val := by rw [phase_unit ω hw i, one_mul]
  have hfactor : (t - 1) * (t ^ 2 + t + 1) = 0 := by
    calc
      _ = t ^ 3 - 1 := by ring
      _ = 0 := by rw [ht, sub_self]
  have hquad := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr ht1)
  have hsq : (1 + t) ^ 2 = t := by linear_combination hquad
  refine ⟨hsq, ?_⟩
  rw [pow_succ, hsq]
  linear_combination hquad

/-- Exact Gram matrices of the two-copy and three-copy trine families. -/
theorem trine_copy_grams (ω : ℂ) (hw : IsPrimitiveRoot ω 3) :
    twoCopyGram ω = (3 / 4 : ℂ) • (1 + outerGram (trineMode ω)) ∧
    threeCopyGram ω = (9 / 8 : ℂ) • 1 - (1 / 8 : ℂ) • outerGram (fun _ => 1) := by
  constructor
  · ext i j
    simp only [twoCopyGram, Matrix.gram_apply, TensorProduct.inner_tmul, trine_inner,
      Matrix.smul_apply, Matrix.add_apply, mode_entry, smul_eq_mul, ← pow_two]
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, mul_comm (star (_ : ℂ)), phase_unit ω hw i]
      norm_num
    · rw [Matrix.one_apply_ne hij, div_pow, (trine_offdiag ω hw hij).1]
      ring
  · ext i j
    simp only [threeCopyGram, Matrix.gram_apply, TensorProduct.inner_tmul, trine_inner,
      Matrix.sub_apply, Matrix.smul_apply, outerGram, vecMulVec_apply, Pi.star_apply,
      star_one, smul_eq_mul, ← pow_two, ← pow_succ]
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, mul_comm (star (_ : ℂ)), phase_unit ω hw i]
      norm_num
    · rw [Matrix.one_apply_ne hij, div_pow, (trine_offdiag ω hw hij).2]
      norm_num

/-- At 4/5 the flag Gram is 3/2 times the complementary Fourier projection
and the failure Gram is 3/5 times the Fourier projection. -/
theorem unrestricted_attainment (ω : ℂ) (hw : IsPrimitiveRoot ω 3) :
    let P := outerGram (trineMode ω)
    let C := (3 / 2 : ℂ) • (1 - P)
    C.PosSemidef ∧ (∀ i, C i i = 1) ∧
      gramResidual (twoCopyGram ω) (threeCopyGram ω) C (4 / 5) = (3 / 5 : ℂ) • P := by
  obtain ⟨hA, hB⟩ := trine_copy_grams ω hw
  dsimp only
  rw [hA, hB]
  exact unrestricted_witness _ (mode_flat ω hw)

/-- The full interval of Gram-feasible uniform probabilities, with an attaining
unit-diagonal flag Gram and an explicit positive failure Gram. -/
theorem unrestricted_threshold (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (p : ℝ) (hp : 0 ≤ p) :
    (∃ C : Matrix (Fin 3) (Fin 3) ℂ, C.PosSemidef ∧ (∀ i, C i i = 1) ∧
      (gramResidual (twoCopyGram ω) (threeCopyGram ω) C p).PosSemidef) ↔ p ≤ 4 / 5 := by
  have ⟨hA, hB⟩ := trine_copy_grams ω hw
  change twoCopyGram ω = inputMatrix (trineMode ω) at hA
  change threeCopyGram ω = outputMatrix at hB
  constructor
  · rintro ⟨C, hC, hd, hR⟩
    rw [hA, hB] at hR
    exact unrestricted_bound _ (mode_flat ω hw) C hC hd p hp hR
  · intro h
    obtain ⟨hC, hd, hR⟩ := unrestricted_attainment ω hw
    refine ⟨(3 / 2 : ℂ) • (1 - outerGram (trineMode ω)), hC, hd, ?_⟩
    apply smaller_probability _ _ _ p (4 / 5) hp h (by norm_num)
    · unfold twoCopyGram
      exact posSemidef_gram ℂ (fun j : Fin 3 => trineKet ω j ⊗ₜ[ℂ] trineKet ω j)
    · rw [hR]
      exact (outerGram_psd _).smul (by norm_num [Complex.nonneg_iff])

/-- The failure Gram at 2/3 is a positive combination of two outer products. -/
theorem one_dimensional_attainment (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ) (hz : ∀ i, z i * star (z i) = 1) :
    gramResidual (twoCopyGram ω) (threeCopyGram ω) (outerGram z) (2 / 3) =
      (3 / 4 : ℂ) • outerGram (trineMode ω) + (1 / 12 : ℂ) • outerGram z := by
  obtain ⟨hA, hB⟩ := trine_copy_grams ω hw
  rw [hA, hB]
  exact phase_witness _ z hz

/-- Each list of three unit-modulus phases gives a one-dimensional flag Gram.
Its full interval of feasible probabilities ends at 2/3 for every phase list. -/
theorem one_dimensional_threshold (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ) (hz : ∀ i, z i * star (z i) = 1) (p : ℝ) (hp : 0 ≤ p) :
    (gramResidual (twoCopyGram ω) (threeCopyGram ω) (outerGram z) p).PosSemidef ↔
      p ≤ 2 / 3 := by
  obtain ⟨hA, hB⟩ := trine_copy_grams ω hw
  change twoCopyGram ω = inputMatrix (trineMode ω) at hA
  change threeCopyGram ω = outputMatrix at hB
  constructor
  · intro hR
    rw [hA, hB] at hR
    exact phase_bound _ z hz p hR
  · intro h
    apply smaller_probability _ _ _ p (2 / 3) hp h (by norm_num)
    · unfold twoCopyGram
      exact posSemidef_gram ℂ (fun j : Fin 3 => trineKet ω j ⊗ₜ[ℂ] trineKet ω j)
    · rw [one_dimensional_attainment ω hw z hz]
      exact ((outerGram_psd _).smul (by norm_num [Complex.nonneg_iff])).add
        ((outerGram_psd _).smul (by norm_num [Complex.nonneg_iff]))

private theorem trine_residual_formula (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) :
    gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1 =
      (3 / 4 : ℂ) • (1 + outerGram (trineMode ω)) -
        (9 / 8 : ℂ) • diagonal S.diag + (1 / 8 : ℂ) • S := by
  obtain ⟨hA, hB⟩ := trine_copy_grams ω hw
  rw [hA, hB]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [gramResidual, outerGram, vecMulVec_apply]
    ring
  · simp [gramResidual, outerGram, vecMulVec_apply, one_apply_ne hij, diagonal_apply_ne _ hij]

private theorem trine_projection_trace (ω : ℂ) (hw : IsPrimitiveRoot ω 3) :
    (outerGram (trineMode ω)).trace = 1 := by
  rw [outerGram, trace_vecMulVec, dotProduct_comm, flat_unit _ (mode_flat ω hw)]

private theorem trine_trace_gap (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) :
    let P := outerGram (trineMode ω)
    let Q := 1 - P
    let R := gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
    12 - 5 * S.trace = (P * S).trace + 8 * (Q * R).trace := by
  let P := outerGram (trineMode ω)
  let Q : Matrix (Fin 3) (Fin 3) ℂ := 1 - P
  have hPP : P * P = P := outerGram_mul _ (flat_unit _ (mode_flat ω hw))
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hPP]
  have hQtrace : Q.trace = 2 := by norm_num [Q, P, trace_sub, trine_projection_trace ω hw]
  have hQdiag (i : Fin 3) : Q i i = 2 / 3 := by
    have hi : P i i = 1 / 3 := mode_flat ω hw i
    norm_num [Q, hi]
  have hdiag : (Q * diagonal S.diag).trace = (2 / 3 : ℂ) * S.trace := by
    simp only [trace, diag_apply, mul_diagonal, hQdiag, Finset.mul_sum]
  have hQS : (Q * S).trace = S.trace - (P * S).trace := by simp [Q, sub_mul, trace_sub]
  change _ = (P * S).trace + 8 * (Q * gramResidual _ _ S 1).trace
  rw [trine_residual_formula ω hw, ← show P = outerGram (trineMode ω) from rfl]
  rw [mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, mul_add, mul_one,
    hQP, add_zero, trace_add, trace_sub, trace_smul, trace_smul, trace_smul, hQtrace, hdiag, hQS]
  simp only [smul_eq_mul]
  ring

/-- The arithmetic mean of the success diagonals is at most 4/5 for every feasible
success Gram, including Grams with unequal diagonal entries. -/
theorem mean_success_bound (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : S.PosSemidef)
    (hR : (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1).PosSemidef) :
    S.trace.re / 3 ≤ 4 / 5 := by
  let P := outerGram (trineMode ω)
  let Q : Matrix (Fin 3) (Fin 3) ℂ := 1 - P
  have hP : P.IsHermitian := (outerGram_psd _).isHermitian
  have hPP : P * P = P := outerGram_mul _ (flat_unit _ (mode_flat ω hw))
  have hQ : Q.IsHermitian := isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPP]
  have hPS := projection_trace_nonneg hP hPP hS
  have hQR := projection_trace_nonneg hQ hQQ hR
  have hgap := congrArg Complex.re (trine_trace_gap ω hw S)
  change (12 - 5 * S.trace).re =
    (P * S).trace.re + (8 * (Q * gramResidual _ _ S 1).trace).re at hgap
  norm_num [Complex.mul_re] at hgap
  linarith

private theorem mul_projection_eq_zero {Q R : Matrix (Fin 3) (Fin 3) ℂ}
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hR : R.PosSemidef)
    (hzero : (Q * R).trace.re = 0) : R * Q = 0 := by
  have hQRQ := hR.conjTranspose_mul_mul_same Q
  have htrace : (Qᴴ * R * Q).trace = (Q * R).trace := by
    rw [hQ.eq, trace_mul_cycle, hQQ]
  have hsum : (Qᴴ * R * Q).trace = 0 := by
    apply Complex.ext
    · rw [htrace, hzero, Complex.zero_re]
    · exact (Complex.nonneg_iff.mp hQRQ.trace_nonneg).2.symm
  have hdiag (j : Fin 3) : (Qᴴ * R * Q) j j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hQRQ.diag_nonneg (i := i))).mp hsum j
      (Finset.mem_univ j)
  ext i j
  have hj : R *ᵥ (fun k => Q k j) = 0 := by
    apply hR.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.mul_assoc] at hdiag
    exact hdiag j
  exact congrFun hj i

private theorem trine_mean_attainment (ω : ℂ) (hw : IsPrimitiveRoot ω 3) :
    let P := outerGram (trineMode ω)
    let S := (6 / 5 : ℂ) • (1 - P)
    S.PosSemidef ∧ gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1 = (3 / 5 : ℂ) • P ∧
      S.trace.re / 3 = 4 / 5 := by
  let P := outerGram (trineMode ω)
  let C : Matrix (Fin 3) (Fin 3) ℂ := (3 / 2 : ℂ) • (1 - P)
  have ⟨hC, _, hres⟩ := unrestricted_attainment ω hw
  have hscale : (6 / 5 : ℂ) • (1 - P) = (4 / 5 : ℂ) • C := by
    change _ = (4 / 5 : ℂ) • ((3 / 2 : ℂ) • (1 - P))
    rw [smul_smul]
    norm_num
  change _ ∧ gramResidual _ _ ((6 / 5 : ℂ) • (1 - P)) 1 = _ ∧ _
  refine ⟨hscale ▸ hC.smul (by norm_num [Complex.nonneg_iff]), ?_, ?_⟩
  · rw [hscale]
    change gramResidual _ _ C (4 / 5) = _ at hres
    simpa [gramResidual, hadamard_smul] using hres
  · change (((6 / 5 : ℂ) • (1 - P)).trace).re / 3 = _
    norm_num [P, trace_smul, trace_sub, trine_projection_trace ω hw, smul_eq_mul]

/-- The unique feasible success and failure Grams at mean success 4/5 are the
scaled complementary Fourier projections. The converse certifies attainment. -/
theorem mean_success_eq_iff (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (S R : Matrix (Fin 3) (Fin 3) ℂ) :
    let P := outerGram (trineMode ω)
    (S.PosSemidef ∧ R.PosSemidef ∧
      R = gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1 ∧ S.trace.re / 3 = 4 / 5) ↔
      S = (6 / 5 : ℂ) • (1 - P) ∧ R = (3 / 5 : ℂ) • P := by
  let v := trineMode ω
  let P := outerGram v
  let Q : Matrix (Fin 3) (Fin 3) ℂ := 1 - P
  have hP : P.IsHermitian := (outerGram_psd v).isHermitian
  have hPP : P * P = P := outerGram_mul v (flat_unit v (mode_flat ω hw))
  have hQ : Q.IsHermitian := isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPP]
  have ⟨hSopt, hRopt, hmean⟩ := trine_mean_attainment ω hw
  change (_ ∧ _ ∧ R = gramResidual _ _ S 1 ∧ _) ↔ S = (6 / 5 : ℂ) • Q ∧ R = (3 / 5 : ℂ) • P
  constructor
  · rintro ⟨hS, hR, hres, hmeanS⟩
    have hgap := trine_trace_gap ω hw S
    change 12 - 5 * S.trace =
      (P * S).trace + 8 * (Q * gramResidual _ _ S 1).trace at hgap
    rw [← hres] at hgap
    have hre := congrArg Complex.re hgap
    norm_num [Complex.mul_re] at hre
    have hzero : (Q * R).trace.re = 0 := by
      linarith [projection_trace_nonneg hP hPP hS, projection_trace_nonneg hQ hQQ hR]
    have hRQ := mul_projection_eq_zero hQ hQQ hR hzero
    have hQR : Q * R = 0 := by
      simpa only [conjTranspose_mul, hQ.eq, hR.isHermitian.eq, conjTranspose_zero]
        using congrArg Matrix.conjTranspose hRQ
    have hRP : R * P = R :=
      (sub_eq_zero.mp (by simpa only [Q, mul_sub, mul_one] using hRQ)).symm
    have hPR : P * R = R :=
      (sub_eq_zero.mp (by simpa only [Q, sub_mul, one_mul] using hQR)).symm
    have htrS : S.trace = 12 / 5 := by
      apply Complex.ext
      · norm_num
        linarith
      · simpa using (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm
    have htrR : R.trace = 3 / 5 := by
      rw [hres, trine_residual_formula ω hw, trace_add, trace_sub,
        trace_smul, trace_smul, trace_smul, trace_add, trace_one, trace_diagonal,
        ← trace, trine_projection_trace ω hw, htrS]
      norm_num [smul_eq_mul]
    have hnormal : R = (3 / 5 : ℂ) • P := calc
      R = P * R * P := by rw [hPR, hRP]
      _ = (P * R).trace • P := by
        simp only [P, outerGram, vecMulVec_mul, vecMul_vecMulVec, trace_vecMulVec,
          vecMulVec_smul, dotProduct_comm v]
      _ = _ := by rw [hPR, htrR]
    refine ⟨?_, hnormal⟩
    have he : gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1 =
        gramResidual (twoCopyGram ω) (threeCopyGram ω) ((6 / 5 : ℂ) • Q) 1 :=
      hres.symm.trans (hnormal.trans hRopt.symm)
    rw [trine_residual_formula ω hw, trine_residual_formula ω hw] at he
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) he
    by_cases h : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        diagonal_apply_eq, diag_apply] at hij
      linear_combination -hij
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        diagonal_apply_ne _ h, mul_zero, sub_zero] at hij
      linear_combination 8 * hij
  · rintro ⟨rfl, rfl⟩
    exact ⟨hSopt, (outerGram_psd v).smul (by norm_num [Complex.nonneg_iff]), hRopt.symm, hmean⟩

#print axioms trine_copy_grams
#print axioms unrestricted_threshold
#print axioms unrestricted_attainment
#print axioms one_dimensional_threshold
#print axioms one_dimensional_attainment
#print axioms mean_success_bound
#print axioms mean_success_eq_iff

end

end D5.S3.Quantum.PureState.TrineHeraldedCloning
