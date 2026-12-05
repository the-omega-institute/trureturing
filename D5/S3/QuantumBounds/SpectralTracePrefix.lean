/- GID: D5/S3/QuantumBounds/SpectralTracePrefix
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/SpectralTracePrefix
   mirror-E: none(waiver:non-computational-content)
   anchors: []
   utility: none
   digest: Sharp Hermitian trace deficit and a normalized Gram trace prefix bound. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.SpectralTracePrefix

open scoped BigOperators

private theorem trace_sq_eq_sum_eigenvalue_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ j, hA.eigenvalues j ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem scalar_deficit {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    let M := (1 + Real.sqrt (s.card + 1 : ℝ)) / 2
    M * (1 + ∑ j ∈ s, a j ^ 2) - (1 + ∑ j ∈ s, a j) =
      M * ∑ j ∈ s, (a j - 1 / (2 * M)) ^ 2 := by
  intro M
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hquad : 4 * M * (M - 1) = (s.card : ℝ) := by
    dsimp [M]
    nlinarith [Real.sq_sqrt (show 0 ≤ (s.card + 1 : ℝ) by positivity)]
  have hterm (j : ι) :
      M * (a j - 1 / (2 * M)) ^ 2 = M * a j ^ 2 - a j + 1 / (4 * M) := by
    field_simp [hM.ne']
    ring
  have hconst : (s.card : ℝ) * (1 / (4 * M)) = M - 1 := by
    field_simp [hM.ne']
    linarith only [hquad]
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  ring

/-- A real Hermitian matrix with a distinguished eigenvalue one has a sharp trace
comparison. The deficit is a sum of squares over the other eigenvalue indices. -/
theorem matrix_deficit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (r : ι) (hr : hA.eigenvalues r = 1) :
    let M := (1 + Real.sqrt (Fintype.card ι : ℝ)) / 2
    M * (A ^ 2).trace - A.trace =
      M * (∑ j ∈ Finset.univ.erase r, (hA.eigenvalues j - 1 / (2 * M)) ^ 2) ∧
    A.trace ≤ M * (A ^ 2).trace ∧
    (A.trace = M * (A ^ 2).trace ↔ ∀ j ≠ r, hA.eigenvalues j = 1 / (2 * M)) := by
  intro M
  let s := Finset.univ.erase r
  have hcard : (s.card : ℝ) + 1 = (Fintype.card ι : ℝ) := by
    exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ r)).trans Finset.card_univ
  have hsplit (a : ι → ℝ) : ∑ j, a j = a r + ∑ j ∈ s, a j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
  have hdeficit :
      M * (A ^ 2).trace - A.trace =
        M * ∑ j ∈ s, (hA.eigenvalues j - 1 / (2 * M)) ^ 2 := by
    rw [trace_sq_eq_sum_eigenvalue_sq hA, hA.trace_eq_sum_eigenvalues]
    change M * (∑ j, hA.eigenvalues j ^ 2) - (∑ j, hA.eigenvalues j) = _
    rw [hsplit (fun j => hA.eigenvalues j ^ 2), hsplit hA.eigenvalues, hr, one_pow]
    have h := scalar_deficit s hA.eigenvalues
    dsimp only at h
    rw [hcard] at h
    exact h
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hsq : ∀ j ∈ s, 0 ≤ (hA.eigenvalues j - 1 / (2 * M)) ^ 2 :=
    fun _ _ => sq_nonneg _
  refine ⟨hdeficit, sub_nonneg.mp ?_, ?_⟩
  · rw [hdeficit]
    exact mul_nonneg hM.le (Finset.sum_nonneg hsq)
  · rw [eq_comm, ← sub_eq_zero, hdeficit, mul_eq_zero, or_iff_right hM.ne',
      Finset.sum_eq_zero_iff_of_nonneg hsq]
    simp [s, sub_eq_zero]

private theorem inv_of_mul_eq {loss t s : ℝ} (hs : s ≠ 0) (hstep : loss * t = s) :
    loss⁻¹ = t / s := by
  have hloss : loss ≠ 0 := fun h => hs (by simp [← hstep, h])
  rw [eq_div_iff hs, ← hstep, inv_mul_cancel_left₀ hloss]

/-- A prefix with `k + 1` normalized real Hermitian matrices. To apply this to an
arbitrary initial real matrix `B` and successive real symmetric matrices `C i`, take a
positive initial scale `x₀` and positive scales `x i` for `C i`. Set
`s₀ = (B * B.transpose).trace / x₀ ^ 2`, assuming this value is positive, and
`A i = (x i)⁻¹ • C i`. Set `loss 0 = x 0 / x₀ ^ 2` and
`loss i.succ = x i.succ / (x i.castSucc) ^ 2`. The step equations follow from
`(C 0).trace = (B * B.transpose).trace` and
`(C i.succ).trace = (C i.castSucc * (C i.castSucc).transpose).trace`, using symmetry
of the preceding `C i.castSucc` to turn its Gram product into its square.
Each normalized matrix must have a distinguished eigenvalue one and spectrum in `[0, 1]`. -/
theorem matrix_prefix {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin (k + 1) → Matrix ι ι ℝ) (hA : ∀ i, (A i).IsHermitian)
    (r : Fin (k + 1) → ι) (hr : ∀ i, (hA i).eigenvalues (r i) = 1)
    (hspec : ∀ i j, (hA i).eigenvalues j ∈ Set.Icc (0 : ℝ) 1)
    (s₀ : ℝ) (hs₀ : 0 < s₀) (loss : Fin (k + 1) → ℝ)
    (hfirst : loss 0 * (A 0).trace = s₀)
    (hstep : ∀ i : Fin k, loss i.succ * (A i.succ).trace = (A i.castSucc ^ 2).trace) :
    let M := (1 + Real.sqrt (Fintype.card ι : ℝ)) / 2
    s₀ * (∏ i, (loss i)⁻¹) =
      (A (Fin.last k)).trace * (∏ i : Fin k, (A i.castSucc).trace / (A i.castSucc ^ 2).trace) ∧
    s₀ * (∏ i, (loss i)⁻¹) ≤ (Fintype.card ι : ℝ) * M ^ k := by
  intro M
  let t : Fin (k + 1) → ℝ := fun i => (A i).trace
  let s : Fin (k + 1) → ℝ := fun i => (A i ^ 2).trace
  have hs (i : Fin (k + 1)) : 0 < s i := by
    change 0 < (A i ^ 2).trace
    rw [trace_sq_eq_sum_eigenvalue_sq (hA i)]
    calc
      0 < (hA i).eigenvalues (r i) ^ 2 := by rw [hr i, one_pow]; exact zero_lt_one
      _ ≤ ∑ j, (hA i).eigenvalues j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ((hA i).eigenvalues j)) (Finset.mem_univ _)
  have ht (i : Fin (k + 1)) : 0 ≤ t i := by
    change 0 ≤ (A i).trace
    rw [(hA i).trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg (fun j _ => (hspec i j).1)
  have hlast : t (Fin.last k) ≤ (Fintype.card ι : ℝ) := by
    change (A (Fin.last k)).trace ≤ _
    rw [(hA (Fin.last k)).trace_eq_sum_eigenvalues]
    calc
      _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum (fun j _ => (hspec (Fin.last k) j).2)
      _ = _ := by simp
  have hprod : s₀ * (∏ i, (loss i)⁻¹) =
      t (Fin.last k) * (∏ i : Fin k, t i.castSucc / s i.castSucc) := by
    calc
      _ = s₀ * (t 0 / s₀ * ∏ i : Fin k, t i.succ / s i.castSucc) := by
        rw [Fin.prod_univ_succ, inv_of_mul_eq hs₀.ne' hfirst]
        simp only [t, fun i : Fin k => inv_of_mul_eq (hs i.castSucc).ne' (hstep i)]
      _ = (∏ i, t i) / (∏ i : Fin k, s i.castSucc) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hs₀.ne', Finset.prod_div_distrib,
          ← mul_div_assoc, ← Fin.prod_univ_succ t]
      _ = _ := by
        rw [Fin.prod_univ_castSucc t, Finset.prod_div_distrib, ← mul_div_assoc,
          mul_comm (t (Fin.last k))]
  have hratio (i : Fin k) : 0 ≤ t i.castSucc / s i.castSucc :=
    div_nonneg (ht _) (hs _).le
  have hbound : (∏ i : Fin k, t i.castSucc / s i.castSucc) ≤ M ^ k := by
    calc
      _ ≤ ∏ _i : Fin k, M := Finset.prod_le_prod₀ (fun i _ => hratio i) (fun i _ =>
        (div_le_iff₀ (hs _)).2 ((matrix_deficit (hA i.castSucc) (r i.castSucc) (hr _)).2.1))
      _ = _ := by simp
  refine ⟨hprod, ?_⟩
  rw [hprod]
  exact mul_le_mul hlast hbound (Finset.prod_nonneg fun i _ => hratio i)
    (Nat.cast_nonneg _)

end D5.S3.QuantumBounds.SpectralTracePrefix
