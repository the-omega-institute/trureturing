/- GID: D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim; result=D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result; claim=D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim
   digest: An exact growth lower bound refutes Conjecture 2 for the three-season system. -/

/- Theorem 15 of arXiv:2407.07553v2 already implies the growth lower bound
   used in the strict counterexample. -/

import D5.S3.Combinatorics.Graph.PerronFrobenius.MCMCSupplier.LinearAlgebra.Matrix.PerronFrobenius.Dominance
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Benaïm–Lobry–Sari–Strickler, arXiv:2407.07553v2, §3.2.2, equations (39)–(40)
and Conjecture 2. The lower bound uses the growth rates of the actual seasonal product.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology ENNReal

noncomputable section

namespace D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- The generator in the first third of the period. -/
def seasonOne (a b m : ℝ) : Mat := !![a - m, 0, 0; m, b, 0; 0, 0, b]

/-- The generator in the second third of the period. -/
def seasonTwo (a b m : ℝ) : Mat := !![b, 0, m; 0, b, 0; 0, 0, a - m]

/-- The generator in the last third of the period. -/
def seasonThree (a b m : ℝ) : Mat := !![b, 0, 0; 0, a - m, 0; 0, m, b]

/-- The chronological product acting on column states in system (39). -/
def monodromy (a b m T : ℝ) : Mat :=
  NormedSpace.exp ((T / 3) • seasonThree a b m) *
    NormedSpace.exp ((T / 3) • seasonTwo a b m) *
    NormedSpace.exp ((T / 3) • seasonOne a b m)

/-- Logarithm of the Perron root per unit of physical time. -/
def growth (a b m T : ℝ) : ℝ :=
  Real.log (spectralRadius ℂ ((monodromy a b m T).map (algebraMap ℝ ℂ))).toReal / T

/-- Conjecture 2. Each real infinity filter is eventually in the positive half-line. -/
def claim : Prop :=
  ∀ a b : ℝ, b ≤ a →
    (∀ T : ℝ, 0 < T → Tendsto (fun m => growth a b m T) atTop (𝓝 b)) ∧
    (∀ m : ℝ, 0 < m → Tendsto (growth a b m) atTop (𝓝 ((a + b - m) / 2)))

private theorem exp_shear (A P Q : Mat) (d : Fin 3 → ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A = P * diagonal d * Q) :
    NormedSpace.exp A = P * diagonal (fun i => Real.exp (d i)) * Q := by
  let U : Matˣ := ⟨P, Q, hPQ, hQP⟩
  change NormedSpace.exp A = (U : Mat) * diagonal (fun i => Real.exp (d i)) * (↑(U⁻¹) : Mat)
  rw [hA]
  change NormedSpace.exp ((U : Mat) * diagonal d * (↑(U⁻¹) : Mat)) = _
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]

private theorem exp_seasonOne_witness (h : ℝ) :
    NormedSpace.exp (h • seasonOne 1 (-1) 3) =
      Real.exp (-h) • !![Real.exp (-h), 0, 0; 3 * (1 - Real.exp (-h)), 1, 0; 0, 0, 1] := by
  let P : Mat := !![1, 0, 0; -3, 1, 0; 0, 0, 1]
  let Q : Mat := !![1, 0, 0; 3, 1, 0; 0, 0, 1]
  let d : Fin 3 → ℝ := ![-h + -h, -h, -h]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hA : h • seasonOne 1 (-1) 3 = P * diagonal d * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonOne, P, Q, d, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMul_diagonal] <;> ring
  rw [exp_shear _ P Q d hPQ hQP hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, d, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal,
      Real.exp_add]
  ring

private theorem exp_seasonTwo_witness (h : ℝ) :
    NormedSpace.exp (h • seasonTwo 1 (-1) 3) =
      Real.exp (-h) • !![1, 0, 3 * (1 - Real.exp (-h)); 0, 1, 0; 0, 0, Real.exp (-h)] := by
  let P : Mat := !![1, 0, -3; 0, 1, 0; 0, 0, 1]
  let Q : Mat := !![1, 0, 3; 0, 1, 0; 0, 0, 1]
  let d : Fin 3 → ℝ := ![-h, -h, -h + -h]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hA : h • seasonTwo 1 (-1) 3 = P * diagonal d * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonTwo, P, Q, d, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMul_diagonal] <;> ring
  rw [exp_shear _ P Q d hPQ hQP hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, d, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal,
      Real.exp_add]
  ring

private theorem exp_seasonThree_witness (h : ℝ) :
    NormedSpace.exp (h • seasonThree 1 (-1) 3) =
      Real.exp (-h) • !![1, 0, 0; 0, Real.exp (-h), 0; 0, 3 * (1 - Real.exp (-h)), 1] := by
  let P : Mat := !![1, 0, 0; 0, 1, 0; 0, -3, 1]
  let Q : Mat := !![1, 0, 0; 0, 1, 0; 0, 3, 1]
  let d : Fin 3 → ℝ := ![-h, -h + -h, -h]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hA : h • seasonThree 1 (-1) 3 = P * diagonal d * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonThree, P, Q, d, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMul_diagonal] <;> ring
  rw [exp_shear _ P Q d hPQ hQP hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, d, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal,
      Real.exp_add]
  ring

private def normalized (u v : ℝ) : Mat := !![u, 0, v; u * v, u, 0; v ^ 2, v, u]

/-- The transfer entry after removing the common exponential of the low growth rate. -/
private def transfer (m d h : ℝ) : ℝ :=
  if d = 0 then m * h else (m / d) * (Real.exp (d * h) - 1)

private theorem exp_square_zero (N : Mat) (hN : N ^ 2 = 0) :
    NormedSpace.exp N = 1 + N := by
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    have h : 2 ≤ n := Nat.le_of_not_gt (by simpa [Finset.mem_range] using hn)
    rw [← Nat.add_sub_of_le h, pow_add, hN, zero_mul, smul_zero]

private theorem exp_diagonal_transfer (i j : Fin 3) (hij : i ≠ j) (b m d h : ℝ) :
    NormedSpace.exp (diagonal (fun k => h * b + if k = j then d * h else 0) +
      single i j (h * m) : Mat) =
    Real.exp (b * h) •
      (diagonal (fun k => if k = j then Real.exp (d * h) else 1) +
        single i j (transfer m d h)) := by
  by_cases hd : d = 0
  · subst d
    let N : Mat := single i j (h * m)
    have hn : N ^ 2 = 0 := by simp [N, pow_two, hij.symm]
    have hc : Commute (diagonal (fun _ : Fin 3 => h * b) : Mat) N :=
      Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
    simp only [zero_mul, ite_self, add_zero]
    rw [Matrix.exp_add_of_commute _ _ hc, exp_square_zero _ hn, Matrix.exp_diagonal,
      Pi.exp_def, ← Real.exp_eq_exp_ℝ, mul_comm h b]
    simp only [transfer, ite_true, zero_mul, Real.exp_zero, ite_self, diagonal_one]
    rw [← Matrix.smul_eq_diagonal_mul]
    congr 2
    simp [N, mul_comm h m]
  · let c := m / d
    let P : Mat := 1 + single i j c
    let Q : Mat := 1 - single i j c
    let t : Fin 3 → ℝ := fun k => h * b + if k = j then d * h else 0
    have hsq : (single i j c : Mat) * single i j c = 0 := by simp [hij.symm]
    have hpq : P * Q = 1 := by simp [P, Q, add_mul, mul_sub, hsq]
    have hqp : Q * P = 1 := by
      simp [P, Q, sub_mul, mul_add, hsq]
    have shear (x : Fin 3 → ℝ) :
        P * diagonal x * Q = diagonal x + single i j (c * (x j - x i)) := by
      have hl : (single i j c : Mat) * diagonal x = single i j (c * x j) := by
        ext k l
        rw [Matrix.mul_diagonal]
        by_cases e : i = k ∧ j = l
        · rcases e with ⟨rfl, rfl⟩
          simp
        · simp [Matrix.single_apply, e]
      have hr : diagonal x * (single i j c : Mat) = single i j (x i * c) := by
        ext k l
        rw [Matrix.diagonal_mul]
        by_cases e : i = k ∧ j = l
        · rcases e with ⟨rfl, rfl⟩
          simp
        · simp [Matrix.single_apply, e]
      rw [show P = 1 + single i j c from rfl, show Q = 1 - single i j c from rfl]
      simp [add_mul, mul_sub, hl, hr, mul_add, hij.symm]
      ext k l
      by_cases e : i = k ∧ j = l
      · rcases e with ⟨rfl, rfl⟩
        simp [sub_mul, mul_sub]
        ring
      · simp [Matrix.single_apply, e]
    have hA : (diagonal t + single i j (h * m) : Mat) = P * diagonal t * Q := by
      rw [shear]
      congr 2
      simp [t, hij, c]
      field_simp
    change NormedSpace.exp (diagonal t + single i j (h * m) : Mat) = _
    rw [exp_shear _ P Q t hpq hqp hA, shear]
    have he (k : Fin 3) :
        Real.exp (t k) = Real.exp (b * h) * (if k = j then Real.exp (d * h) else 1) := by
      by_cases hk : k = j <;> simp [t, hk, Real.exp_add, mul_comm h b]
    ext k l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [he j, he i]
    simp only [ite_self, ite_eq_right hij, transfer, ite_eq_right hd, c]
    by_cases eql : k = l
    · subst l
      have en : ¬(i = k ∧ j = k) := fun ⟨e₁, e₂⟩ => hij (e₁.trans e₂.symm)
      simp [Matrix.diagonal_apply, Matrix.single_apply, en, he]
    · by_cases e : i = k ∧ j = l
      · rcases e with ⟨rfl, rfl⟩
        simp [Matrix.diagonal_apply, hij]
        ring
      · simp [Matrix.diagonal_apply, eql, Matrix.single_apply, e]

private def companion (u v : ℝ) : Mat := !![0, 0, 1; u, 0, 0; v, 1, 0]

private theorem normalized_eq_companion_cube (u v : ℝ) :
    normalized u v = companion u v ^ 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalized, companion, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private theorem monodromy_eq_companion_cube (a b m T : ℝ) :
    monodromy a b m T = Real.exp (b * T) •
      companion (Real.exp ((a - b - m) * (T / 3))) (transfer m (a - b - m) (T / 3)) ^ 3 := by
  let h := T / 3
  let d := a - b - m
  let u := Real.exp (d * h)
  let v := transfer m d h
  have h₁ : h • seasonOne a b m =
      diagonal (fun k => h * b + if k = (0 : Fin 3) then d * h else 0) +
        single 1 0 (h * m) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonOne, Matrix.diagonal_apply, Matrix.single_apply, d] <;> ring
  have h₂ : h • seasonTwo a b m =
      diagonal (fun k => h * b + if k = (2 : Fin 3) then d * h else 0) +
        single 0 2 (h * m) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonTwo, Matrix.diagonal_apply, Matrix.single_apply, d] <;> ring
  have h₃ : h • seasonThree a b m =
      diagonal (fun k => h * b + if k = (1 : Fin 3) then d * h else 0) +
        single 2 1 (h * m) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonThree, Matrix.diagonal_apply, Matrix.single_apply, d] <;> ring
  have hscale : Real.exp (b * h) * Real.exp (b * h) * Real.exp (b * h) = Real.exp (b * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [h]
    ring
  change NormedSpace.exp (h • seasonThree a b m) *
    NormedSpace.exp (h • seasonTwo a b m) * NormedSpace.exp (h • seasonOne a b m) =
      Real.exp (b * T) • companion u v ^ 3
  rw [h₁, h₂, h₃, exp_diagonal_transfer 2 1 (by decide), exp_diagonal_transfer 0 2 (by decide),
    exp_diagonal_transfer 1 0 (by decide), ← normalized_eq_companion_cube]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_assoc, hscale]
  apply congrArg (fun X : Mat => Real.exp (b * T) • X)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalized, u, v, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Matrix.single_apply, pow_two]

private theorem monodromy_witness (T : ℝ) :
    monodromy 1 (-1) 3 T =
      Real.exp (-T) • normalized (Real.exp (-(T / 3))) (3 * (1 - Real.exp (-(T / 3)))) := by
  have hs : Real.exp (-(T / 3)) * Real.exp (-(T / 3)) * Real.exp (-(T / 3)) =
      Real.exp (-T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [monodromy, exp_seasonThree_witness, exp_seasonTwo_witness, exp_seasonOne_witness]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_assoc, hs]
  apply congrArg (fun N : Mat => Real.exp (-T) • N)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalized, Matrix.mul_apply, Fin.sum_univ_three, pow_two]

/-- The dominant positive eigenvalue of a nonnegative irreducible matrix is its spectral radius. -/
private theorem perron_eigenpair {M : Mat} (hi : M.IsIrreducible) :
    ∃ r : ℝ, ∃ x : Fin 3 → ℝ, 0 < r ∧ (∀ i, 0 < x i) ∧ M *ᵥ x = r • x ∧
      spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) = ENNReal.ofReal r := by
  obtain ⟨r, x, hr, hx, he, hroot⟩ :=
    Matrix.perron_root_eq_positive_eigenvalue hi hi.nonneg
  let z : Fin 3 → ℂ := fun i => (x i : ℂ)
  have hz : z ≠ 0 := by
    intro hz
    have hzero : (x 0 : ℂ) = 0 := congrFun hz 0
    exact (ne_of_gt (hx 0)) (by exact_mod_cast hzero)
  have hez : M.map (algebraMap ℝ ℂ) *ᵥ z = (r : ℂ) • z := by
    ext i
    have hxi : (M *ᵥ x) i = r * x i := by simpa using congrFun he i
    simpa [z, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] using
      congrArg (fun a : ℝ => (a : ℂ)) hxi
  have hmem := Matrix.mem_spectrum_of_eigenvalue hz hez
  refine ⟨r, x, hr, hx, he, ?_⟩
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    have hdom := Matrix.eigenvalue_abs_le_perron_root hi hi.nonneg hμ
    rw [hroot] at hdom
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hdom
  · have hnorm : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
      simp [Complex.nnnorm_real, Real.nnnorm_of_nonneg hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]
    rw [← hnorm]
    exact le_iSup_of_le (r : ℂ) (le_iSup_of_le hmem le_rfl)

private theorem normalized_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∀ i j, 0 ≤ normalized u v i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [normalized] <;> positivity

private theorem normalized_square_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∀ i j, 0 < (normalized u v ^ 2) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [normalized, pow_two, Matrix.mul_apply, Fin.sum_univ_three] <;> positivity

private theorem transfer_pos_and_sum (m d h : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hmd : 0 ≤ d + m) :
    0 < transfer m d h ∧ 1 ≤ Real.exp (d * h) + transfer m d h := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have hu := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hd hh)
    have hp : 0 < transfer m d h := by
      simp only [transfer, ite_eq_right hd.ne]
      exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hm hd) (sub_neg.mpr hu)
    refine ⟨hp, ?_⟩
    have hdiv : 1 ≤ m / (-d) := (le_div_iff₀ (neg_pos.mpr hd)).2 (by linarith)
    have heq : transfer m d h = m / (-d) * (1 - Real.exp (d * h)) := by
      rw [transfer, ite_eq_right hd.ne, div_neg]
      ring
    rw [heq]
    linarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hu.le)]
  · simp [transfer, mul_pos hm hh, (mul_pos hm hh).le]
  · have hu := Real.one_lt_exp_iff.mpr (mul_pos hd hh)
    have hp : 0 < transfer m d h := by
      simp only [transfer, ite_eq_right hd.ne']
      exact mul_pos (div_pos hm hd) (sub_pos.mpr hu)
    exact ⟨hp, by linarith⟩

private theorem companion_root_and_radius {q u v : ℝ} (hq : 0 < q) (hu : 0 < u)
    (hv : 0 < v) (huv : 1 ≤ u + v) :
    ∃ y : ℝ, 1 ≤ y ∧ v ≤ y ^ 2 ∧ y ^ 2 ≤ v + u ∧
      spectralRadius ℂ ((q • companion u v ^ 3 : Mat).map (algebraMap ℝ ℂ)) =
        ENNReal.ofReal (q * y ^ 3) := by
  let K := companion u v
  have hk : ∀ i j, 0 ≤ K i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [K, companion] <;> positivity
  have hki : K.IsIrreducible := (Matrix.isIrreducible_iff_exists_pow_pos hk).mpr (by
    intro i j
    refine ⟨6, by decide, ?_⟩
    change 0 < (companion u v ^ 6) i j
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, ← normalized_eq_companion_cube]
    exact normalized_square_pos hu hv i j)
  obtain ⟨y, x, hy, hx, he, _⟩ := perron_eigenpair hki
  have h0 : x 2 = y * x 0 := by
    simpa [K, companion, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he 0
  have h1 : u * x 0 = y * x 1 := by
    simpa [K, companion, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he 1
  have h2 : v * x 0 + x 1 = y * x 2 := by
    simpa [K, companion, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he 2
  have hcubic : y ^ 3 = v * y + u := by
    apply mul_right_cancel₀ (hx 0).ne'
    linear_combination -(y ^ 2) * h0 - h1 - y * h2
  have hy₁ : 1 ≤ y := by
    by_contra! hlt
    have hsq : y ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + y by positivity)]
    have hy3 : y ^ 3 < y := by nlinarith [mul_pos hy (sub_pos.mpr hsq)]
    have hin : y * (v + u) ≤ v * y + u := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hlt.le)]
    have hin' := mul_le_mul_of_nonneg_left huv hy.le
    nlinarith
  have hl : v ≤ y ^ 2 := by
    apply le_of_mul_le_mul_right _ hy
    nlinarith
  have hh : y ^ 2 ≤ v + u := by
    apply le_of_mul_le_mul_right _ hy
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hy₁)]
  refine ⟨y, hy₁, hl, hh, ?_⟩
  have hpower (n : ℕ) : K ^ n *ᵥ x = y ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, he, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm (y ^ n) y]
  have hscaled : (q • K ^ 3) *ᵥ x = (q * y ^ 3) • x := by
    rw [Matrix.smul_mulVec, hpower, smul_smul]
  let N := q • K ^ 3
  have hN : N = q • normalized u v := congrArg (q • ·) (normalized_eq_companion_cube u v).symm
  have hn : ∀ i j, 0 ≤ N i j := by
    intro i j
    rw [hN, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hq.le (normalized_nonneg hu hv i j)
  have hi : N.IsIrreducible := (Matrix.isIrreducible_iff_exists_pow_pos hn).mpr (by
    intro i j
    refine ⟨2, by decide, ?_⟩
    rw [hN, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (mul_pos hq hq) (by simpa only [pow_two] using normalized_square_pos hu hv i j))
  obtain ⟨r, w, hr, hw, hwe, hrad⟩ := perron_eigenpair hi
  have heval {z : ℝ} {s : Fin 3 → ℝ} (hz : 0 < z) (hs : ∀ i, 0 < s i)
      (hse : N *ᵥ s = z • s) : z = Matrix.CollatzWielandt.perronRoot N :=
    le_antisymm (Matrix.CollatzWielandt.eigenvalue_le_perron_root_of_positive_eigenvector
      hn hz hs hse) (Matrix.CollatzWielandt.eigenvalue_is_ub_of_positive_eigenvector hn hz hs hse)
  have eq := (heval hr hw hwe).trans (heval (mul_pos hq (pow_pos hy 3)) hx hscaled).symm
  rwa [eq] at hrad

private theorem growth_eq_log_companion {a b m T : ℝ} (hab : b ≤ a) (hm : 0 < m) (hT : 0 < T) :
    ∃ y : ℝ, 1 ≤ y ∧ transfer m (a - b - m) (T / 3) ≤ y ^ 2 ∧
      y ^ 2 ≤ transfer m (a - b - m) (T / 3) + Real.exp ((a - b - m) * (T / 3)) ∧
      growth a b m T = b + Real.log (y ^ 2) / (2 * (T / 3)) := by
  obtain ⟨hv, hs⟩ := transfer_pos_and_sum m (a - b - m) (T / 3) hm (by positivity) (by linarith)
  obtain ⟨y, hy, hl, hu, hrad⟩ := companion_root_and_radius
    (Real.exp_pos (b * T)) (Real.exp_pos ((a - b - m) * (T / 3))) hv hs
  refine ⟨y, hy, hl, by linarith, ?_⟩
  have hypos : 0 < y := zero_lt_one.trans_le hy
  rw [growth, monodromy_eq_companion_cube, hrad, ENNReal.toReal_ofReal (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hypos.ne'), Real.log_exp, Real.log_pow,
    Real.log_pow]
  push_cast
  field_simp


private theorem growth_witness_lower (T : ℝ) (hT : 0 < T) :
    -1 ≤ growth 1 (-1) 3 T := by
  let u := Real.exp (-(T / 3))
  let v := 3 * (1 - u)
  let q := Real.exp (-T)
  let M := monodromy 1 (-1) 3 T
  have hM : M = q • normalized u v := monodromy_witness T
  have hu : 0 < u := Real.exp_pos _
  have hu₁ : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv : 0 < v := by dsimp [v]; linarith
  have hq : 0 < q := Real.exp_pos _
  have hn : ∀ i j, 0 ≤ M i j := by
    rw [hM]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [normalized, Matrix.smul_apply, smul_eq_mul] <;> positivity
  have hi : M.IsIrreducible := (Matrix.isIrreducible_iff_exists_pow_pos hn).mpr (by
    intro i j
    refine ⟨2, by decide, ?_⟩
    rw [hM, pow_two]
    fin_cases i <;> fin_cases j <;>
      simp [normalized, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      first | positivity | exact ⟨hq.ne', hv.ne'⟩ | exact ⟨hq.ne', hu.ne'⟩)
  have hc : ∀ j, q ≤ ∑ i, M i j := by
    rw [hM]
    have huv : 1 ≤ u + v := by dsimp [v]; linarith
    have hvv : v ≤ u * v + v ^ 2 := by nlinarith [mul_nonneg hv.le (sub_nonneg.mpr huv)]
    intro j
    fin_cases j <;>
      simp [normalized, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] <;>
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr huv), mul_nonneg hq.le (sub_nonneg.mpr hvv)]
  obtain ⟨r, x, hr, hx, he, hrad⟩ := perron_eigenpair hi
  have hsum : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => hx j) Finset.univ_nonempty
  have hweighted : q * (∑ j, x j) ≤ r * ∑ j, x j := calc
    q * (∑ j, x j) = ∑ j, q * x j := Finset.mul_sum _ _ _
    _ ≤ ∑ j, (∑ i, M i j) * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hx j).le
    _ = ∑ i, (M *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm
    _ = r * ∑ j, x j := by rw [he, Finset.mul_sum]; rfl
  have hqr : q ≤ r := le_of_mul_le_mul_right hweighted hsum
  have hlog := Real.log_le_log hq hqr
  change Real.log (Real.exp (-T)) ≤ Real.log r at hlog
  rw [Real.log_exp] at hlog
  rw [growth, hrad, ENNReal.toReal_ofReal hr.le]
  exact (le_div_iff₀ hT).2 (by linarith)

/-- At the sink parameters `(1, -1, 3)`, the long-period prediction is strictly
below the growth rate at every positive period. -/
theorem result : ¬ claim := by
  intro h
  have hlim := (h 1 (-1) (by norm_num)).2 3 (by norm_num)
  have hlower : (-1 : ℝ) ≤ (1 + (-1) - 3) / 2 :=
    ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono growth_witness_lower)
  norm_num at hlower

end D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation
