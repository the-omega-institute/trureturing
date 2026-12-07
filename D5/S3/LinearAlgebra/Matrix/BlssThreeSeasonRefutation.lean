/- GID: D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim; result=D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result; claim=D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim
   digest: Exact growth limits for the unidirectional three-season system. -/

/- admission_basis: escape-witness
   correctedLimits uses the exact radius of the literal seasonal product and
   the three regimes of its transfer coefficient. Theorem 15 of
   arXiv:2407.07553v2 already implies the strict counterexample.
   The distinction supplied here is the pair of exact limits in correctedLimits. -/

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


private theorem growth_bounds {a b m h : ℝ} (hab : b ≤ a) (hm : 0 < m) (hh : 0 < h) :
    let d := a - b - m
    let v := transfer m d h
    b ≤ growth a b m (3 * h) ∧
    b + Real.log v / (2 * h) ≤ growth a b m (3 * h) ∧
    growth a b m (3 * h) ≤ b + Real.log (v + Real.exp (d * h)) / (2 * h) := by
  have hh' : 3 * h / 3 = h := by ring
  obtain ⟨y, hy, hl, hu, hg⟩ := growth_eq_log_companion hab hm (by positivity : 0 < 3 * h)
  rw [hh'] at hl hu hg
  rw [hg]
  have hv := (transfer_pos_and_sum m (a - b - m) h hm hh (by linarith)).1
  have hysq : 1 ≤ y ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y + 1 by linarith)]
  have hypos : 0 < y ^ 2 := zero_lt_one.trans_le hysq
  exact ⟨le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hysq) (by positivity)),
    add_le_add_right (div_le_div_of_nonneg_right (Real.log_le_log hv hl) (show 0 ≤ 2 * h by positivity)) _,
    add_le_add_right (div_le_div_of_nonneg_right (Real.log_le_log hypos hu) (show 0 ≤ 2 * h by positivity)) _⟩

private theorem log_div_atTop {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun h => Real.log (f h) / (2 * h)) atTop (𝓝 0) := by
  have hl : Tendsto (fun h => Real.log (f h)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hf
  have hi : Tendsto (fun h : ℝ => (2 * h)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  simpa [div_eq_mul_inv] using hl.mul hi

private theorem log_exp_scaled_limit {f : ℝ → ℝ} {L d : ℝ} (hL : 0 < L)
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun h => Real.log (Real.exp (d * h) * f h) / (2 * h)) atTop (𝓝 (d / 2)) := by
  have ht := (tendsto_const_nhds (x := d / 2)).add (log_div_atTop hL hf)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hf.eventually (lt_mem_nhds hL)] with h hh hfh
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hfh), Real.log_exp]
  field_simp

private theorem transfer_neg_atTop {m d : ℝ} (hd : d < 0) :
    Tendsto (fun h => transfer m d h + Real.exp (d * h)) atTop (𝓝 (m / (-d))) := by
  have he : Tendsto (fun h : ℝ => Real.exp (d * h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hd)
  have hv := ((he.const_sub 1).const_mul (m / (-d))).add he
  simp only [sub_zero, mul_one, add_zero] at hv
  refine hv.congr fun h => ?_
  simp only [transfer, ite_eq_right hd.ne, div_neg]
  ring

private theorem long_period_at_thirds {a b m : ℝ} (hab : b ≤ a) (hm : 0 < m) :
    Tendsto (fun h => growth a b m (3 * h)) atTop (𝓝 (max b ((a + b - m) / 2))) := by
  let d := a - b - m
  have hmax : max b ((a + b - m) / 2) = max b (b + d / 2) := by
    congr 1
    dsimp [d]
    ring
  rw [hmax]
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [max_eq_left (by linarith)]
    have ht := (log_div_atTop (div_pos hm (neg_pos.mpr hd)) (transfer_neg_atTop (m := m) hd)).const_add b
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun h hh => (growth_bounds hab hm hh).1
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun h hh => (growth_bounds hab hm hh).2.2
  · rw [hd]
    simp only [zero_div, add_zero, max_self]
    have hat : Tendsto (fun h : ℝ => m * h + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_id.const_mul_atTop hm)
    have hcoef : 2 / m ≠ 0 := by positivity
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop (2 / m) (-(2 / m)) 1 hcoef).comp hat
    have hlog : Tendsto (fun h : ℝ => Real.log (m * h + 1) / (2 * h)) atTop (𝓝 0) := by
      refine ht.congr fun h => ?_
      simp only [Function.comp_apply, pow_one]
      congr 1
      field_simp
      ring
    have hu := hlog.const_add b
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun h hh => (growth_bounds hab hm hh).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      have hbound := (growth_bounds hab hm hh).2.2
      change growth a b m (3 * h) ≤
        b + Real.log (transfer m d h + Real.exp (d * h)) / (2 * h) at hbound
      simpa [hd, transfer] using hbound
  · rw [max_eq_right (by linarith)]
    have he : Tendsto (fun h : ℝ => Real.exp (-(d * h))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
    let f : ℝ → ℝ := fun h => m / d * (1 - Real.exp (-(d * h)))
    have hf : Tendsto f atTop (𝓝 (m / d)) := by
      simpa [f] using (he.const_sub 1).const_mul (m / d)
    have huv : Tendsto (fun h => f h + 1) atTop (𝓝 (m / d + 1)) := hf.add tendsto_const_nhds
    have hfactor (h : ℝ) : Real.exp (d * h) * f h = transfer m d h := by
      simp only [f, transfer, ite_eq_right hd.ne']
      have hp : Real.exp (d * h) * Real.exp (-(d * h)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -(m / d) * hp
    have hlo := (log_exp_scaled_limit (d := d) (div_pos hm hd) hf).const_add b
    have hhi := (log_exp_scaled_limit (d := d) (show 0 < m / d + 1 by positivity) huv).const_add b
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      simp only [hfactor]
      exact (growth_bounds hab hm hh).2.1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      simp only [mul_add, hfactor, mul_one]
      exact (growth_bounds hab hm hh).2.2

private theorem high_migration_at_thirds {a b h : ℝ} (hab : b ≤ a) (hh : 0 < h) :
    Tendsto (fun m => growth a b m (3 * h)) atTop (𝓝 b) := by
  let c := a - b
  have hd : Tendsto (fun m : ℝ => m - c) atTop atTop :=
    tendsto_atTop_add_const_right _ (-c) tendsto_id
  have he : Tendsto (fun m : ℝ => Real.exp ((c - m) * h)) atTop (𝓝 0) := by
    have he' := Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg (neg_lt_zero.mpr hh))
    exact he'.congr fun m => congrArg Real.exp (by ring)
  have hratio : Tendsto (fun m : ℝ => m / (m - c)) atTop (𝓝 1) := by
    have hi := (tendsto_inv_atTop_zero.comp hd).const_mul c
    simp only [mul_zero] at hi
    have hi' := hi.const_add 1
    simp only [add_zero] at hi'
    refine hi'.congr' ?_
    filter_upwards [eventually_gt_atTop c] with m hm
    dsimp
    field_simp [ne_of_gt (sub_pos.mpr hm)]
    ring
  have hv := (hratio.mul (he.const_sub 1)).add he
  simp only [sub_zero, mul_one, add_zero] at hv
  have hve : Tendsto (fun m => transfer m (c - m) h + Real.exp ((c - m) * h)) atTop (𝓝 1) := by
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop c] with m hm
    have hd' : c - m ≠ 0 := (sub_neg.mpr hm).ne
    rw [transfer, ite_eq_right hd']
    rw [show c - m = -(m - c) by ring, div_neg]
    ring
  have hu := (((Real.continuousAt_log one_ne_zero).tendsto.comp hve).div_const (2 * h)).const_add b
  simp only [Real.log_one, zero_div, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun m hm => (growth_bounds hab hm hh).1
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun m hm => (growth_bounds hab hm hh).2.2

/-- The high-migration limit and the corrected long-period limit for system (39). -/
theorem correctedLimits : ∀ a b : ℝ, b ≤ a →
    (∀ T : ℝ, 0 < T → Tendsto (fun m => growth a b m T) atTop (𝓝 b)) ∧
    (∀ m : ℝ, 0 < m → Tendsto (growth a b m) atTop (𝓝 (max b ((a + b - m) / 2)))) := by
  intro a b hab
  constructor
  · intro T hT
    have h := high_migration_at_thirds hab (show 0 < T / 3 by positivity)
    convert h using 1
    ext m
    congr 1
    ring
  · intro m hm
    have hd : Tendsto (fun T : ℝ => T / 3) atTop atTop := by
      simpa [div_eq_mul_inv, mul_comm] using
        (tendsto_id.const_mul_atTop (show 0 < (3 : ℝ)⁻¹ by positivity))
    exact ((long_period_at_thirds hab hm).comp hd).congr fun T => by
      dsimp
      congr 1
      ring

/-- The corrected long-period limit at the sink parameters is `-1`, whereas
Conjecture 2 predicts `-3/2`. -/
theorem result : ¬ claim := by
  intro conjecture
  have hb : (-1 : ℝ) ≤ 1 := by norm_num
  have hm : (0 : ℝ) < 3 := by norm_num
  have actual := (correctedLimits 1 (-1) hb).2 3 hm
  have predicted := (conjecture 1 (-1) hb).2 3 hm
  have equal := tendsto_nhds_unique actual predicted
  norm_num at equal

end D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation
