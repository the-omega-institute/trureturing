/- GID: D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap
   generality: G
   mirror-B: D5/B/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact 2x2 Bogoliubov block spectrum, scalar crossing, and quartic energy certificate. -/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exact 2x2 Bogoliubov block spectrum and quartic completing-square certificate

This module formalizes the exact algebraic spectrum, gap comparisons, scalar
level crossing, and critical quartic energy certificate for the explicit `2 × 2`
real symmetric Bogoliubov model blocks `M̃(J, k; κ)`, self-paired scalar branch
`8 (j(j + 1) - 2)`, conformal scalar branch `4 κ - 2`, and quartic functional
`C_4(α, β, q_⊥)` arising from the Hopf-soliton stability model on `S^3` (taken
here as explicit algebraic definitions without deriving the PDE Hessian,
Peter-Weyl decomposition, or mode multiplicities).

Specifically, we prove:
1. Exact quadratic determinant factorization, matrix symmetry/trace/determinant
   and Vieta eigenvalue identities for `bogoliubovLower` and `bogoliubovUpper`
   on the exact reality domain `ℓ ≠ n + 1`, and strict positivity / positive
   definiteness of every block with `n ≥ 3`, `ℓ + 2 ≤ n` for all `κ ≥ 0`.
2. Every paired lower branch (`1 ≤ ℓ`, `ℓ + 2 ≤ n`) strictly exceeds
   `conformalDilationEig κ = 4 κ - 2` (and hence also `min(32, 4 κ - 2)`) for
   every `κ ≥ 0`, while `selfPairedSdiffEig j ≥ 32` for all `j ≥ 2` and the two
   scalar branches cross uniquely at `κ = 17 / 2`.
3. At `κ = 1/2`, `bogoliubovLower 3 1 (1/2) = 30 - 2 √57 > 0`, while
   `bogoliubovLower n ℓ (1/2) ≥ 32` for every `n ≥ 4` and every `ℓ : ℕ`, with
   sharp equality attained at `(4, 0)`.
4. Exact completing-square identity `C_4(α, β, q_⊥) ≥ 13 / 288` for `q_⊥ ≥ 0`
   with unique minimizer `(8/3, 3/2, 0)` and exact benchmark-to-minimum ratios
   `18/13` at `(3, 1, 0)` and `15/13` at `(3, 3/2, 0)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped Matrix

namespace D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap

/-- Quadratic Casimir `J = j (j + 1)` at doubled spin `n = 2 j`. -/
def spinCasimir (n : ℕ) : ℝ :=
  ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1)

/-- Half-trace of the normalized `2 × 2` Bogoliubov block `M̃_ρ(J, k)` at `n = 2 j`, `ℓ = 2 k`. -/
def bogoliubovHalfTrace (n ℓ : ℕ) (κ : ℝ) : ℝ :=
  let J := spinCasimir n
  let k := (ℓ : ℝ) / 2
  (1 + κ) * J - 2 + κ * k ^ 2

/-- Discriminant radicand of `M̃_ρ(J, k)`: `κ^2 (J - k^2)^2 + 4 (1 - κ) k^2`. -/
def bogoliubovRadicand (n ℓ : ℕ) (κ : ℝ) : ℝ :=
  let J := spinCasimir n
  let k := (ℓ : ℝ) / 2
  κ ^ 2 * (J - k ^ 2) ^ 2 + 4 * (1 - κ) * k ^ 2

/-- Normalized `2 × 2` real symmetric Bogoliubov Hessian block `M̃_ρ(J, k)` acting on the
coupled `(j, m) ↔ (j, 2 - m)` Peter-Weyl pair at doubled indices `n = 2 j`, `ℓ = 2 k`. -/
def bogoliubovMatrix (n ℓ : ℕ) (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let J := spinCasimir n
  let k := (ℓ : ℝ) / 2
  let d0 := (1 + κ) * J - 2 + κ * k ^ 2
  let off := -κ * Real.sqrt ((J - k ^ 2) ^ 2 - k ^ 2)
  !![d0 + (κ - 2) * k, off; off, d0 - (κ - 2) * k]

/-- Determinant of the normalized `2 × 2` Bogoliubov block `M̃_ρ(J, k)`. -/
def bogoliubovDet (n ℓ : ℕ) (κ : ℝ) : ℝ :=
  bogoliubovHalfTrace n ℓ κ ^ 2 - bogoliubovRadicand n ℓ κ

/-- Lower paired spectral branch `λ_-(j, m; κ) = 8 (T - √R)` at `n = 2 j`, `ℓ = 2 (m - 1)`
(matching the lower eigenvalue of `8 bogoliubovMatrix n ℓ κ` for `ℓ ≠ n + 1`). -/
def bogoliubovLower (n ℓ : ℕ) (κ : ℝ) : ℝ :=
  8 * (bogoliubovHalfTrace n ℓ κ - Real.sqrt (bogoliubovRadicand n ℓ κ))

/-- Upper paired spectral branch `λ_+(j, m; κ) = 8 (T + √R)`
(matching the upper eigenvalue of `8 bogoliubovMatrix n ℓ κ` for `ℓ ≠ n + 1`). -/
def bogoliubovUpper (n ℓ : ℕ) (κ : ℝ) : ℝ :=
  8 * (bogoliubovHalfTrace n ℓ κ + Real.sqrt (bogoliubovRadicand n ℓ κ))

/-- Self-paired `SDiff(S^2)` eigenvalue `λ_-(j, 1; κ) = 8 (j(j + 1) - 2)` (independent of `κ`). -/
def selfPairedSdiffEig (j : ℕ) : ℝ :=
  8 * ((j : ℝ) * ((j : ℝ) + 1) - 2)

/-- Domain conformal marginal eigenvalue `λ(1/2, +1/2; κ) = 4 κ - 2`. -/
def conformalDilationEig (κ : ℝ) : ℝ :=
  4 * κ - 2

/-- Normalized quartic Lyapunov-Schmidt energy functional at the critical threshold `ρ = √2`,
in units of `16 π^2 t^4`, as a function of the two forced `j = 1` amplitudes `α, β` and the
nonnegative transverse Hessian remainder `q_⊥ = ⟨L_{√2} w_⊥, w_⊥⟩ / (128 π^2)`. -/
def criticalQuarticEnergy (α β qPerp : ℝ) : ℝ :=
  7 / 12 - (1 / 3) * α - (1 / 8) * β + (1 / 16) * α ^ 2 + (1 / 24) * β ^ 2 + qPerp

/-- Exact quadratic determinant factorization in `κ`:
`det M̃_ρ(J, k) = 4 J k^2 κ^2 + 2 J (J - 2 + k^2) κ + (J - 2 - 2 k)(J - 2 + 2 k)`. -/
theorem bogoliubovDet_eq_quadratic (n ℓ : ℕ) (κ : ℝ) :
    let J := spinCasimir n
    let k := (ℓ : ℝ) / 2
    bogoliubovDet n ℓ κ =
      4 * J * k ^ 2 * κ ^ 2 + 2 * J * (J - 2 + k ^ 2) * κ + (J - 2 - 2 * k) * (J - 2 + 2 * k) := by
  unfold bogoliubovDet bogoliubovHalfTrace bogoliubovRadicand
  ring

private lemma offDiag_radicand_nonneg {n ℓ : ℕ} (hℓ : ℓ ≠ n + 1) :
    let J := spinCasimir n
    let k := (ℓ : ℝ) / 2
    0 ≤ (J - k ^ 2) ^ 2 - k ^ 2 := by
  have hid : (spinCasimir n - ((ℓ : ℝ) / 2) ^ 2) ^ 2 - ((ℓ : ℝ) / 2) ^ 2 =
      ((n : ℝ) - (ℓ : ℝ)) * ((n : ℝ) + 2 - (ℓ : ℝ)) *
        ((n : ℝ) + (ℓ : ℝ)) * ((n : ℝ) + (ℓ : ℝ) + 2) / 16 := by
    unfold spinCasimir; ring
  dsimp only
  rw [hid]
  have h01 : 0 ≤ ((n : ℝ) - (ℓ : ℝ)) * ((n : ℝ) + 2 - (ℓ : ℝ)) := by
    rcases lt_or_gt_of_ne hℓ with hlt | hgt
    · have hle : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
      exact mul_nonneg (by linarith) (by linarith)
    · have hge : (n : ℝ) + 2 ≤ (ℓ : ℝ) := by exact_mod_cast hgt
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h2 : 0 ≤ (n : ℝ) + (ℓ : ℝ) := by positivity
  have h3 : 0 ≤ (n : ℝ) + (ℓ : ℝ) + 2 := by positivity
  positivity

private lemma bogoliubovRadicand_nonneg {n ℓ : ℕ} (hℓ : ℓ ≠ n + 1) (κ : ℝ) :
    0 ≤ bogoliubovRadicand n ℓ κ := by
  set J := spinCasimir n
  set k := (ℓ : ℝ) / 2
  have hgap : 0 ≤ (J - k ^ 2) ^ 2 - k ^ 2 := offDiag_radicand_nonneg hℓ
  by_cases hJ0 : J - k ^ 2 = 0
  · have hk2_le : k ^ 2 ≤ 0 := by rw [hJ0] at hgap; linarith
    have hk2_eq : k ^ 2 = 0 := le_antisymm hk2_le (sq_nonneg k)
    unfold bogoliubovRadicand
    dsimp only [J, k] at hJ0 hk2_eq ⊢
    rw [hJ0, hk2_eq]
    norm_num
  · have hmul : (J - k ^ 2) ^ 2 * bogoliubovRadicand n ℓ κ =
        (κ * (J - k ^ 2) ^ 2 - 2 * k ^ 2) ^ 2 + 4 * k ^ 2 * ((J - k ^ 2) ^ 2 - k ^ 2) := by
      unfold bogoliubovRadicand; ring
    have hprod_nn : 0 ≤ (J - k ^ 2) ^ 2 * bogoliubovRadicand n ℓ κ := by
      rw [hmul]; positivity
    exact nonneg_of_mul_nonneg_right hprod_nn (sq_pos_of_ne_zero hJ0)

/-- Exact trace, determinant, and scaled Vieta eigenvalue identities for the `2 × 2` real
symmetric matrix `bogoliubovMatrix n ℓ κ` and its scaled eigenvalues `8 (T ∓ √R)` on the
exact reality domain `ℓ ≠ n + 1`. -/
theorem bogoliubovMatrix_trace_det {n ℓ : ℕ} (hℓ : ℓ ≠ n + 1) (κ : ℝ) :
    (bogoliubovMatrix n ℓ κ).IsSymm ∧
    (bogoliubovMatrix n ℓ κ).trace = 2 * bogoliubovHalfTrace n ℓ κ ∧
    (bogoliubovMatrix n ℓ κ).det = bogoliubovDet n ℓ κ ∧
    bogoliubovLower n ℓ κ + bogoliubovUpper n ℓ κ = 8 * (bogoliubovMatrix n ℓ κ).trace ∧
    bogoliubovLower n ℓ κ * bogoliubovUpper n ℓ κ = 64 * (bogoliubovMatrix n ℓ κ).det := by
  set J := spinCasimir n
  set k := (ℓ : ℝ) / 2
  have hgap : 0 ≤ (J - k ^ 2) ^ 2 - k ^ 2 := offDiag_radicand_nonneg hℓ
  have hsym : (bogoliubovMatrix n ℓ κ).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bogoliubovMatrix]
  have htr : (bogoliubovMatrix n ℓ κ).trace = 2 * bogoliubovHalfTrace n ℓ κ := by
    simp [bogoliubovMatrix, bogoliubovHalfTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  have hdet : (bogoliubovMatrix n ℓ κ).det = bogoliubovDet n ℓ κ := by
    simp only [bogoliubovMatrix, Matrix.det_fin_two_of]
    have hsq : Real.sqrt ((J - k ^ 2) ^ 2 - k ^ 2) ^ 2 = (J - k ^ 2) ^ 2 - k ^ 2 :=
      Real.sq_sqrt hgap
    unfold bogoliubovDet bogoliubovHalfTrace bogoliubovRadicand
    dsimp only [J, k] at hsq ⊢
    linear_combination -(κ ^ 2) * hsq
  have hrad_nn : 0 ≤ bogoliubovRadicand n ℓ κ := bogoliubovRadicand_nonneg hℓ κ
  have hsum :
      bogoliubovLower n ℓ κ + bogoliubovUpper n ℓ κ = 8 * (bogoliubovMatrix n ℓ κ).trace := by
    rw [htr]; unfold bogoliubovLower bogoliubovUpper; ring
  have hprod :
      bogoliubovLower n ℓ κ * bogoliubovUpper n ℓ κ = 64 * (bogoliubovMatrix n ℓ κ).det := by
    rw [hdet]; unfold bogoliubovLower bogoliubovUpper bogoliubovDet
    have hsqR : Real.sqrt (bogoliubovRadicand n ℓ κ) ^ 2 = bogoliubovRadicand n ℓ κ :=
      Real.sq_sqrt hrad_nn
    linear_combination -64 * hsqR
  exact ⟨hsym, htr, hdet, hsum, hprod⟩

/-- Strict positivity of every Bogoliubov eigenvalue with `n ≥ 3` and `ℓ + 2 ≤ n`
for all nonnegative couplings `κ ≥ 0`, together with strict positive definiteness of the
quadratic form `v ↦ vᵀ (8 M̃_ρ) v` on `ℝ^2`. -/
theorem bogoliubovLower_pos {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ_le : ℓ + 2 ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < bogoliubovLower n ℓ κ ∧
    ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < dotProduct v (((8 : ℝ) • bogoliubovMatrix n ℓ κ) *ᵥ v) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hℓ' : (ℓ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hℓ_le
  set J := spinCasimir n
  set k := (ℓ : ℝ) / 2
  have hJ_ge : 15 / 4 ≤ J := by
    have hid : J - 15 / 4 = ((n : ℝ) - 3) * ((n : ℝ) + 5) / 4 := by dsimp [J, spinCasimir]; ring
    have hnn : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) + 5) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hlin_ge : 3 / 4 ≤ J - 2 - 2 * k := by
    have hid : J - 2 - 2 * k - 3 / 4 =
        ((n : ℝ) - 3) * ((n : ℝ) + 1) / 4 + ((n : ℝ) - (ℓ : ℝ) - 2) := by
      dsimp [J, k, spinCasimir]; ring
    have hnn : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) + 1) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hT_pos : 0 < bogoliubovHalfTrace n ℓ κ := by
    unfold bogoliubovHalfTrace
    have h1 : 0 ≤ κ * (J + k ^ 2) := by positivity
    dsimp only [J, k] at hJ_ge h1 ⊢
    linarith
  have hdet_pos : 0 < bogoliubovDet n ℓ κ := by
    rw [bogoliubovDet_eq_quadratic]
    have hk0 : 0 ≤ k := by positivity
    have hterm1 : 0 ≤ 4 * J * k ^ 2 * κ ^ 2 := by positivity
    have hterm2 : 0 ≤ 2 * J * (J - 2 + k ^ 2) * κ := by
      have : 0 ≤ J - 2 + k ^ 2 := by linarith [sq_nonneg k]
      positivity
    have hterm3 : 0 < (J - 2 - 2 * k) * (J - 2 + 2 * k) :=
      mul_pos (by linarith) (by linarith)
    dsimp only [J, k] at hterm1 hterm2 hterm3
    linarith
  have hrad_lt : bogoliubovRadicand n ℓ κ < bogoliubovHalfTrace n ℓ κ ^ 2 := by
    unfold bogoliubovDet at hdet_pos; linarith
  have hsqrt_lt : Real.sqrt (bogoliubovRadicand n ℓ κ) < bogoliubovHalfTrace n ℓ κ := by
    rw [Real.sqrt_lt' hT_pos]
    exact hrad_lt
  have hlow_pos : 0 < bogoliubovLower n ℓ κ := by
    unfold bogoliubovLower; linarith
  refine ⟨hlow_pos, ?_⟩
  intro v hv
  have hM00_pos : 0 < bogoliubovMatrix n ℓ κ 0 0 := by
    unfold bogoliubovMatrix
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    have h1 : 0 ≤ κ * (J + k ^ 2 + k) := by positivity
    dsimp only [J, k] at hlin_ge h1 ⊢
    linarith
  have hMdet : (bogoliubovMatrix n ℓ κ).det = bogoliubovDet n ℓ κ :=
    (bogoliubovMatrix_trace_det (by omega) κ).2.2.1
  have hquad :
      dotProduct v (((8 : ℝ) • bogoliubovMatrix n ℓ κ) *ᵥ v) =
        8 * (bogoliubovMatrix n ℓ κ 0 0 * v 0 ^ 2 +
          2 * bogoliubovMatrix n ℓ κ 0 1 * v 0 * v 1 +
          bogoliubovMatrix n ℓ κ 1 1 * v 1 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      bogoliubovMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [hquad]
  have hdet_eq : bogoliubovMatrix n ℓ κ 0 0 * bogoliubovMatrix n ℓ κ 1 1 -
      bogoliubovMatrix n ℓ κ 0 1 ^ 2 = bogoliubovDet n ℓ κ := by
    have hsym01 : bogoliubovMatrix n ℓ κ 1 0 = bogoliubovMatrix n ℓ κ 0 1 := by
      simp [bogoliubovMatrix]
    rw [← hMdet, Matrix.det_fin_two, hsym01]
    ring
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun i => by fin_cases i <;> assumption)
  have hcs :
      bogoliubovMatrix n ℓ κ 0 0 *
        (bogoliubovMatrix n ℓ κ 0 0 * v 0 ^ 2 +
          2 * bogoliubovMatrix n ℓ κ 0 1 * v 0 * v 1 +
          bogoliubovMatrix n ℓ κ 1 1 * v 1 ^ 2) =
      (bogoliubovMatrix n ℓ κ 0 0 * v 0 + bogoliubovMatrix n ℓ κ 0 1 * v 1) ^ 2 +
        bogoliubovDet n ℓ κ * v 1 ^ 2 := by
    linear_combination (v 1 ^ 2) * hdet_eq
  have hprod_pos :
      0 < bogoliubovMatrix n ℓ κ 0 0 *
        (bogoliubovMatrix n ℓ κ 0 0 * v 0 ^ 2 +
          2 * bogoliubovMatrix n ℓ κ 0 1 * v 0 * v 1 +
          bogoliubovMatrix n ℓ κ 1 1 * v 1 ^ 2) := by
    rw [hcs]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by intro h0; rw [h0, hv1] at hv_sq; norm_num at hv_sq
      have hsq : 0 < (bogoliubovMatrix n ℓ κ 0 0 * v 0) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hM00_pos.ne' hv0)
      rw [hv1]; nlinarith
    · have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      nlinarith [sq_nonneg (bogoliubovMatrix n ℓ κ 0 0 * v 0 + bogoliubovMatrix n ℓ κ 0 1 * v 1)]
  nlinarith

/-- Lower bound on all paired Bogoliubov lower branches (`1 ≤ ℓ`, `ℓ + 2 ≤ n`) for all `κ ≥ 0`:
every paired lower branch strictly exceeds `conformalDilationEig κ = 4 κ - 2`
(and hence also `min(selfPairedSdiffEig 2, conformalDilationEig κ)`). -/
theorem paired_mode_gt_spectral_gap {n ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓ_le : ℓ + 2 ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    conformalDilationEig κ < bogoliubovLower n ℓ κ := by
  have hn : 3 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
  have hℓ' : (ℓ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hℓ_le
  set J := spinCasimir n
  set k := (ℓ : ℝ) / 2
  have hJ_ge : 15 / 4 ≤ J := by dsimp [J, spinCasimir]; nlinarith
  have hk_ge : 1 / 2 ≤ k := by dsimp [k]; linarith
  have hJmk_pos : 0 < J - k ^ 2 := by
    have hid : J - k ^ 2 =
        ((n : ℝ) - (ℓ : ℝ)) * ((n : ℝ) + (ℓ : ℝ)) / 4 + (n : ℝ) / 2 := by
      dsimp [J, k, spinCasimir]; ring
    have hnn : 0 ≤ ((n : ℝ) - (ℓ : ℝ)) * ((n : ℝ) + (ℓ : ℝ)) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hlin_ge : 3 / 4 ≤ J - 2 - 2 * k := by dsimp [J, k, spinCasimir]; nlinarith
  unfold conformalDilationEig bogoliubovLower bogoliubovHalfTrace
  rcases le_total 1 κ with hκ1 | hκ1
  · have hrad_le : bogoliubovRadicand n ℓ κ ≤ (κ * (J - k ^ 2)) ^ 2 := by
      unfold bogoliubovRadicand
      have hneg : 4 * (1 - κ) * k ^ 2 ≤ 0 := by nlinarith
      dsimp only [J, k] at hneg ⊢; nlinarith
    have hsqrt_le : Real.sqrt (bogoliubovRadicand n ℓ κ) ≤ κ * (J - k ^ 2) := by
      calc
        Real.sqrt (bogoliubovRadicand n ℓ κ)
          ≤ Real.sqrt ((κ * (J - k ^ 2)) ^ 2) := Real.sqrt_le_sqrt hrad_le
        _ = κ * (J - k ^ 2) := Real.sqrt_sq (by nlinarith)
    have hkk : 1 / 4 ≤ k ^ 2 := by nlinarith
    dsimp only [J, k] at hJ_ge hsqrt_le hkk ⊢
    nlinarith
  · have hrad_le : bogoliubovRadicand n ℓ κ ≤ (κ * (J - k ^ 2) + 2 * k) ^ 2 := by
      unfold bogoliubovRadicand
      have hk0 : 0 ≤ k := by linarith
      have hcross : 0 ≤ 4 * κ * (J - k ^ 2) * k := by positivity
      have hrem : 4 * (1 - κ) * k ^ 2 ≤ 4 * k ^ 2 := by nlinarith
      dsimp only [J, k] at hcross hrem ⊢; nlinarith
    have hsqrt_le : Real.sqrt (bogoliubovRadicand n ℓ κ) ≤ κ * (J - k ^ 2) + 2 * k := by
      calc
        Real.sqrt (bogoliubovRadicand n ℓ κ)
          ≤ Real.sqrt ((κ * (J - k ^ 2) + 2 * k) ^ 2) := Real.sqrt_le_sqrt hrad_le
        _ = κ * (J - k ^ 2) + 2 * k := Real.sqrt_sq (by nlinarith)
    have hkk : 1 / 4 ≤ k ^ 2 := by nlinarith
    dsimp only [J, k] at hlin_ge hsqrt_le hkk ⊢
    nlinarith

/-- Exact scalar level crossing at `κ = 17 / 2`:
`selfPairedSdiffEig 2 = 32`, `selfPairedSdiffEig j ≥ 32` for every `j ≥ 2`,
and `conformalDilationEig κ = selfPairedSdiffEig 2` if and only if `κ = 17 / 2`. -/
theorem nine_fold_level_crossing (κ : ℝ) :
    selfPairedSdiffEig 2 = 32 ∧
    (∀ j : ℕ, 2 ≤ j → 32 ≤ selfPairedSdiffEig j) ∧
    (conformalDilationEig κ = selfPairedSdiffEig 2 ↔ κ = 17 / 2) := by
  refine ⟨by unfold selfPairedSdiffEig; norm_num, ?_, ?_⟩
  · intro j hj
    have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    unfold selfPairedSdiffEig
    nlinarith
  · unfold conformalDilationEig selfPairedSdiffEig
    norm_num
    constructor <;> intro h <;> linarith

/-- Exact first paired lower-branch eigenvalue at `κ = 1/2` and sharp uniform bound for `n ≥ 4`:
`bogoliubovLower 3 1 (1/2) = 30 - 2 √57 > 0`, while `bogoliubovLower 4 0 (1/2) = 32` is the
exact minimum of `bogoliubovLower n ℓ (1/2)` over all `n ≥ 4` and all `ℓ : ℕ`
(in particular `30 - 2 √57 < 32 ≤ bogoliubovLower n ℓ (1/2)`). -/
theorem threshold_first_positive_eigenvalue :
    bogoliubovLower 3 1 (1 / 2) = 30 - 2 * Real.sqrt 57 ∧
    0 < 30 - 2 * Real.sqrt 57 ∧
    bogoliubovLower 4 0 (1 / 2) = 32 ∧
    ∀ {n ℓ : ℕ}, 4 ≤ n → 32 ≤ bogoliubovLower n ℓ (1 / 2) := by
  have hval : bogoliubovLower 3 1 (1 / 2) = 30 - 2 * Real.sqrt 57 := by
    unfold bogoliubovLower bogoliubovHalfTrace bogoliubovRadicand spinCasimir
    have hrad : (1 / 2 : ℝ) ^ 2 * (((3 : ℝ) / 2 * ((3 : ℝ) / 2 + 1) - ((1 : ℝ) / 2) ^ 2) ^ 2) +
        4 * (1 - 1 / 2) * ((1 : ℝ) / 2) ^ 2 = 57 / 16 := by norm_num
    have hsqrt : Real.sqrt (57 / 16 : ℝ) = Real.sqrt 57 / 4 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 57)]
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h16]
    have hT : (1 + (1 / 2 : ℝ)) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2 + 1)) - 2 +
        (1 / 2 : ℝ) * ((1 : ℝ) / 2) ^ 2 = 15 / 4 := by norm_num
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hT, hrad, hsqrt]
    ring
  have hpos : 0 < 30 - 2 * Real.sqrt 57 := by
    have hlt : Real.sqrt 57 < 15 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h40 : bogoliubovLower 4 0 (1 / 2) = 32 := by
    unfold bogoliubovLower bogoliubovHalfTrace bogoliubovRadicand spinCasimir
    have hrad : (1 / 2 : ℝ) ^ 2 * (((4 : ℝ) / 2 * ((4 : ℝ) / 2 + 1) - ((0 : ℝ) / 2) ^ 2) ^ 2) +
        4 * (1 - 1 / 2) * ((0 : ℝ) / 2) ^ 2 = 9 := by norm_num
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hT : (1 + (1 / 2 : ℝ)) * (((4 : ℝ) / 2) * ((4 : ℝ) / 2 + 1)) - 2 +
        (1 / 2 : ℝ) * ((0 : ℝ) / 2) ^ 2 = 7 := by norm_num
    simp only [Nat.cast_ofNat, Nat.cast_zero]
    rw [hT, hrad, h9]
    norm_num
  refine ⟨hval, hpos, h40, ?_⟩
  intro n ℓ hn
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set J := spinCasimir n
  set k := (ℓ : ℝ) / 2
  have hJ_ge : 6 ≤ J := by
    have hid : J - 6 = ((n : ℝ) - 4) * ((n : ℝ) + 6) / 4 := by dsimp [J, spinCasimir]; ring
    have hnn : 0 ≤ ((n : ℝ) - 4) * ((n : ℝ) + 6) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hT4_nn : 0 ≤ bogoliubovHalfTrace n ℓ (1 / 2) - 4 := by
    unfold bogoliubovHalfTrace
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    dsimp only [J, k] at hJ_ge hk2 ⊢
    linarith
  have hdiff : bogoliubovRadicand n ℓ (1 / 2) ≤ (bogoliubovHalfTrace n ℓ (1 / 2) - 4) ^ 2 := by
    have hid : (bogoliubovHalfTrace n ℓ (1 / 2) - 4) ^ 2 - bogoliubovRadicand n ℓ (1 / 2) =
        2 * (J - 6) * (J - 3) + 2 * (J - 4) * k ^ 2 := by
      unfold bogoliubovHalfTrace bogoliubovRadicand; ring
    have hp1 : 0 ≤ 2 * (J - 6) * (J - 3) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hp2 : 0 ≤ 2 * (J - 4) * k ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg k)
    linarith
  have hsqrt_le : Real.sqrt (bogoliubovRadicand n ℓ (1 / 2)) ≤
      bogoliubovHalfTrace n ℓ (1 / 2) - 4 :=
    Real.sqrt_le_iff.mpr ⟨hT4_nn, hdiff⟩
  unfold bogoliubovLower
  linarith

/-- Exact quartic completing-square Lyapunov-Schmidt certificate at the critical threshold `ρ = √2`:
`C_4(α, β, q_⊥) = 13/288 + (1/16)(α - 8/3)^2 + (1/24)(β - 3/2)^2 + q_⊥`,
establishing the strict minimum `13/288` with unique minimizer `(8/3, 3/2, 0)` and exact
enhancement ratios `18/13` over Ward's conformal map `(3, 1, 0)` and `15/13` over the
optimized target-boost family `(3, 3/2, 0)`. -/
theorem hopf_quartic_completing_square_certificate (α β qPerp : ℝ) :
    criticalQuarticEnergy α β qPerp =
      13 / 288 + (1 / 16) * (α - 8 / 3) ^ 2 + (1 / 24) * (β - 3 / 2) ^ 2 + qPerp ∧
    (0 ≤ qPerp → 13 / 288 ≤ criticalQuarticEnergy α β qPerp) ∧
    (0 ≤ qPerp → (criticalQuarticEnergy α β qPerp = 13 / 288 ↔ α = 8 / 3 ∧ β = 3 / 2 ∧ qPerp = 0)) ∧
    criticalQuarticEnergy 3 1 0 / criticalQuarticEnergy (8 / 3) (3 / 2) 0 = 18 / 13 ∧
    criticalQuarticEnergy 3 (3 / 2) 0 / criticalQuarticEnergy (8 / 3) (3 / 2) 0 = 15 / 13 := by
  have hid : criticalQuarticEnergy α β qPerp =
      13 / 288 + (1 / 16) * (α - 8 / 3) ^ 2 + (1 / 24) * (β - 3 / 2) ^ 2 + qPerp := by
    unfold criticalQuarticEnergy; ring
  refine ⟨hid, ?_, ?_, ?_, ?_⟩
  · intro hq
    rw [hid]
    have h1 : 0 ≤ (1 / 16 : ℝ) * (α - 8 / 3) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 24 : ℝ) * (β - 3 / 2) ^ 2 := by positivity
    linarith
  · intro hq
    rw [hid]
    constructor
    · intro heq
      have h1 : 0 ≤ (α - 8 / 3) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (β - 3 / 2) ^ 2 := sq_nonneg _
      have ha : α - 8 / 3 = 0 := by nlinarith
      have hb : β - 3 / 2 = 0 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩; ring
  · unfold criticalQuarticEnergy; norm_num
  · unfold criticalQuarticEnergy; norm_num

example : 0 < bogoliubovLower 3 1 1 :=
  (bogoliubovLower_pos (n := 3) (ℓ := 1) le_rfl le_rfl (κ := 1) zero_le_one).1

example : conformalDilationEig 0 < bogoliubovLower 3 1 0 :=
  paired_mode_gt_spectral_gap (n := 3) (ℓ := 1) le_rfl le_rfl (κ := 0) le_rfl

end D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
