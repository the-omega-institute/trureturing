/- GID: D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact cubic moment range at fixed transfer spectrum with uniform ternary marginals. -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Rényi moments at fixed ternary transfer spectrum

For three outcomes on each side, write the joint mass as `P = (1 + F) / 9`
entrywise. Uniform marginals correspond to zero row and column sums of `F`.
For diagonal states relative to the uniform product state, the raw sandwiched
moment of order `k` is the uniform average of `(1 + F i j)^k`.

The order-two data are the two nonconstant singular values of the normalized
transfer matrix `(1 + F) / 3`. The Gram characteristic polynomial records
their squares with multiplicity. This finite problem is motivated by Jia,
Eq. (14) and Discussion, <https://arxiv.org/html/2611.34922v1#p22.1>.
The continuum identity discussed there remains open.
-/

set_option autoImplicit false

noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer

abbrev TernaryMatrix := Matrix (Fin 3) (Fin 3) ℝ

/-- Centering in each marginal. -/
def Centered (F : TernaryMatrix) : Prop :=
  (∀ i, ∑ j, F i j = 0) ∧ ∀ j, ∑ i, F i j = 0

/-- Entrywise likelihood shift relative to the uniform product law. -/
def center (P : TernaryMatrix) : TernaryMatrix :=
  Matrix.of fun i j => 9 * P i j - 1

/-- Joint masses obtained from the centered likelihood matrix. -/
def jointMass (F : TernaryMatrix) : TernaryMatrix :=
  Matrix.of fun i j => (1 + F i j) / 9

/-- Nonnegative joint masses with both marginals uniform on three outcomes. -/
def UniformJoint (P : TernaryMatrix) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧
    (∀ i, ∑ j, P i j = 1 / 3) ∧ ∀ j, ∑ i, P i j = 1 / 3

/-- Raw moment relative to the uniform product law. -/
def moment (k : ℕ) (F : TernaryMatrix) : ℝ :=
  (∑ i, ∑ j, (1 + F i j) ^ k) / 9

/-- Transfer matrix with the marginal weights absorbed. -/
def transfer (F : TernaryMatrix) : TernaryMatrix :=
  Matrix.of fun i j => (1 + F i j) / 3

/-- Characteristic polynomial of the transfer Gram matrix. -/
def gramCharpoly (F : TernaryMatrix) : ℝ[X] :=
  ((transfer F).transpose * transfer F).charpoly

/-- Gram spectrum with eigenvalues `1, A, B`, including multiplicities. -/
def gramSpectrum (A B : ℝ) : ℝ[X] :=
  (X - C 1) * ((X - C A) * (X - C B))

/-- Sharp cubic range when the nonconstant singular values are `u` and `v`. -/
def cubicInterval (u v : ℝ) : Set ℝ :=
  Set.Icc (1 + 3 * (u ^ 2 + v ^ 2) - u * (u ^ 2 + 3 * v ^ 2) / 2)
    (1 + 3 * (u ^ 2 + v ^ 2) + u * (u ^ 2 + 3 * v ^ 2) / 2)

private theorem center_jointMass (F : TernaryMatrix) : center (jointMass F) = F := by
  apply Matrix.ext
  intro i j
  simp only [center, jointMass, Matrix.of_apply]
  ring

private theorem centered_center {P : TernaryMatrix} (hP : UniformJoint P) :
    Centered (center P) := by
  constructor
  · intro i
    have hi := hP.2.1 i
    simp only [center, Matrix.of_apply, Fin.sum_univ_three] at hi ⊢
    linarith only [hi]
  · intro j
    have hj := hP.2.2 j
    simp only [center, Matrix.of_apply, Fin.sum_univ_three] at hj ⊢
    linarith only [hj]

private theorem uniformJoint_jointMass {F : TernaryMatrix} (hF : Centered F)
    (h : ∀ i j, 0 ≤ 1 + F i j) : UniformJoint (jointMass F) := by
  refine ⟨fun i j => div_nonneg (h i j) (by norm_num), ?_, ?_⟩
  · intro i
    have hi := hF.1 i
    simp only [jointMass, Matrix.of_apply, Fin.sum_univ_three] at hi ⊢
    linarith only [hi]
  · intro j
    have hj := hF.2 j
    simp only [jointMass, Matrix.of_apply, Fin.sum_univ_three] at hj ⊢
    linarith only [hj]

/-- Entry `(i,j)` is `f(i-j) + g(i+j)` with indices modulo three.
Both waves have the form `(2a, -a+b, -a-b)`. -/
private def modeMatrix (a b c d : ℝ) : TernaryMatrix :=
  let f₀ := 2 * a
  let f₁ := -a + b
  let f₂ := -a - b
  let g₀ := 2 * c
  let g₁ := -c + d
  let g₂ := -c - d
  !![f₀ + g₀, f₂ + g₁, f₁ + g₂;
     f₁ + g₁, f₀ + g₂, f₂ + g₀;
     f₂ + g₂, f₁ + g₀, f₀ + g₁]

private theorem mode_centered (a b c d : ℝ) : Centered (modeMatrix a b c d) := by
  constructor
  · intro i
    fin_cases i <;>
      simp [modeMatrix, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.reduceFinMk] <;> ring
  · intro j
    fin_cases j <;>
      simp [modeMatrix, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.reduceFinMk] <;> ring

private theorem exists_modes (F : TernaryMatrix) (hF : Centered F) :
    ∃ a b c d : ℝ, F = modeMatrix a b c d := by
  let x := F 0 0
  let y := F 0 1
  let z := F 1 0
  let k := F 1 1
  let a := (2 * k + 2 * x + y + z) / 6
  let b := (-k - x - 2 * y + z) / 3 + a
  let c := (-2 * k + x - y - z) / 6
  let d := (k + x + 2 * y + 2 * z) / 3 + c
  have hr₀ := hF.1 0
  have hr₁ := hF.1 1
  have hr₂ := hF.1 2
  have hc₀ := hF.2 0
  have hc₁ := hF.2 1
  simp only [Fin.sum_univ_three] at hr₀ hr₁ hr₂ hc₀ hc₁
  refine ⟨a, b, c, d, Matrix.ext ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [modeMatrix, a, b, c, d, x, y, z, k, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.reduceFinMk] <;>
    linarith only [hr₀, hr₁, hr₂, hc₀, hc₁]

private def energy (a b : ℝ) : ℝ := a ^ 2 + b ^ 2 / 3

private def cubic (a b : ℝ) : ℝ := a * (a ^ 2 - b ^ 2)

private theorem mode_moment_two (a b c d : ℝ) :
    moment 2 (modeMatrix a b c d) = 1 + 2 * (energy a b + energy c d) := by
  simp [moment, modeMatrix, energy, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem mode_moment_three (a b c d : ℝ) :
    moment 3 (modeMatrix a b c d) =
      1 + 6 * (energy a b + energy c d) + 2 * (cubic a b + cubic c d) := by
  simp [moment, modeMatrix, energy, cubic, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem cubic_bounds {a b r : ℝ} (hr₀ : 0 ≤ r) (hr : r ^ 2 = energy a b) :
    -(r ^ 3) ≤ cubic a b ∧ cubic a b ≤ r ^ 3 := by
  have hdiff : (r ^ 3) ^ 2 - (cubic a b) ^ 2 =
      b ^ 2 * (9 * a ^ 2 - b ^ 2) ^ 2 / 27 := by
    rw [show (r ^ 3) ^ 2 = (r ^ 2) ^ 3 by ring, hr]
    unfold energy cubic
    ring
  have hsq : (cubic a b) ^ 2 ≤ (r ^ 3) ^ 2 := by
    apply sub_nonneg.mp
    rw [hdiff]
    positivity
  exact abs_le_of_sq_le_sq' hsq (pow_nonneg hr₀ 3)

private theorem wave_lower {a b r : ℝ} (hr₀ : 0 ≤ r) (hr : r ^ 2 = energy a b) :
    -(2 * r) ≤ 2 * a ∧ -(2 * r) ≤ -a + b ∧ -(2 * r) ≤ -a - b := by
  have hnonneg : 0 ≤ 2 * r := by positivity
  have henergy : r ^ 2 = a ^ 2 + b ^ 2 / 3 := hr
  have h₀ : (2 * a) ^ 2 ≤ (2 * r) ^ 2 := by
    nlinarith only [henergy, sq_nonneg b]
  have h₁ : (-a + b) ^ 2 ≤ (2 * r) ^ 2 := by
    nlinarith only [henergy, sq_nonneg (3 * a + b)]
  have h₂ : (-a - b) ^ 2 ≤ (2 * r) ^ 2 := by
    nlinarith only [henergy, sq_nonneg (3 * a - b)]
  exact ⟨(abs_le_of_sq_le_sq' h₀ hnonneg).1, (abs_le_of_sq_le_sq' h₁ hnonneg).1,
    (abs_le_of_sq_le_sq' h₂ hnonneg).1⟩

set_option maxHeartbeats 1000000 in
private theorem mode_gram_eval (a b c d t : ℝ) :
    (gramCharpoly (modeMatrix a b c d)).eval t =
      (t - 1) * (t ^ 2 - 2 * (energy a b + energy c d) * t +
        (energy a b - energy c d) ^ 2) := by
  rw [gramCharpoly, Matrix.eval_charpoly, Matrix.det_fin_three]
  norm_num [transfer, modeMatrix, energy, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Fin.reduceEq, Fin.reduceFinMk] <;> ring

private theorem mode_gram (a b c d r s : ℝ)
    (hr : r ^ 2 = energy a b) (hs : s ^ 2 = energy c d) :
    gramCharpoly (modeMatrix a b c d) = gramSpectrum ((r + s) ^ 2) ((r - s) ^ 2) := by
  apply Polynomial.funext
  intro t
  rw [mode_gram_eval, ← hr, ← hs]
  simp only [gramSpectrum, eval_mul, eval_sub, eval_X, eval_C]
  ring

private theorem ordered_spectral_roots {A B U V : ℝ} (hBA : B ≤ A) (hVU : V ≤ U)
    (h : gramSpectrum A B = gramSpectrum U V) : A = U ∧ B = V := by
  have hquad : (X - C A) * (X - C B) = (X - C U) * (X - C V) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℝ)) h
  have hA := congrArg (Polynomial.eval A) hquad
  have hU := congrArg (Polynomial.eval U) hquad
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hA hU
  have hAU : A ≤ U := by
    rcases mul_eq_zero.mp hA.symm with hab | hab
    · exact (sub_eq_zero.mp hab).le
    · exact (sub_eq_zero.mp hab).le.trans hVU
  have hUA : U ≤ A := by
    rcases mul_eq_zero.mp hU with hab | hab
    · exact (sub_eq_zero.mp hab).le
    · exact (sub_eq_zero.mp hab).le.trans hBA
  have heq := le_antisymm hAU hUA
  rw [← heq] at hquad
  have hlin : X - C B = X - C V :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero A) hquad
  have hB := congrArg (Polynomial.eval B) hlin
  simp only [eval_sub, eval_X, eval_C, sub_self] at hB
  exact ⟨heq, sub_eq_zero.mp hB.symm⟩

/-- For every centered matrix with the indicated Gram spectrum, the quadratic
moment is fixed and the signed displacement of the cubic moment has a two-sided bound. -/
theorem moments_of_spectrum {F : TernaryMatrix} {u v : ℝ} (hF : Centered F)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hspec : gramCharpoly F = gramSpectrum (u ^ 2) (v ^ 2)) :
    moment 2 F = 1 + u ^ 2 + v ^ 2 ∧ moment 3 F ∈ cubicInterval u v := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_modes F hF
  let r := Real.sqrt (energy a b)
  let s := Real.sqrt (energy c d)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hr : r ^ 2 = energy a b := Real.sq_sqrt (by unfold energy; positivity)
  have hs : s ^ 2 = energy c d := Real.sq_sqrt (by unfold energy; positivity)
  have hmodeOrder : (r - s) ^ 2 ≤ (r + s) ^ 2 := by
    apply sq_le_sq'
    · linarith only [hr₀]
    · linarith only [hs₀]
  have hu := hv.trans hvu
  have hroots := ordered_spectral_roots hmodeOrder ((sq_le_sq₀ hv hu).mpr hvu)
    ((mode_gram a b c d r s hr hs).symm.trans hspec)
  have hsum : r + s = u :=
    le_antisymm (le_of_sq_le_sq hroots.1.le hu)
      (le_of_sq_le_sq hroots.1.ge (add_nonneg hr₀ hs₀))
  have henergy : r ^ 2 + s ^ 2 = (u ^ 2 + v ^ 2) / 2 := by
    nlinarith only [hroots.1, hroots.2]
  have hradius : 2 * (r ^ 3 + s ^ 3) = u * (u ^ 2 + 3 * v ^ 2) / 2 := by
    calc
      _ = (r + s) * ((r + s) ^ 2 + 3 * (r - s) ^ 2) / 2 := by ring
      _ = _ := by rw [hsum, hroots.2]
  obtain ⟨ha₁, ha₂⟩ := cubic_bounds hr₀ hr
  obtain ⟨hc₁, hc₂⟩ := cubic_bounds hs₀ hs
  constructor
  · rw [mode_moment_two, ← hr, ← hs, henergy]
    ring
  · rw [cubicInterval, mode_moment_three, ← hr, ← hs, henergy, ← hradius]
    exact ⟨by linarith only [ha₁, hc₁], by linarith only [ha₂, hc₂]⟩

/-- The cubic decrease of one mode of radius `r` when its minimum moves
from `-r` to `-(r+h)`. -/
def cubicDecrease (r h : ℝ) : ℝ :=
  3 * r * h ^ 2 + h ^ 3

/-- The sharp cubic range for nonnegative uniform ternary joint laws.
The lower endpoint spends the available increment first on the larger mode.
For ordered physical singular values, the budget is `u` up to `u = 1/2`
and `1 - u` thereafter. -/
def fullCubicInterval (u v : ℝ) : Set ℝ :=
  let r := (u + v) / 2
  let s := (u - v) / 2
  let L := min u (1 - u)
  let h := min r L
  let k := L - h
  let upper := 1 + 3 * (u ^ 2 + v ^ 2) + u * (u ^ 2 + 3 * v ^ 2) / 2
  Set.Icc (upper - (cubicDecrease r h + cubicDecrease s k)) upper

private def waveDepth (a b : ℝ) : ℝ :=
  -min (2 * a) (min (-a + b) (-a - b))

private theorem waveDepth_entries (a b : ℝ) :
    -waveDepth a b ≤ 2 * a ∧ -waveDepth a b ≤ -a + b ∧
      -waveDepth a b ≤ -a - b ∧
      (-waveDepth a b = 2 * a ∨ -waveDepth a b = -a + b ∨ -waveDepth a b = -a - b) := by
  unfold waveDepth
  rw [neg_neg]
  refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  rcases min_choice (2 * a) (min (-a + b) (-a - b)) with h | h
  · exact Or.inl h
  · rw [h]
    exact Or.inr (min_choice _ _)

private theorem waveDepth_spec {a b r : ℝ} (hr₀ : 0 ≤ r) (hr : r ^ 2 = energy a b) :
    waveDepth a b ∈ Set.Icc r (2 * r) ∧
      2 * cubic a b = 3 * r ^ 2 * waveDepth a b - waveDepth a b ^ 3 := by
  let t := waveDepth a b
  obtain ⟨hx, hy, hz, hmin⟩ := waveDepth_entries a b
  change -t ≤ 2 * a at hx
  change -t ≤ -a + b at hy
  change -t ≤ -a - b at hz
  change -t = 2 * a ∨ -t = -a + b ∨ -t = -a - b at hmin
  change t ∈ Set.Icc r (2 * r) ∧ 2 * cubic a b = 3 * r ^ 2 * t - t ^ 3
  have ht₀ : 0 ≤ t := by linarith only [hx, hy, hz]
  have hxy := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have hxz := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)
  have hyz := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)
  have he : r ^ 2 = a ^ 2 + b ^ 2 / 3 := hr
  have hrt : r ≤ t := le_of_sq_le_sq (by nlinarith only [he, hxy, hxz, hyz]) ht₀
  obtain ⟨hlx, hly, hlz⟩ := wave_lower hr₀ hr
  have htr : t ≤ 2 * r := by
    rcases hmin with h | h | h
    · linarith only [h, hlx]
    · linarith only [h, hly]
    · linarith only [h, hlz]
  have hzero : (-t - 2 * a) * (-t - (-a + b)) * (-t - (-a - b)) = 0 := by
    rcases hmin with h | h | h <;> rw [h] <;> simp
  refine ⟨⟨hrt, htr⟩, ?_⟩
  have hpoly : (-t - 2 * a) * (-t - (-a + b)) * (-t - (-a - b)) =
      3 * energy a b * t - t ^ 3 - 2 * cubic a b := by
    unfold energy cubic
    ring
  rw [← hr, hzero] at hpoly
  nlinarith only [hpoly]

private theorem mode_nonneg_iff (a b c d m : ℝ) :
    (∀ i j, 0 ≤ m + modeMatrix a b c d i j) ↔
      waveDepth a b + waveDepth c d ≤ m := by
  obtain ⟨hf₀, hf₁, hf₂, hf⟩ := waveDepth_entries a b
  obtain ⟨hg₀, hg₁, hg₂, hg⟩ := waveDepth_entries c d
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    have h02 := h 0 2
    have h10 := h 1 0
    have h11 := h 1 1
    have h12 := h 1 2
    have h20 := h 2 0
    have h21 := h 2 1
    have h22 := h 2 2
    simp [modeMatrix, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Fin.reduceFinMk] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    rcases hf with hf | hf | hf <;> rcases hg with hg | hg | hg <;>
      linarith only [hf, hg, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · intro h i j
    fin_cases i <;> fin_cases j <;>
      simp [modeMatrix, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Fin.reduceFinMk] <;>
      linarith only [h, hf₀, hf₁, hf₂, hg₀, hg₁, hg₂]

private theorem mode_moment_decrease {a b c d r s : ℝ}
    (hr₀ : 0 ≤ r) (hs₀ : 0 ≤ s) (hr : r ^ 2 = energy a b) (hs : s ^ 2 = energy c d) :
    moment 3 (modeMatrix a b c d) =
      1 + 6 * (r ^ 2 + s ^ 2) + 2 * (r ^ 3 + s ^ 3) -
        (cubicDecrease r (waveDepth a b - r) + cubicDecrease s (waveDepth c d - s)) := by
  rw [mode_moment_three, ← hr, ← hs]
  unfold cubicDecrease
  nlinarith only [(waveDepth_spec hr₀ hr).2, (waveDepth_spec hs₀ hs).2]

private theorem wave_at_depth {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Set.Icc r (2 * r)) :
    let b := Real.sqrt (12 * r ^ 2 - 3 * t ^ 2) / 2
    energy (-t / 2) b = r ^ 2 ∧ waveDepth (-t / 2) b = t := by
  dsimp only
  have ht₀ := hr.trans ht.1
  have hupper := (sq_le_sq₀ ht₀ (by positivity : 0 ≤ 2 * r)).mpr ht.2
  have hlower := (sq_le_sq₀ hr ht₀).mpr ht.1
  let z := Real.sqrt (12 * r ^ 2 - 3 * t ^ 2)
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hz : z ^ 2 = 12 * r ^ 2 - 3 * t ^ 2 := Real.sq_sqrt (by nlinarith only [hupper])
  have hzt : z ≤ 3 * t :=
    le_of_sq_le_sq (by nlinarith only [hz, hlower]) (by positivity)
  change energy (-t / 2) (z / 2) = r ^ 2 ∧ waveDepth (-t / 2) (z / 2) = t
  constructor
  · unfold energy
    nlinarith only [hz]
  · have h₁ : 2 * (-t / 2) ≤ -(-t / 2) + z / 2 := by linarith only [ht₀, hz₀]
    have h₂ : 2 * (-t / 2) ≤ -(-t / 2) - z / 2 := by linarith only [hzt]
    unfold waveDepth
    rw [min_eq_left (le_min h₁ h₂)]
    ring

private theorem cubicDecrease_mono {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hxy : x ≤ y) :
    cubicDecrease r x ≤ cubicDecrease r y := by
  have hy := hx.trans hxy
  have hfactor : cubicDecrease r y - cubicDecrease r x =
      (y - x) * (3 * r * (y + x) + y ^ 2 + y * x + x ^ 2) := by
    unfold cubicDecrease
    ring
  apply sub_nonneg.mp
  rw [hfactor]
  exact mul_nonneg (sub_nonneg.mpr hxy) (by positivity)

/-- The exact optimizer fills the larger radius before the smaller one.
On a line of fixed sum, compare the gain when the larger mode can take
the entire sum, and compare the losses from full capacity otherwise. -/
private theorem cubicDecrease_max {r s L h k : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hL : L ≤ r + s) (hh₀ : 0 ≤ h) (hhr : h ≤ r) (hk₀ : 0 ≤ k) (hks : k ≤ s)
    (hsum : h + k ≤ L) :
    cubicDecrease r h + cubicDecrease s k ≤
      cubicDecrease r (min r L) + cubicDecrease s (L - min r L) := by
  have hr := hs.trans hsr
  -- Increase both increments weakly to reach the line of sum L.
  let x := min r (L - k)
  let y := L - x
  have hhx : h ≤ x := le_min hhr (by linarith only [hsum])
  have hx₀ := hh₀.trans hhx
  have hxr : x ≤ r := min_le_left _ _
  have hxLk : x ≤ L - k := min_le_right _ _
  have hky : k ≤ y := by dsimp only [y]; linarith only [hxLk]
  have hy₀ := hk₀.trans hky
  have hys : y ≤ s := by
    have haux : L - s ≤ x := le_min (by linarith only [hL]) (by linarith only [hks])
    dsimp only [y]
    linarith only [haux]
  have hxy : x + y = L := by dsimp only [y]; ring
  refine (add_le_add (cubicDecrease_mono hr hh₀ hhx) (cubicDecrease_mono hs hk₀ hky)).trans ?_
  by_cases hLr : L ≤ r
  · rw [min_eq_right hLr, sub_self]
    have hdiff : cubicDecrease r L + cubicDecrease s 0 -
        (cubicDecrease r x + cubicDecrease s y) =
          3 * y * (2 * r * x + (r - s) * y + (x + y) * x) := by
      rw [← hxy]
      unfold cubicDecrease
      ring
    apply sub_nonneg.mp
    rw [hdiff]
    have hrs : 0 ≤ r - s := sub_nonneg.mpr hsr
    positivity
  · have hrL : r ≤ L := (lt_of_not_ge hLr).le
    rw [min_eq_left hrL]
    let a := r - x
    let b := s - y
    have ha₀ : 0 ≤ a := sub_nonneg.mpr hxr
    have hb₀ : 0 ≤ b := sub_nonneg.mpr hys
    have hab : a + b ≤ s := by dsimp only [a, b]; linarith only [hrL, hxy]
    have hdiff : cubicDecrease r r + cubicDecrease s (L - r) -
        (cubicDecrease r x + cubicDecrease s y) =
          3 * a * (r - s) * (3 * (r + s) - 2 * a) +
            3 * a * b * (4 * s - (a + b)) := by
      rw [← hxy]
      dsimp only [a, b]
      unfold cubicDecrease
      ring
    have hrs : 0 ≤ r - s := sub_nonneg.mpr hsr
    have hfirst : 0 ≤ 3 * (r + s) - 2 * a := by
      dsimp only [a]
      linarith only [hr, hs, hx₀]
    have hsecond : 0 ≤ 4 * s - (a + b) := by linarith only [hab, hs]
    apply sub_nonneg.mp
    rw [hdiff]
    positivity

private theorem uniformJoint_modes {P : TernaryMatrix} (hP : UniformJoint P) :
    ∃ a b c d : ℝ, center P = modeMatrix a b c d ∧ waveDepth a b + waveDepth c d ≤ 1 := by
  obtain ⟨a, b, c, d, hmode⟩ := exists_modes (center P) (centered_center hP)
  refine ⟨a, b, c, d, hmode, (mode_nonneg_iff a b c d 1).mp ?_⟩
  intro i j
  rw [← hmode]
  simp only [center, Matrix.of_apply]
  linarith only [hP.1 i j]

/-- A physical uniform joint law has transfer Gram eigenvalues `1, u², v²`
for some `0 ≤ v ≤ u ≤ 1`. -/
theorem uniformJoint_has_physicalSpectrum {P : TernaryMatrix} (hP : UniformJoint P) :
    ∃ u v : ℝ, 0 ≤ v ∧ v ≤ u ∧ u ≤ 1 ∧
      gramCharpoly (center P) = gramSpectrum (u ^ 2) (v ^ 2) := by
  obtain ⟨a, b, c, d, hmode, hpos⟩ := uniformJoint_modes hP
  let r := Real.sqrt (energy a b)
  let s := Real.sqrt (energy c d)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hr : r ^ 2 = energy a b := Real.sq_sqrt (by unfold energy; positivity)
  have hs : s ^ 2 = energy c d := Real.sq_sqrt (by unfold energy; positivity)
  have htr := (waveDepth_spec hr₀ hr).1.1
  have hts := (waveDepth_spec hs₀ hs).1.1
  refine ⟨r + s, |r - s|, abs_nonneg _, ?_, ?_, ?_⟩
  · exact abs_le.mpr ⟨by linarith only [hr₀], by linarith only [hs₀]⟩
  · linarith only [hpos, htr, hts]
  · rw [hmode, sq_abs]
    exact mode_gram a b c d r s hr hs

private theorem physical_cubic_bounds {P : TernaryMatrix} {u v : ℝ}
    (hP : UniformJoint P) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hspec : gramCharpoly (center P) = gramSpectrum (u ^ 2) (v ^ 2)) :
    u ≤ 1 ∧ moment 3 (center P) ∈ fullCubicInterval u v := by
  obtain ⟨a, b, c, d, hmode, hpos⟩ := uniformJoint_modes hP
  let r := Real.sqrt (energy a b)
  let s := Real.sqrt (energy c d)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hr : r ^ 2 = energy a b := Real.sq_sqrt (by unfold energy; positivity)
  have hs : s ^ 2 = energy c d := Real.sq_sqrt (by unfold energy; positivity)
  have hmodeOrder : (r - s) ^ 2 ≤ (r + s) ^ 2 := by
    apply sq_le_sq'
    · linarith only [hr₀]
    · linarith only [hs₀]
  have hu := hv.trans hvu
  rw [hmode] at hspec
  have hroots := ordered_spectral_roots hmodeOrder ((sq_le_sq₀ hv hu).mpr hvu)
    ((mode_gram a b c d r s hr hs).symm.trans hspec)
  have hsum : r + s = u :=
    le_antisymm (le_of_sq_le_sq hroots.1.le hu)
      (le_of_sq_le_sq hroots.1.ge (add_nonneg hr₀ hs₀))
  have htr := (waveDepth_spec hr₀ hr).1
  have hts := (waveDepth_spec hs₀ hs).1
  have hu₁ : u ≤ 1 := by linarith only [hpos, htr.1, hts.1, hsum]
  let h := waveDepth a b - r
  let k := waveDepth c d - s
  have hh₀ : 0 ≤ h := sub_nonneg.mpr htr.1
  have hk₀ : 0 ≤ k := sub_nonneg.mpr hts.1
  have hhr : h ≤ r := by dsimp only [h]; linarith only [htr.2]
  have hks : k ≤ s := by dsimp only [k]; linarith only [hts.2]
  let L := min u (1 - u)
  have hL : L ≤ r + s := by
    rw [hsum]
    exact min_le_left u (1 - u)
  have hbudget : h + k ≤ L := by
    apply le_min
    · linarith only [hhr, hks, hsum]
    · dsimp only [h, k]
      linarith only [hpos, hsum]
  let R := (u + v) / 2
  let S := (u - v) / 2
  have hmax : cubicDecrease r h + cubicDecrease s k ≤
      cubicDecrease R (min R L) + cubicDecrease S (L - min R L) := by
    rcases le_total s r with hsr | hrs
    · have hd₀ := sub_nonneg.mpr hsr
      have hd : r - s = v :=
        le_antisymm (le_of_sq_le_sq hroots.2.le hv) (le_of_sq_le_sq hroots.2.ge hd₀)
      have hrR : r = R := by dsimp only [R]; linarith only [hsum, hd]
      have hsS : s = S := by dsimp only [S]; linarith only [hsum, hd]
      rw [← hrR, ← hsS]
      exact cubicDecrease_max hs₀ hsr hL hh₀ hhr hk₀ hks hbudget
    · have hd₀ := sub_nonneg.mpr hrs
      have hsq : (s - r) ^ 2 = v ^ 2 := by
        calc
          (s - r) ^ 2 = (r - s) ^ 2 := by ring
          _ = v ^ 2 := hroots.2
      have hd : s - r = v :=
        le_antisymm (le_of_sq_le_sq hsq.le hv) (le_of_sq_le_sq hsq.ge hd₀)
      have hsR : s = R := by dsimp only [R]; linarith only [hsum, hd]
      have hrS : r = S := by dsimp only [S]; linarith only [hsum, hd]
      rw [← hsR, ← hrS, add_comm (cubicDecrease r h) (cubicDecrease s k)]
      exact cubicDecrease_max hr₀ hrs (by linarith only [hL]) hk₀ hks hh₀ hhr
        (by linarith only [hbudget])
  have hnonneg : 0 ≤ cubicDecrease r h + cubicDecrease s k := by
    unfold cubicDecrease
    positivity
  let upper := 1 + 3 * (u ^ 2 + v ^ 2) + u * (u ^ 2 + 3 * v ^ 2) / 2
  have hupper : 1 + 6 * (r ^ 2 + s ^ 2) + 2 * (r ^ 3 + s ^ 3) = upper := by
    calc
      _ = 1 + 3 * ((r + s) ^ 2 + (r - s) ^ 2) +
          (r + s) * ((r + s) ^ 2 + 3 * (r - s) ^ 2) / 2 := by ring
      _ = upper := by rw [hsum, hroots.2]
  refine ⟨hu₁, ?_⟩
  rw [hmode, mode_moment_decrease hr₀ hs₀ hr hs, hupper]
  change upper - (cubicDecrease r h + cubicDecrease s k) ∈
    Set.Icc (upper - (cubicDecrease R (min R L) + cubicDecrease S (L - min R L))) upper
  exact ⟨sub_le_sub_left hmax upper, sub_le_self upper hnonneg⟩

/-- Construct joint masses explicitly at any allowed pair of increments.
A strict increment budget gives full support. -/
private theorem uniformJoint_cubicMoment_at_increments {u v h k : ℝ}
    (hh₀ : 0 ≤ h) (hh : h ≤ (u + v) / 2) (hk₀ : 0 ≤ k) (hk : k ≤ (u - v) / 2)
    (hbudget : h + k ≤ 1 - u) :
    ∃ P : TernaryMatrix, UniformJoint P ∧
      gramCharpoly (center P) = gramSpectrum (u ^ 2) (v ^ 2) ∧
      moment 3 (center P) =
        1 + 3 * (u ^ 2 + v ^ 2) + u * (u ^ 2 + 3 * v ^ 2) / 2 -
          (cubicDecrease ((u + v) / 2) h + cubicDecrease ((u - v) / 2) k) ∧
      (h + k < 1 - u → ∀ i j, 0 < P i j) := by
  let r := (u + v) / 2
  let s := (u - v) / 2
  have hr₀ : 0 ≤ r := hh₀.trans hh
  have hs₀ : 0 ≤ s := hk₀.trans hk
  have hsum : r + s = u := by dsimp only [r, s]; ring
  have hdiff : r - s = v := by dsimp only [r, s]; ring
  let t := r + h
  let w := s + k
  have ht : t ∈ Set.Icc r (2 * r) := by
    change r ≤ r + h ∧ r + h ≤ 2 * r
    exact ⟨by linarith only [hh₀], by linarith only [show h ≤ r from hh]⟩
  have hw : w ∈ Set.Icc s (2 * s) := by
    change s ≤ s + k ∧ s + k ≤ 2 * s
    exact ⟨by linarith only [hk₀], by linarith only [show k ≤ s from hk]⟩
  let a := -t / 2
  let b := Real.sqrt (12 * r ^ 2 - 3 * t ^ 2) / 2
  let c := -w / 2
  let d := Real.sqrt (12 * s ^ 2 - 3 * w ^ 2) / 2
  have hr : energy a b = r ^ 2 := (wave_at_depth hr₀ ht).1
  have hs : energy c d = s ^ 2 := (wave_at_depth hs₀ hw).1
  have hdepth₁ : waveDepth a b = t := (wave_at_depth hr₀ ht).2
  have hdepth₂ : waveDepth c d = w := (wave_at_depth hs₀ hw).2
  have htw : t + w ≤ 1 := by dsimp only [t, w]; linarith only [hsum, hbudget]
  have hmin : ∀ i j, 0 ≤ t + w + modeMatrix a b c d i j :=
    (mode_nonneg_iff a b c d (t + w)).mpr (by rw [hdepth₁, hdepth₂] <;> exact le_rfl)
  refine ⟨jointMass (modeMatrix a b c d), uniformJoint_jointMass (mode_centered a b c d) ?_,
    ?_, ?_, ?_⟩
  · intro i j
    linarith only [hmin i j, htw]
  · rw [center_jointMass, mode_gram a b c d r s hr.symm hs.symm, hsum, hdiff]
  · rw [center_jointMass, mode_moment_decrease hr₀ hs₀ hr.symm hs.symm, hdepth₁, hdepth₂]
    have hinc : t - r = h := by dsimp only [t]; ring
    have jinc : w - s = k := by dsimp only [w]; ring
    rw [hinc, jinc]
    dsimp only [r, s]
    ring
  · intro hstrict i j
    have htws : t + w < 1 := by dsimp only [t, w]; linarith only [hsum, hstrict]
    change 0 < (1 + modeMatrix a b c d i j) / 9
    exact div_pos (by linarith only [htws, hmin i j]) (by norm_num)

/-- The exact image of the cubic moment at fixed ordered nonconstant
transfer singular values. Both endpoints arise from the same path of
nonnegative joint laws, by scaling the maximizing increments by `z ∈ [0,1]`. -/
theorem uniformJoint_cubicMoment_iff_full {u v q : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    (∃ P : TernaryMatrix, UniformJoint P ∧
      gramCharpoly (center P) = gramSpectrum (u ^ 2) (v ^ 2) ∧
      moment 3 (center P) = q) ↔ u ≤ 1 ∧ q ∈ fullCubicInterval u v := by
  constructor
  · rintro ⟨P, hP, hspec, rfl⟩
    exact physical_cubic_bounds hP hv hvu hspec
  · rintro ⟨hu₁, hq⟩
    let r := (u + v) / 2
    let s := (u - v) / 2
    let L := min u (1 - u)
    let h := min r L
    let k := L - h
    let upper := 1 + 3 * (u ^ 2 + v ^ 2) + u * (u ^ 2 + 3 * v ^ 2) / 2
    have hu := hv.trans hvu
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    have hs : 0 ≤ s := by dsimp only [s]; linarith only [hvu]
    have hrs : r + s = u := by dsimp only [r, s]; ring
    have hL₀ : 0 ≤ L := le_min hu (sub_nonneg.mpr hu₁)
    have hLu : L ≤ u := min_le_left _ _
    have hLbudget : L ≤ 1 - u := min_le_right _ _
    have hh₀ : 0 ≤ h := le_min hr hL₀
    have hhr : h ≤ r := min_le_left _ _
    have hk₀ : 0 ≤ k := sub_nonneg.mpr (min_le_right r L)
    have hks : k ≤ s := by
      have hlow : L - s ≤ h := le_min (by linarith only [hrs, hLu]) (by linarith only [hs])
      change L - h ≤ s
      linarith only [hlow]
    have hhk : h + k = L := by dsimp only [k]; ring
    let path : ℝ → ℝ := fun z => upper - (cubicDecrease r (z * h) + cubicDecrease s (z * k))
    have hcontinuous : ContinuousOn path (Set.Icc (0 : ℝ) 1) := by
      dsimp only [path, cubicDecrease]
      fun_prop
    have hp₀ : path 0 = upper := by simp [path, cubicDecrease]
    have hp₁ : path 1 = upper - (cubicDecrease r h + cubicDecrease s k) := by
      simp only [path, one_mul]
    have htarget : q ∈ Set.Icc (path 1) (path 0) := by
      rw [hp₁, hp₀]
      exact hq
    obtain ⟨z, hz, hzq⟩ :=
      intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcontinuous htarget
    have hzh : z * h ≤ h := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hz.2 hh₀
    have hzk : z * k ≤ k := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hz.2 hk₀
    have hzbudget : z * h + z * k ≤ 1 - u := by linarith only [hzh, hzk, hhk, hLbudget]
    obtain ⟨P, hP, hspec, hmoment, _⟩ :=
      uniformJoint_cubicMoment_at_increments (u := u) (v := v) (mul_nonneg hz.1 hh₀)
        (hzh.trans hhr) (mul_nonneg hz.1 hk₀) (hzk.trans hks) hzbudget
    change moment 3 (center P) = path z at hmoment
    exact ⟨P, hP, hspec, hmoment.trans hzq⟩

end D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer
