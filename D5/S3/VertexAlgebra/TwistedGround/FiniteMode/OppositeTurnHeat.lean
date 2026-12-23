/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/OppositeTurnHeat
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/OppositeTurnHeat
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three-radius complex Gram enclosure after exact energy-five cancellation. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Opposite-turn three-radius Gram certificates

The normalized target energy is 4, the contaminating energy is 5, and the
remaining energies are `7 + k`. Matrices retain their complex mixed entries.
The spectral resolution, original E/T output maps and identification of the
represented normal-circle turns with the physical Q134 contour are premises
of an application, rather than conclusions of this matrix certificate.
-/

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open Filter Topology

namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat

variable {ι : Type*} [Fintype ι]

/-- Normalized multiplier of energy `7 + k`, relative to target energy 4. -/
def ratio (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (3 + k)

/-- The measured normalized complex Gram sequence, including energy 5. -/
def moment (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  A + (1 / 2 : ℝ) ^ n • B + ∑' k, ratio k ^ n • T k

/-- Adjacent filter that annihilates the energy-5 coefficient. -/
def filtered (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  (2 : ℝ) • moment A B T (n + 1) - moment A B T n

/-- Positive infinite residual after cancellation. -/
def residual (T : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  ∑' k, ((1 - 2 * ratio k) * ratio k ^ n) • T k

/-- Lower Loewner endpoint, using the last two of the three measurements. -/
def lower (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  filtered A B T (n + 1)

/-- Upper Loewner endpoint, using exactly three consecutive measurements. -/
def upper (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  (1 / 7 : ℝ) • ((8 : ℝ) • filtered A B T (n + 1) - filtered A B T n)

/-- Center of the complex confidence disk. -/
def center (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  (1 / 2 : ℝ) • (lower A B T n + upper A B T n)

/-- Half-width matrix; no inverse or positive-definiteness assumption is used. -/
def width (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  (1 / 2 : ℝ) • (upper A B T n - lower A B T n)

private lemma ratio_bounds (k : ℕ) : 0 ≤ ratio k ∧ ratio k ≤ (1 / 8 : ℝ) := by
  unfold ratio
  rw [pow_add]
  have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
  constructor
  · positivity
  · norm_num at *
    linarith

private lemma coefficient_bounds (k n : ℕ) :
    0 ≤ (1 - 2 * ratio k) * ratio k ^ n ∧
      (1 - 2 * ratio k) * ratio k ^ n ≤ 1 := by
  have h := ratio_bounds k
  have hp := pow_nonneg h.1 n
  have hp1 := pow_le_one₀ h.1 (h.2.trans (by norm_num)) (n := n)
  constructor
  · exact mul_nonneg (by linarith) hp
  · nlinarith [mul_nonneg h.1 hp]

private lemma weighted_summable {T : ℕ → Matrix ι ι ℂ}
    (hs : Summable (fun k => ‖T k‖)) {w : ℕ → ℝ} (hw : ∀ k, |w k| ≤ 1) :
    Summable (fun k => w k • T k) := by
  apply hs.of_norm_bounded
  intro k
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw k)

private lemma power_summable {T : ℕ → Matrix ι ι ℂ}
    (hs : Summable (fun k => ‖T k‖)) (n : ℕ) :
    Summable (fun k => ratio k ^ n • T k) :=
  weighted_summable hs fun k => by
    rw [abs_of_nonneg (pow_nonneg (ratio_bounds k).1 n)]
    exact pow_le_one₀ (ratio_bounds k).1 ((ratio_bounds k).2.trans (by norm_num))

private lemma cancellation (A B : Matrix ι ι ℂ) {T : ℕ → Matrix ι ι ℂ}
    (hs : Summable (fun k => ‖T k‖)) (n : ℕ) :
    filtered A B T n = A - residual T n := by
  have ht : (2 : ℝ) • (∑' k, ratio k ^ (n + 1) • T k) -
      (∑' k, ratio k ^ n • T k) = -residual T n := by
    rw [← tsum_const_smul'', ← ((power_summable hs (n + 1)).const_smul (2 : ℝ)).tsum_sub
      (power_summable hs n), residual, ← tsum_neg]
    apply tsum_congr
    intro k
    rw [pow_succ]
    module
  unfold filtered moment
  rw [pow_succ]
  calc
    _ = A + ((2 : ℝ) • (∑' k, ratio k ^ (n + 1) • T k) -
        ∑' k, ratio k ^ n • T k) := by module
    _ = _ := by rw [ht]; module

omit [Fintype ι] in
private lemma residual_nonneg {T : ℕ → Matrix ι ι ℂ}
    (hT : ∀ k, (T k).PosSemidef) (n : ℕ) : (residual T n).PosSemidef := by
  apply Matrix.LE.le.posSemidef
  exact tsum_nonneg fun k => ((hT k).smul (coefficient_bounds k n).1).nonneg

private lemma residual_contract {T : ℕ → Matrix ι ι ℂ}
    (hs : Summable (fun k => ‖T k‖)) (hT : ∀ k, (T k).PosSemidef) (n : ℕ) :
    residual T (n + 1) ≤ (1 / 8 : ℝ) • residual T n := by
  have hw (n : ℕ) : Summable (fun k => ((1 - 2 * ratio k) * ratio k ^ n) • T k) :=
    weighted_summable hs fun k => by
      rw [abs_of_nonneg (coefficient_bounds k n).1]
      exact (coefficient_bounds k n).2
  unfold residual
  rw [← tsum_const_smul'']
  apply (hw (n + 1)).tsum_le_tsum _ ((hw n).const_smul (1 / 8 : ℝ))
  intro k
  apply Matrix.le_iff.mpr
  have he : (1 / 8 : ℝ) • (((1 - 2 * ratio k) * ratio k ^ n) • T k) -
      ((1 - 2 * ratio k) * ratio k ^ (n + 1)) • T k =
      (((1 - 2 * ratio k) * ratio k ^ n) * (1 / 8 - ratio k)) • T k := by
    rw [pow_succ]
    module
  rw [he]
  exact (hT k).smul (mul_nonneg (coefficient_bounds k n).1
    (sub_nonneg.mpr (ratio_bounds k).2))

omit [Fintype ι] in
private lemma psd_entry_sq {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (i j : ι) :
    ‖P i j‖ ^ 2 ≤ (P i i).re * (P j j).re := by
  classical
  have hi := (Complex.nonneg_iff.mp (hP.diag_nonneg (i := i))).2.symm
  have hj := (Complex.nonneg_iff.mp (hP.diag_nonneg (i := j))).2.symm
  have hji : P j i = star (P i j) := by
    simpa using (hP.isHermitian.apply j i).symm
  have hd := (Complex.nonneg_iff.mp (hP.submatrix ![i, j]).det_nonneg).1
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hji, Complex.sub_re, Complex.mul_re,
    hi, hj, Complex.star_def, Complex.conj_re, Complex.conj_im] at hd
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

omit [Fintype ι] in
private lemma sandwich_disk {D H : Matrix ι ι ℂ}
    (hp : (D + H).PosSemidef) (hm : (D - H).PosSemidef) (i j : ι) :
    ‖H i j‖ ^ 2 ≤ (D i i).re * (D j j).re := by
  let P := D + H
  let Q := D - H
  have ha : 0 ≤ (P i i).re := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1
  have hb : 0 ≤ (P j j).re := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := j))).1
  have hc : 0 ≤ (Q i i).re := (Complex.nonneg_iff.mp (hm.diag_nonneg (i := i))).1
  have hd : 0 ≤ (Q j j).re := (Complex.nonneg_iff.mp (hm.diag_nonneg (i := j))).1
  have hP : ‖P i j‖ ≤ Real.sqrt (P i i).re * Real.sqrt (P j j).re := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le (psd_entry_sq hp i j)
  have hQ : ‖Q i j‖ ≤ Real.sqrt (Q i i).re * Real.sqrt (Q j j).re := by
    rw [← Real.sqrt_mul hc]
    exact Real.le_sqrt_of_sq_le (psd_entry_sq hm i j)
  have htri : 2 * ‖H i j‖ ≤ ‖P i j‖ + ‖Q i j‖ := by
    have he : (2 : ℝ) • H i j = P i j - Q i j := by
      change (2 : ℝ) • H i j = (D i j + H i j) - (D i j - H i j)
      module
    have ht := norm_sub_le (P i j) (Q i j)
    rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
    exact ht
  let s := Real.sqrt (P i i).re * Real.sqrt (P j j).re +
    Real.sqrt (Q i i).re * Real.sqrt (Q j j).re
  have hcs : s ^ 2 ≤ ((P i i).re + (Q i i).re) * ((P j j).re + (Q j j).re) := by
    have he : ((P i i).re + (Q i i).re) * ((P j j).re + (Q j j).re) - s ^ 2 =
        (Real.sqrt (P i i).re * Real.sqrt (Q j j).re -
          Real.sqrt (Q i i).re * Real.sqrt (P j j).re) ^ 2 := by
      calc
        _ = (Real.sqrt (P i i).re ^ 2 + Real.sqrt (Q i i).re ^ 2) *
            (Real.sqrt (P j j).re ^ 2 + Real.sqrt (Q j j).re ^ 2) - s ^ 2 := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd]
        _ = _ := by dsimp [s]; ring
    nlinarith [sq_nonneg (Real.sqrt (P i i).re * Real.sqrt (Q j j).re -
      Real.sqrt (Q i i).re * Real.sqrt (P j j).re)]
  have hsmall : 2 * ‖H i j‖ ≤ s := htri.trans (add_le_add hP hQ)
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * ‖H i j‖) hsmall 2
  have hei : (P i i).re + (Q i i).re = 2 * (D i i).re := by simp [P, Q]; ring
  have hej : (P j j).re + (Q j j).re = 2 * (D j j).re := by simp [P, Q]; ring
  rw [hei, hej] at hcs
  nlinarith

/-- Exact energy-5 cancellation, positive contracting infinite residual, Loewner
enclosure and a disk for every complex entry, including singular half-widths.
`A` and `B` need not be positive or Hermitian for these difference estimates. -/
theorem three_radius_certificate (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ)
    (hT : ∀ k, (T k).PosSemidef) (hs : Summable (fun k => ‖T k‖)) :
    (∀ n, filtered A B T n = A - residual T n) ∧
    (∀ n, (residual T n).PosSemidef ∧ residual T (n + 1) ≤ (1 / 8 : ℝ) • residual T n) ∧
    (∀ n, lower A B T n ≤ A ∧ A ≤ upper A B T n) ∧
    (∀ n, (width A B T n).PosSemidef ∧
      ∀ i j, ‖(A - center A B T n) i j‖ ^ 2 ≤
        (width A B T n i i).re * (width A B T n j j).re) ∧
    (∀ n, center A B T n = (1 / 14 : ℝ) •
      (moment A B T n - (17 : ℝ) • moment A B T (n + 1) +
        (30 : ℝ) • moment A B T (n + 2)) ∧
      width A B T n = (1 / 14 : ℝ) •
        (moment A B T n - (3 : ℝ) • moment A B T (n + 1) +
          (2 : ℝ) • moment A B T (n + 2))) := by
  have hcan := cancellation A B hs
  have hbound (n : ℕ) : lower A B T n ≤ A ∧ A ≤ upper A B T n := by
    constructor
    · apply Matrix.le_iff.mpr
      rw [lower, hcan]
      simpa using residual_nonneg hT (n + 1)
    · apply Matrix.le_iff.mpr
      have he : upper A B T n - A = (8 / 7 : ℝ) •
          ((1 / 8 : ℝ) • residual T n - residual T (n + 1)) := by
        unfold upper
        rw [hcan, hcan]
        module
      rw [he]
      exact (Matrix.le_iff.mp (residual_contract hs hT n)).smul (by norm_num)
  refine ⟨hcan, fun n => ⟨residual_nonneg hT n, residual_contract hs hT n⟩, hbound, ?_, ?_⟩
  · intro n
    have hp : (width A B T n + (A - center A B T n)).PosSemidef := by
      have he : width A B T n + (A - center A B T n) = A - lower A B T n := by
        unfold width center
        module
      rw [he]
      exact Matrix.le_iff.mp (hbound n).1
    have hm : (width A B T n - (A - center A B T n)).PosSemidef := by
      have he : width A B T n - (A - center A B T n) = upper A B T n - A := by
        unfold width center
        module
      rw [he]
      exact Matrix.le_iff.mp (hbound n).2
    refine ⟨?_, sandwich_disk hp hm⟩
    have he : width A B T n = (1 / 2 : ℝ) •
        ((width A B T n + (A - center A B T n)) +
          (width A B T n - (A - center A B T n))) := by module
    rw [he]
    exact (hp.add hm).smul (by norm_num)
  · intro n
    constructor <;> simp only [center, width, lower, upper, filtered, Nat.add_assoc] <;> module

end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat
