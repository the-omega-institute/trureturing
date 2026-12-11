/- GID: D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact strength fiber of a calibrated qubit Lüders instrument on the equator. -/

import D5.S3.Quantum.FiniteDimensional
import D5.S3.Quantum.Information.ActualPureQubitGeometry

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder
open D5.S3.Quantum.FiniteDimensional
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix blochMatrix_trace bloch_geometry_of_isHermitian)

noncomputable section

namespace D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength

abbrev Axis := EuclideanSpace ℝ (Fin 3)
abbrev QubitUnitary := Matrix.unitaryGroup (Fin 2) ℂ

/-- The label true is the positive outcome of either instrument. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- A calibrated Bloch state with its coordinates in the order X, Y, Z. -/
def state (x y z : ℝ) : QubitMatrix := blochMatrix 1 (WithLp.toLp 2 ![x, y, z])

/-- The positive square root of the Z effect with outcome b. -/
def root (η : ℝ) (b : Bool) : QubitMatrix :=
  diagonal ![(Real.sqrt ((1 + sign b * η) / 2) : ℂ),
    (Real.sqrt ((1 - sign b * η) / 2) : ℂ)]

/-- A Hermitian idempotent of trace one is a rank-one orthogonal projector. -/
def RankOneReadout (P : QubitMatrix) : Prop := P.IsHermitian ∧ P * P = P ∧ P.trace = 1

/-- The two effects of the fixed projective readout. -/
def readout (P : QubitMatrix) (c : Bool) : QubitMatrix := if c then P else 1 - P

/-- The same U follows either Lüders branch. The trace is taken on the unnormalized state. -/
def joint (P : QubitMatrix) (η : ℝ) (U : QubitUnitary) (x y z : ℝ) (b c : Bool) : ℝ :=
  let K := (U : QubitMatrix) * root η b
  (bornProbability (K * state x y z * star K) (readout P c)).re

private theorem sign_bounds (b : Bool) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 + sign b * η ∧ 0 ≤ 1 - sign b * η := by
  have ⟨h₀, h₁⟩ := hη
  cases b <;> simp [sign] <;> constructor <;> linarith

/-- The diagonal branch operator is positive and squares to the calibrated Z effect. -/
theorem root_effect (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (root η b).PosSemidef ∧
      star (root η b) * root η b = (1 / 2 : ℂ) • (1 + ((sign b * η : ℝ) : ℂ) • qubitZ) := by
  obtain ⟨hplus, hminus⟩ := sign_bounds b η hη
  have h₀ := Real.sq_sqrt (div_nonneg hplus (by norm_num : (0 : ℝ) ≤ 2))
  have h₁ := Real.sq_sqrt (div_nonneg hminus (by norm_num : (0 : ℝ) ≤ 2))
  have hp := Real.sqrt_nonneg ((1 + sign b * η) / 2)
  have hm := Real.sqrt_nonneg ((1 - sign b * η) / 2)
  unfold root
  generalize Real.sqrt ((1 + sign b * η) / 2) = p at hp h₀ ⊢
  generalize Real.sqrt ((1 - sign b * η) / 2) = m at hm h₁ ⊢
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr (fun i => ?_), ?_⟩
  · fin_cases i <;> simp [Complex.nonneg_iff, hp, hm]
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [qubitZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith only [h₀, h₁]

private theorem root_star (η : ℝ) (b : Bool) : star (root η b) = root η b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [root]

private theorem root_cross (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    Real.sqrt ((1 + sign b * η) / 2) * Real.sqrt ((1 - sign b * η) / 2) =
      Real.sqrt (1 - η ^ 2) / 2 := by
  obtain ⟨hplus, _⟩ := sign_bounds b η hη
  rw [← Real.sqrt_mul (div_nonneg hplus (by norm_num : (0 : ℝ) ≤ 2))]
  have h : (1 + sign b * η) / 2 * ((1 - sign b * η) / 2) = (1 - η ^ 2) / 4 := by
    cases b <;> simp [sign] <;> ring
  rw [h, Real.sqrt_div (by nlinarith [hη.1, hη.2, mul_nonneg hη.1 (sub_nonneg.mpr hη.2)] :
    0 ≤ 1 - η ^ 2)]
  norm_num

/-- The unnormalized equatorial branch is half the state with contracted transverse
coordinates and signed Z coordinate. -/
theorem equatorial_branch (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) (b : Bool) :
    root η b * state x y 0 * star (root η b) =
      (1 / 2 : ℂ) • state (Real.sqrt (1 - η ^ 2) * x)
        (Real.sqrt (1 - η ^ 2) * y) (sign b * η) := by
  obtain ⟨hplus, hminus⟩ := sign_bounds b η hη
  have h₀ := Real.sq_sqrt (div_nonneg hplus (by norm_num : (0 : ℝ) ≤ 2))
  have h₁ := Real.sq_sqrt (div_nonneg hminus (by norm_num : (0 : ℝ) ≤ 2))
  have hc := root_cross η hη b
  rw [root_star]
  unfold root
  generalize Real.sqrt ((1 + sign b * η) / 2) = p at h₀ hc ⊢
  generalize Real.sqrt ((1 - sign b * η) / 2) = m at h₁ hc ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [state, blochMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination h₀ / 2
    | linear_combination h₁ / 2
    | linear_combination (x / 2) * hc
    | linear_combination -(y / 2) * hc
    | linear_combination (y / 2) * hc

private theorem pullback (P : QubitMatrix) (U : QubitUnitary) (A : QubitMatrix) :
    bornProbability ((U : QubitMatrix) * A * star (U : QubitMatrix)) P =
      bornProbability A (star (U : QubitMatrix) * P * (U : QubitMatrix)) := by
  unfold bornProbability
  rw [mul_assoc (U : QubitMatrix) A, mul_assoc (U : QubitMatrix), Matrix.trace_mul_comm]
  simp only [mul_assoc]

private theorem pulled_readout (P : QubitMatrix) (hP : RankOneReadout P) (U : QubitUnitary) :
    RankOneReadout (star (U : QubitMatrix) * P * (U : QubitMatrix)) := by
  have hU : (U : QubitMatrix) * star (U : QubitMatrix) = 1 :=
    Unitary.coe_mul_star_self U
  have hH : star P = P := hP.1.eq
  refine ⟨?_, ?_, ?_⟩
  · change star (star (U : QubitMatrix) * P * (U : QubitMatrix)) = _
    simp [star_mul, hH, mul_assoc]
  · calc
      _ = star (U : QubitMatrix) * P * ((U : QubitMatrix) * star (U : QubitMatrix)) *
          P * (U : QubitMatrix) := by noncomm_ring
      _ = _ := by rw [hU, mul_one, mul_assoc (star (U : QubitMatrix)) P P, hP.2.1]
  · rw [Matrix.trace_mul_cycle, hU, one_mul, hP.2.2]

/-- Every fixed rank-one readout and common post-unitary yield the same signed law
on the entire calibrated equatorial disk, with a unit axis from the pulled-back effect. -/
theorem equatorial_joint_law (P : QubitMatrix) (hP : RankOneReadout P)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (U : QubitUnitary) :
    ∃ n : Axis, ‖n‖ = 1 ∧ star (U : QubitMatrix) * P * (U : QubitMatrix) = blochMatrix 1 n ∧
      ∀ (x y : ℝ), x ^ 2 + y ^ 2 ≤ 1 → ∀ b c,
        joint P η U x y 0 b c =
          (1 + sign c * (Real.sqrt (1 - η ^ 2) * n 0 * x +
            Real.sqrt (1 - η ^ 2) * n 1 * y + sign b * (η * n 2))) / 4 := by
  let Q := star (U : QubitMatrix) * P * (U : QubitMatrix)
  have hQ : RankOneReadout Q := pulled_readout P hP U
  obtain ⟨hform, hn⟩ := bloch_geometry_of_isHermitian Q hQ.1
  have hform' : Q = blochMatrix 1 (bloch Q) := by simpa [hQ.2.2] using hform
  refine ⟨bloch Q, hn hQ.2.2 hQ.2.1, hform', ?_⟩
  intro x y _ b c
  have hR : star (U : QubitMatrix) * readout P c * (U : QubitMatrix) =
      readout (blochMatrix 1 (bloch Q)) c := by
    rw [← hform']
    cases c
    · simp [readout, Q, mul_sub, sub_mul, Unitary.coe_star_mul_self U]
    · rfl
  simp only [joint, star_mul]
  rw [show (U : QubitMatrix) * root η b * state x y 0 *
      (star (root η b) * star (U : QubitMatrix)) =
      (U : QubitMatrix) * (root η b * state x y 0 * star (root η b)) *
        star (U : QubitMatrix) from by noncomm_ring,
    pullback, hR, equatorial_branch η hη]
  cases b <;> cases c <;>
    simp [state, blochMatrix, bornProbability, readout, sign, Matrix.mul_sub,
      Matrix.trace, Fin.sum_univ_two] <;> ring

end D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
