/- GID: D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact strength fiber of a calibrated qubit Lüders instrument on the equator. -/

import D5.S3.Quantum.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import D5.S3.Quantum.Information.ActualPureQubitGeometry

set_option autoImplicit false

open Matrix Unitary
open scoped ComplexOrder MatrixOrder
open D5.S3.Quantum.FiniteDimensional
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix blochMatrix_trace bloch_blochMatrix bloch_geometry_of_isHermitian)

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

/-- Transverse radius of the signed readout coefficients. -/
def radius (a x : ℝ) : ℝ := Real.sqrt (a ^ 2 + x ^ 2)

/-- The two squared strengths, ordered by the sign choice. -/
def squaredStrength (r s : ℝ) (upper : Bool) : ℝ :=
  (1 + s ^ 2 - r ^ 2 + sign upper *
    Real.sqrt ((1 - (r + s) ^ 2) * (1 - (r - s) ^ 2))) / 2

private theorem strength_roots (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + s ≤ 1) :
    let l := squaredStrength r s false
    let u := squaredStrength r s true
    l ∈ Set.Icc (0 : ℝ) 1 ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧
      l + u = 1 + s ^ 2 - r ^ 2 ∧ l * u = s ^ 2 ∧
      (l = u ↔ r + s = 1) := by
  dsimp only
  let m := 1 + s ^ 2 - r ^ 2
  let D := (1 - (r + s) ^ 2) * (1 - (r - s) ^ 2)
  have hsum : 0 ≤ 1 - (r + s) ^ 2 :=
    sub_nonneg.mpr (by simpa using (sq_le_sq₀ (add_nonneg hr hs) zero_le_one).mpr h)
  have hdif : 0 ≤ 1 - (r - s) ^ 2 := by
    apply sub_nonneg.mpr
    calc
      (r - s) ^ 2 ≤ (r + s) ^ 2 := by nlinarith [mul_nonneg hr hs]
      _ ≤ 1 := by linarith
  have hD : 0 ≤ D := mul_nonneg hsum hdif
  have hDform : D = m ^ 2 - 4 * s ^ 2 := by dsimp [D, m]; ring
  have hm : 0 ≤ m := by
    dsimp [m]
    nlinarith [mul_nonneg hr hs, sq_nonneg s]
  have hm' : 0 ≤ 2 - m := by
    dsimp [m]
    nlinarith [mul_nonneg hr hs, sq_nonneg r]
  have hq := Real.sq_sqrt hD
  have hq0 := Real.sqrt_nonneg D
  have hqm : Real.sqrt D ≤ m := (sq_le_sq₀ hq0 hm).mp (by nlinarith)
  have hqm' : Real.sqrt D ≤ 2 - m := (sq_le_sq₀ hq0 hm').mp (by
    rw [hq, hDform]
    dsimp [m]
    nlinarith [sq_nonneg r])
  have hl : squaredStrength r s false = (m - Real.sqrt D) / 2 := by
    simp [squaredStrength, sign, m, D, sub_eq_add_neg]
  have hu : squaredStrength r s true = (m + Real.sqrt D) / 2 := by
    simp [squaredStrength, sign, m, D]
  rw [hl, hu]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by dsimp [m]; ring, by nlinarith, ?_⟩
  constructor
  · intro heq
    have hz : D = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz
    · nlinarith
    · nlinarith [mul_nonneg hr hs]
  · intro heq
    have hz : D = 0 := by simp [D, heq]
    simp [hz]

private theorem radius_sq (a x : ℝ) : radius a x ^ 2 = a ^ 2 + x ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg x))

/-- Three Bloch coordinates form a unit axis exactly when their squares sum to one. -/
theorem axis_norm (n : Axis) :
    ‖n‖ = 1 ↔ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq n
  rw [Fin.sum_univ_three] at h
  constructor
  · intro hn
    rw [hn] at h
    nlinarith
  · intro hn
    nlinarith [norm_nonneg n]

private theorem contraction_sq (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 - η ^ 2) ^ 2 = 1 - η ^ 2 :=
  Real.sq_sqrt (by nlinarith [hη.1, hη.2, mul_nonneg hη.1 (sub_nonneg.mpr hη.2)])

private theorem signed_axis_iff (a x d η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∃ n : Axis, ‖n‖ = 1 ∧ Real.sqrt (1 - η ^ 2) * n 0 = a ∧
      Real.sqrt (1 - η ^ 2) * n 1 = x ∧ η * n 2 = d) ↔
    ∃ w ∈ Set.Icc (0 : ℝ) 1, η ^ 2 * w = d ^ 2 ∧
      (1 - η ^ 2) * (1 - w) = a ^ 2 + x ^ 2 := by
  let k := Real.sqrt (1 - η ^ 2)
  have hk : k ^ 2 = 1 - η ^ 2 := contraction_sq η hη
  change (∃ n : Axis, ‖n‖ = 1 ∧ k * n 0 = a ∧ k * n 1 = x ∧ η * n 2 = d) ↔ _
  constructor
  · rintro ⟨n, hn, ha, hx, hd⟩
    have hn' := (axis_norm n).mp hn
    refine ⟨n 2 ^ 2, ⟨sq_nonneg _, by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]⟩, ?_, ?_⟩
    · rw [← hd]; ring
    · rw [← ha, ← hx, mul_pow, mul_pow, hk]
      rw [show 1 - n 2 ^ 2 = n 0 ^ 2 + n 1 ^ 2 by linarith]
      ring
  · rintro ⟨w, hw, htw, hrw⟩
    suffices H : ∃ i j z : ℝ, i ^ 2 + j ^ 2 + z ^ 2 = 1 ∧
        k * i = a ∧ k * j = x ∧ η * z = d by
      obtain ⟨i, j, z, hnorm, ha, hx, hd⟩ := H
      let n : Axis := WithLp.toLp 2 ![i, j, z]
      exact ⟨n, (axis_norm n).mpr hnorm, ha, hx, hd⟩
    by_cases hzero : η = 0
    · subst η
      have hd : d = 0 := by nlinarith
      have hk1 : k = 1 := by simp [k]
      refine ⟨a, x, Real.sqrt w, ?_, ?_, ?_, ?_⟩
      · rw [Real.sq_sqrt hw.1]; nlinarith
      · simp [hk1]
      · simp [hk1]
      · simp [hd]
    by_cases hone : η = 1
    · subst η
      have ha : a = 0 := by nlinarith [sq_nonneg x]
      have hx : x = 0 := by nlinarith [sq_nonneg a]
      have hk0 : k = 0 := by norm_num [k]
      refine ⟨Real.sqrt (1 - w), 0, d, ?_, ?_, ?_, ?_⟩
      · rw [Real.sq_sqrt (sub_nonneg.mpr hw.2)]; nlinarith
      · simp [hk0, ha]
      · simp [hx]
      · simp
    have hk0 : k ≠ 0 := by
      have hηpos := lt_of_le_of_ne hη.1 (Ne.symm hzero)
      have hηlt := lt_of_le_of_ne hη.2 hone
      intro hbad
      rw [hbad] at hk
      nlinarith [mul_pos hηpos (sub_pos.mpr hηlt)]
    have hxy : (a / k) ^ 2 + (x / k) ^ 2 = 1 - w := by
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hk0), hk]
      linarith [hrw]
    have hz : (d / η) ^ 2 = w := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hzero)]
      linarith [htw]
    exact ⟨a / k, x / k, d / η, by linarith, mul_div_cancel₀ _ hk0,
      mul_div_cancel₀ _ hk0, mul_div_cancel₀ _ hzero⟩

private theorem realize_axis (P : QubitMatrix) (hP : RankOneReadout P) (n : Axis) (hn : ‖n‖ = 1) :
    ∃ U : QubitUnitary, star (U : QubitMatrix) * P * (U : QubitMatrix) = blochMatrix 1 n := by
  let Q := blochMatrix 1 n
  have hQ : Q.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Q, blochMatrix, sub_eq_add_neg]
  have hsum := (axis_norm n).mp hn
  have hdetQ : Q.det = 0 := by
    apply Complex.ext <;> simp [Q, Matrix.det_fin_two, blochMatrix] <;> nlinarith
  have hdetP : P.det = 0 := by
    have hp := congrArg (fun M : QubitMatrix => M 0 0) hP.2.1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hp
    have ht := hP.2.2
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two]
    linear_combination -hp + P 0 0 * ht
  have he : P.charpoly = Q.charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, hP.2.2, hdetP,
      hdetQ, show Q.trace = 1 from by simp [Q, blochMatrix_trace]]
  have hspec := (hP.1.eigenvalues_eq_eigenvalues_iff hQ).mpr he
  have hconj : conjStarAlgAut ℂ _ (hQ.eigenvectorUnitary * star hP.1.eigenvectorUnitary) P = Q := by
    rw [conjStarAlgAut_mul_apply, hP.1.conjStarAlgAut_star_eigenvectorUnitary, hspec,
      ← hQ.spectral_theorem]
  refine ⟨star (hQ.eigenvectorUnitary * star hP.1.eigenvectorUnitary), ?_⟩
  simpa only [conjStarAlgAut_apply, Unitary.coe_star, star_star] using hconj

/-- Conditional means of the second sign on the positive X and Y preparations.
The first label has probability one half, so these four means determine the full tables. -/
def table (P : QubitMatrix) (η : ℝ) (U : QubitUnitary) (probe b : Bool) : ℝ :=
  let x : ℝ := if probe then 0 else 1
  let y : ℝ := if probe then 1 else 0
  2 * (joint P η U x y 0 b true - joint P η U x y 0 b false)

/-- The transverse coefficients are the branch averages, and the signed longitudinal
coefficient is the half-difference for the positive X preparation. -/
def mean (m : Bool → Bool → ℝ) (probe : Bool) : ℝ := (m probe true + m probe false) / 2

def gap (m : Bool → Bool → ℝ) (probe : Bool) : ℝ := (m probe true - m probe false) / 2

private theorem table_law (P : QubitMatrix) (η : ℝ) (U : QubitUnitary) (a k d : ℝ)
    (h : ∀ (x y : ℝ), x ^ 2 + y ^ 2 ≤ 1 → ∀ b c,
      joint P η U x y 0 b c = (1 + sign c * (a * x + k * y + sign b * d)) / 4) :
    ∀ probe b, table P η U probe b = (if probe then k else a) + sign b * d := by
  intro probe b
  cases probe <;> cases b <;>
    simp [table, sign, h 1 0 (by norm_num), h 0 1 (by norm_num)] <;> ring

private theorem reconstruct_table (m : Bool → Bool → ℝ)
    (heq : gap m false = gap m true) :
    ∀ probe b, m probe b = (if probe then mean m true else mean m false) + sign b * gap m false := by
  intro probe b
  cases probe <;> cases b <;> simp [mean, sign] <;> unfold gap at * <;> linarith

private theorem bound_from_pair (t w r s : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : t * w = s ^ 2) (hc : (1 - t) * (1 - w) = r ^ 2) : r + s ≤ 1 := by
  have h₁ : s ≤ (t + w) / 2 := (sq_le_sq₀ hs (by linarith [ht.1, hw.1])).mp (by
    nlinarith [sq_nonneg (t - w)])
  have h₂ : r ≤ (2 - t - w) / 2 := (sq_le_sq₀ hr (by linarith [ht.2, hw.2])).mp (by
    nlinarith [sq_nonneg (t - w)])
  linarith

private theorem pair_iff_roots (t r s : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ w ∈ Set.Icc (0 : ℝ) 1, t * w = s ^ 2 ∧ (1 - t) * (1 - w) = r ^ 2) ↔
      r + s ≤ 1 ∧ ∃ b, t = squaredStrength r s b := by
  constructor
  · rintro ⟨w, hw, hp, hc⟩
    have h := bound_from_pair t w r s ht hw hr hs hp hc
    obtain ⟨_, _, hsum, hprod, _⟩ := strength_roots r s hr hs h
    have htw : t + w = 1 + s ^ 2 - r ^ 2 := by nlinarith
    have hz : (t - squaredStrength r s false) * (t - squaredStrength r s true) = 0 := by
      linear_combination hprod - t * hsum + t * htw - hp
    refine ⟨h, ?_⟩
    rcases mul_eq_zero.mp hz with hz | hz
    · exact ⟨false, sub_eq_zero.mp hz⟩
    · exact ⟨true, sub_eq_zero.mp hz⟩
  · rintro ⟨h, b, rfl⟩
    obtain ⟨hl, hu, hsum, hp, _⟩ := strength_roots r s hr hs h
    cases b
    · exact ⟨_, hu, hp, by nlinarith⟩
    · exact ⟨_, hl, by simpa [mul_comm] using hp, by nlinarith⟩

/-- The exact fiber over the four real conditional means of the fixed readout.
Each allowed squared strength is realized with one unitary for both branch labels. -/
theorem table_strength_iff (P : QubitMatrix) (hP : RankOneReadout P)
    (m : Bool → Bool → ℝ) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∃ U : QubitUnitary, table P η U = m) ↔
    gap m false = gap m true ∧
      radius (mean m false) (mean m true) + |gap m false| ≤ 1 ∧
      ∃ b, η ^ 2 = squaredStrength (radius (mean m false) (mean m true)) |gap m false| b := by
  let a := mean m false
  let x := mean m true
  let d := gap m false
  let r := radius a x
  let s := |d|
  have ht : η ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by
    nlinarith [hη.1, hη.2, mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]⟩
  have hf := pair_iff_roots (η ^ 2) r s ht (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [show s ^ 2 = d ^ 2 from sq_abs d, show r ^ 2 = a ^ 2 + x ^ 2 from radius_sq a x] at hf
  rw [← hf, ← signed_axis_iff a x d η hη]
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨n, hn, _, h⟩ := equatorial_joint_law P hP η hη U
    have hTable := table_law P η U _ _ _ h
    refine ⟨?_, n, hn, ?_, ?_, ?_⟩ <;>
      simp [a, x, d, mean, gap, hTable, sign] <;> ring
  · rintro ⟨heq, n, hn, ha, hx, hd⟩
    obtain ⟨U, hU⟩ := realize_axis P hP n hn
    obtain ⟨v, _, hV, hv⟩ := equatorial_joint_law P hP η hη U
    have hnv : n = v := by
      have hh := congrArg bloch (hU.symm.trans hV)
      simpa only [bloch_blochMatrix] using hh
    subst v
    rw [ha, hx, hd] at hv
    exact ⟨U, funext fun probe => funext fun b =>
      (table_law P η U _ _ _ hv probe b).trans (reconstruct_table m heq probe b).symm⟩

/-- Equal calibrated X and Y tables determine the same joint probabilities at every
equatorial input, even when the strengths and post-unitaries differ. -/
theorem no_extra_equatorial_discrimination (P : QubitMatrix) (hP : RankOneReadout P)
    (η ξ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (U V : QubitUnitary) (h : table P η U = table P ξ V) :
    ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → ∀ b c, joint P η U x y 0 b c = joint P ξ V x y 0 b c := by
  obtain ⟨n, _, _, hηlaw⟩ := equatorial_joint_law P hP η hη U
  obtain ⟨v, _, _, hξlaw⟩ := equatorial_joint_law P hP ξ hξ V
  have hU := table_law P η U _ _ _ hηlaw
  have hV := table_law P ξ V _ _ _ hξlaw
  have hp := congrFun (congrFun h false) true
  have hm := congrFun (congrFun h false) false
  have hy := congrFun (congrFun h true) true
  simp [hU, hV, sign] at hp hm hy
  have hx' : Real.sqrt (1 - η ^ 2) * n 0 = Real.sqrt (1 - ξ ^ 2) * v 0 := by linarith
  have hz' : η * n 2 = ξ * v 2 := by linarith
  have hy' : Real.sqrt (1 - η ^ 2) * n 1 = Real.sqrt (1 - ξ ^ 2) * v 1 := by linarith
  intro x y hxy b c
  rw [hηlaw x y hxy, hξlaw x y hxy, hx', hy', hz']

/-- Admissible tables have precisely the two candidate strengths obtained from the
nonnegative square roots of the quadratic roots. The candidates coincide exactly
on the boundary, where their common value is the square root of the absolute gap. -/
theorem admissible_table_strengths (P : QubitMatrix) (hP : RankOneReadout P)
    (m : Bool → Bool → ℝ) :
    let r := radius (mean m false) (mean m true)
    let s := |gap m false|
    ((∃ η ∈ Set.Icc (0 : ℝ) 1, ∃ U : QubitUnitary, table P η U = m) ↔
      gap m false = gap m true ∧ r + s ≤ 1) ∧
    (gap m false = gap m true → r + s ≤ 1 →
      {η | η ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ U : QubitUnitary, table P η U = m} =
          Set.range (fun b => Real.sqrt (squaredStrength r s b)) ∧
      (Real.sqrt (squaredStrength r s false) = Real.sqrt (squaredStrength r s true) ↔
        r + s = 1) ∧
      (r + s = 1 → ∀ b, Real.sqrt (squaredStrength r s b) = Real.sqrt s)) := by
  intro r s
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := abs_nonneg _
  have fiber (heq : gap m false = gap m true) (h : r + s ≤ 1) :
      {η | η ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ U : QubitUnitary, table P η U = m} =
        Set.range (fun b => Real.sqrt (squaredStrength r s b)) := by
    obtain ⟨hl, hu, _, _, _⟩ := strength_roots r s hr hs h
    ext η
    constructor
    · rintro ⟨hη, hfit⟩
      obtain ⟨_, _, b, hb⟩ := (table_strength_iff P hP m η hη).mp hfit
      refine ⟨b, ?_⟩
      change Real.sqrt (squaredStrength r s b) = η
      rw [← hb, Real.sqrt_sq hη.1]
    · rintro ⟨b, rfl⟩
      have hb : squaredStrength r s b ∈ Set.Icc (0 : ℝ) 1 := by cases b; exact hl; exact hu
      have hη : Real.sqrt (squaredStrength r s b) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt hb.2⟩
      exact ⟨hη, (table_strength_iff P hP m _ hη).mpr ⟨heq, h, b, Real.sq_sqrt hb.1⟩⟩
  constructor
  · constructor
    · rintro ⟨η, hη, U, hU⟩
      obtain ⟨heq, h, _⟩ := (table_strength_iff P hP m η hη).mp ⟨U, hU⟩
      exact ⟨heq, h⟩
    · rintro ⟨heq, h⟩
      have hf : Real.sqrt (squaredStrength r s false) ∈
          {η | η ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ U : QubitUnitary, table P η U = m} := by
        rw [fiber heq h]
        exact ⟨false, rfl⟩
      exact ⟨_, hf.1, hf.2⟩
  · intro heq h
    obtain ⟨hl, hu, hsum, hprod, hEq⟩ := strength_roots r s hr hs h
    refine ⟨fiber heq h, ?_, ?_⟩
    · rw [Real.sqrt_inj hl.1 hu.1, hEq]
    · intro hEqOne b
      have he : squaredStrength r s false = squaredStrength r s true := hEq.mpr hEqOne
      have hvalue : squaredStrength r s false = s := by
        rw [← he] at hprod
        nlinarith [hl.1]
      cases b
      · rw [hvalue]
      · rw [← he, hvalue]

/-- The positive Z preparation separates strengths through the first marginal,
independently of the common unitary or choice of fixed readout. -/
theorem positive_z_marginal (P : QubitMatrix) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (U : QubitUnitary) :
    joint P η U 0 0 1 true false + joint P η U 0 0 1 true true = (1 + η) / 2 := by
  simp only [joint, star_mul]
  rw [show (U : QubitMatrix) * root η true * state 0 0 1 *
      (star (root η true) * star (U : QubitMatrix)) =
      (U : QubitMatrix) * (root η true * state 0 0 1 * star (root η true)) *
        star (U : QubitMatrix) from by noncomm_ring, pullback, pullback]
  rw [← Complex.add_re]
  simp only [bornProbability, ← Matrix.trace_add, ← mul_add, readout, Bool.false_eq_true, ite_false, ite_true]
  rw [← add_mul, ← mul_add, sub_add_cancel, mul_one]
  have hu : star (U : QubitMatrix) * (U : QubitMatrix) = 1 := Unitary.coe_star_mul_self U
  rw [hu, mul_one, Matrix.trace_mul_cycle, (root_effect η hη true).2]
  norm_num [sign, state, blochMatrix, qubitZ, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply]
  ring
end D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
