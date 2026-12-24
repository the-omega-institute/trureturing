/- GID: D5/S3/Geometry/Rotations/SO3DirectedTrace
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/SO3DirectedTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Opposed directed blocks bound rotation trace and transfer to a polar approximation. -/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace D5.S3.Geometry.Rotations.SO3DirectedTrace

/-- Squared norm of the averaged directed row and column. The pivot is coordinate zero. -/
noncomputable def symmetricDirectedSq (Q : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((Q 1 0 + Q 0 1) / 2) ^ 2 + ((Q 2 0 + Q 0 2) / 2) ^ 2

/-- Squared norm of the half difference of the same directed column and row. -/
noncomputable def skewDirectedSq (Q : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((Q 1 0 - Q 0 1) / 2) ^ 2 + ((Q 2 0 - Q 0 2) / 2) ^ 2

private theorem directed_sq_eq {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    |Q 0 0| ≤ 1 ∧
    symmetricDirectedSq Q = (1 - Q 0 0) * ((1 + 2 * Q 0 0 - Q.trace) / 2) ∧
    skewDirectedSq Q = (1 - Q 0 0) * ((1 + Q.trace) / 2) := by
  obtain ⟨horth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hQ
  have hrow := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp horth
  have hcol := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp horth
  have hadj : Q.adjugate = Qᵀ := by
    have h := Matrix.mul_adjugate Q
    rw [hdet, one_smul] at h
    calc
      Q.adjugate = (Qᵀ * Q) * Q.adjugate := by rw [hcol, one_mul]
      _ = Qᵀ := by rw [Matrix.mul_assoc, h, mul_one]
  have hrr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hrow
  have hcc := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hcol
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hadj
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hadj
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] at hrr hcc
  simp [Matrix.adjugate_fin_three] at h11 h22
  have ha : |Q 0 0| ≤ 1 := by
    apply abs_le.mpr
    constructor <;>
      nlinarith only [hrr, sq_nonneg (Q 0 0 + 1), sq_nonneg (Q 0 0 - 1),
        sq_nonneg (Q 0 1), sq_nonneg (Q 0 2)]
  refine ⟨ha, ?_, ?_⟩ <;> simp only [symmetricDirectedSq, skewDirectedSq, Matrix.trace, Matrix.diag,
    Fin.sum_univ_three] <;> nlinarith only [hrr, hcc, h11, h22]

/-- The trace of a rotation is bounded by the ratio of its directed skew and symmetric parts.
The real number w bounds the square root of 1 - u² from above.
The squared inputs avoid computing norms. -/
theorem trace_le_of_directed_sq {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {u v w : ℝ} (hu : 0 < u) (hs : u ^ 2 ≤ symmetricDirectedSq Q) (hk : skewDirectedSq Q ≤ v ^ 2)
    (hw : 0 ≤ w) (hwsq : 1 - u ^ 2 ≤ w ^ 2) :
    let q := ((1 + w) / 2) * (v / u) ^ 2
    Q.trace ≤ (3 * q - 1) / (1 + q) := by
  obtain ⟨ha, hsym, hskew⟩ := directed_sq_eq hQ
  let a : ℝ := 1 - Q 0 0
  let b : ℝ := (1 + 2 * Q 0 0 - Q.trace) / 2
  let c : ℝ := (1 + Q.trace) / 2
  let d : ℝ := a + b
  let k : ℝ := (1 + w) / 2
  let q : ℝ := k * (v / u) ^ 2
  change Q.trace ≤ (3 * q - 1) / (1 + q)
  change symmetricDirectedSq Q = a * b at hsym
  change skewDirectedSq Q = a * c at hskew
  have hu2 : 0 < u ^ 2 := pow_pos hu _
  have ha0 : 0 ≤ a := sub_nonneg.mpr (abs_le.mp ha).2
  have hab : 0 < a * b := lt_of_lt_of_le hu2 (hs.trans_eq hsym)
  have ha' : 0 < a := lt_of_le_of_ne ha0 (by
    intro h
    rw [← h, zero_mul] at hab
    exact (lt_irrefl 0) hab)
  have hb : 0 < b := pos_of_mul_pos_right hab ha'.le
  have hskew_nonneg : 0 ≤ skewDirectedSq Q := by unfold skewDirectedSq; positivity
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_right (hskew ▸ hskew_nonneg) ha'
  have hd : 0 < d := add_pos ha' hb
  have hdc : d + c = 2 := by dsimp [d, a, b, c]; ring
  have hd2 : d ≤ 2 := by linarith only [hdc, hc]
  have hd4 : d ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd2) (show 0 ≤ 2 + d by linarith only [hd])]
  have hdiff : (b - a) ^ 2 ≤ (w * d) ^ 2 := by
    have huD : d ^ 2 * u ^ 2 ≤ 4 * (a * b) :=
      calc
        d ^ 2 * u ^ 2 ≤ 4 * u ^ 2 := mul_le_mul_of_nonneg_right hd4 hu2.le
        _ ≤ 4 * (a * b) := mul_le_mul_of_nonneg_left (hs.trans_eq hsym) (by norm_num)
    have hwD := mul_le_mul_of_nonneg_left hwsq (sq_nonneg d)
    have hid : (b - a) ^ 2 = d ^ 2 - 4 * (a * b) := by dsimp [d]; ring
    nlinarith only [huD, hwD, hid]
  have hbk : b ≤ d * k := by
    have hstep : b - a ≤ w * d := by
      by_contra! hgt
      have hwd : 0 ≤ w * d := mul_nonneg hw hd.le
      have hp := mul_pos (sub_pos.mpr hgt) (show 0 < b - a + w * d by linarith only [hgt, hwd])
      nlinarith only [hdiff, hp]
    dsimp [k]
    calc
      b = (d + (b - a)) / 2 := by dsimp [d]; ring
      _ ≤ d * ((1 + w) / 2) := by linarith only [hstep]
  have hratio : c * u ^ 2 ≤ d * k * v ^ 2 :=
    calc
      c * u ^ 2 ≤ c * (a * b) := mul_le_mul_of_nonneg_left (hs.trans_eq hsym) hc
      _ = b * (a * c) := by ring
      _ ≤ b * v ^ 2 := mul_le_mul_of_nonneg_left (hskew.symm.trans_le hk) hb.le
      _ ≤ d * k * v ^ 2 := mul_le_mul_of_nonneg_right hbk (sq_nonneg _)
  have hqd : (q * d) * u ^ 2 = d * k * v ^ 2 := by
    dsimp [q]
    field_simp
  have hcq : c ≤ q * d := le_of_mul_le_mul_right (hratio.trans_eq hqd.symm) hu2
  have hq : 0 ≤ q := by dsimp [q, k]; positivity
  apply (le_div_iff₀ (by linarith only [hq] : 0 < 1 + q)).mpr
  have hc' : c = (1 + Q.trace) / 2 := rfl
  have hd' : d = (3 - Q.trace) / 2 := by dsimp [d, a, b]; ring
  rw [hc', hd'] at hcq
  nlinarith only [hcq]

/-- Sign normalization and trace-error transfer for an orthogonal polar factor.
The input error estimate and the two directed bounds on O come from the caller. -/
theorem abs_trace_ge_of_polar_error {O M : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1)
    {u v w e : ℝ} (hu : 0 < u) (hs : u ^ 2 ≤ symmetricDirectedSq O) (hk : skewDirectedSq O ≤ v ^ 2)
    (hw : 0 ≤ w) (hwsq : 1 - u ^ 2 ≤ w ^ 2)
    (he : |M.trace - O.trace| ≤ e) :
    let q := ((1 + w) / 2) * (v / u) ^ 2
    (1 - 3 * q) / (1 + q) - e ≤ |M.trace| := by
  let q := ((1 + w) / 2) * (v / u) ^ 2
  change (1 - 3 * q) / (1 + q) - e ≤ |M.trace|
  have hdet := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hsign : O.det = 1 ∨ O.det = -1 := by
    have h : (O.det - 1) * (O.det + 1) = 0 := by nlinarith only [hdet]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have hQ : (O.det • O) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      symmetricDirectedSq (O.det • O) = symmetricDirectedSq O ∧
      skewDirectedSq (O.det • O) = skewDirectedSq O ∧
      |(O.det • O).trace| = |O.trace| := by
    rcases hsign with h | h
    · rw [h, one_smul]
      exact ⟨Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr hO, h⟩, rfl, rfl, rfl⟩
    · rw [h, neg_one_smul]
      refine ⟨Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩, ?_, ?_, ?_⟩
      · simpa only [Matrix.transpose_neg, neg_mul_neg] using hO
      · norm_num [Matrix.det_neg, h]
      · simp only [symmetricDirectedSq, Matrix.neg_apply]
        ring
      · simp only [skewDirectedSq, Matrix.neg_apply]
        ring
      · rw [Matrix.trace_neg, abs_neg]
  obtain ⟨hQ, hsym, hskew, habs⟩ := hQ
  have hbound : (O.det • O).trace ≤ (3 * q - 1) / (1 + q) :=
    trace_le_of_directed_sq hQ hu (hs.trans_eq hsym.symm) (hskew.trans_le hk) hw hwsq
  have hneg := (neg_abs_le (O.det • O).trace).trans hbound
  rw [habs] at hneg
  have hreverse : (1 - 3 * q) / (1 + q) = -((3 * q - 1) / (1 + q)) := by
    rw [← neg_div]
    congr 1
    ring
  have herr : |O.trace| ≤ |M.trace| + e := by
    calc
      |O.trace| = |M.trace + (O.trace - M.trace)| := by congr 1; ring
      _ ≤ |M.trace| + |O.trace - M.trace| := abs_add_le _ _
      _ ≤ |M.trace| + e := by rw [abs_sub_comm O.trace M.trace]; exact add_le_add_right he _
  rw [hreverse]
  linarith only [hneg, herr]

end D5.S3.Geometry.Rotations.SO3DirectedTrace
