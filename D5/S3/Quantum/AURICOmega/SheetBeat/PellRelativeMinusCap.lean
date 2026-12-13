/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The comoving Pell step preserves the positive chart with a row-dependent cap. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The relative-minus cap for one Pell pinch and square

The comoving matrix step preserves the positive chart and sends a common bound
on the two relative minus coordinates to the row-dependent cap.
-/

set_option warningAsError true
set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

noncomputable section

def mobius (e x : ℚ) : ℚ := (e + x) / (1 + e * x)

private theorem mobius_abs_le {e x M : ℚ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hM : 0 ≤ M) (hM₁ : M < 1) (hx : |x| ≤ M) :
    |mobius e x| ≤ mobius e M := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have heM : e * M < 1 := (mul_le_of_le_one_left hM he₁).trans_lt hM₁
  have hdx : 0 < 1 + e * x := by
    linarith only [heM, mul_le_mul_of_nonneg_left hl he]
  have hdM : 0 < 1 + e * M := by positivity
  have he_sq : 0 ≤ 1 - e ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr he₁) (show 0 ≤ 1 + e by positivity)]
  have hMx : 0 ≤ 1 + M * x := by
    have hM_sq := mul_lt_mul_of_pos_left hM₁ (show 0 < 1 + M by positivity)
    linarith only [mul_le_mul_of_nonneg_left hl hM, show M * M < 1 by nlinarith only [hM_sq]]
  apply abs_le.mpr
  constructor
  · rw [mobius, mobius, ← neg_div]
    apply (div_le_div_iff₀ hdM hdx).2
    have hxM : 0 ≤ x + M := by linarith only [hl]
    have heSq : 0 ≤ 1 + e ^ 2 := by positivity
    nlinarith only [mul_nonneg hxM heSq, mul_nonneg he hMx]
  · rw [mobius, mobius]
    apply (div_le_div_iff₀ hdx hdM).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) he_sq]

/-- The normalized square sends a shared bound on the pinched minus coordinates
to its square. The ratio (G = K/V) is formed before the square. -/
private theorem square_relativeMinusCap {U V J G q : ℚ} (hJ₀ : 0 ≤ J) (hJ : J ≤ q)
    (hG : |G| ≤ q) :
    let t' := (J ^ 2 + G ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)
    0 ≤ t' ∧ t' ≤ q ^ 2 ∧ |J * G| ≤ q ^ 2 := by
  dsimp
  have hq := hJ₀.trans hJ
  have hJ_sq := pow_le_pow_left₀ hJ₀ hJ 2
  have hG_sq : G ^ 2 ≤ q ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg G) hG 2
  have hden : 0 < 1 + U ^ 2 + V ^ 2 := by positivity
  refine ⟨by positivity, (div_le_iff₀ hden).2 ?_, ?_⟩
  · nlinarith only [hJ_sq, mul_le_mul_of_nonneg_right hG_sq (sq_nonneg V),
      mul_nonneg (sq_nonneg q) (sq_nonneg U)]
  · rw [abs_mul, abs_of_nonneg hJ₀, pow_two]
    exact mul_le_mul hJ hG (abs_nonneg _) hq

/-- The two side-row signs have the same cap. -/
private theorem side_relativeMinusCap {e U V t h M : ℚ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (ht₀ : 0 ≤ t) (ht : t ≤ M) (hh : |h| ≤ M) (hM₁ : M < 1) :
    let J := mobius e t
    let G := mobius e h
    let q := mobius e M
    let t' := (J ^ 2 + G ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)
    0 ≤ t' ∧ t' ≤ q ^ 2 ∧ |J * G| ≤ q ^ 2 := by
  have hJ₀ : 0 ≤ mobius e t := by unfold mobius; positivity
  have hM := ht₀.trans ht
  exact square_relativeMinusCap hJ₀
    (by simpa [abs_of_nonneg ht₀, abs_of_nonneg hJ₀] using
      mobius_abs_le he he₁ hM hM₁ (show |t| ≤ M by rwa [abs_of_nonneg ht₀]))
    (mobius_abs_le he he₁ hM hM₁ hh)

/-- Projective coordinates in the positive plus chart.
The fourth coordinate is the relative minus coordinate `h = d / v`. -/
structure Chart where
  u : ℚ
  v : ℚ
  t : ℚ
  h : ℚ

/-- Positivity of the plus coordinates and a shared cap on the minus coordinates. -/
def HasCap (M : ℚ) (p : Chart) : Prop :=
  0 < p.u ∧ 0 < p.v ∧ 0 ≤ p.t ∧ p.t ≤ M ∧ |p.h| ≤ M

/-- Book rows 1, 2, 3 correspond to indices 0, 1, 2. -/
private def sideSign (r : Fin 3) : ℚ := if r = 0 then 1 else -1

def retentionParameter (c : ℚ) : ℚ := (1 - c) / (1 + c)

/-- The two side pinches share a formula with their respective sign. -/
private def sidePinch (e sign : ℚ) (p : Chart) : Chart :=
  ⟨(1 - e) * p.u / (1 + e * p.t), (1 + e * (sign * p.h)) * p.v / (1 + e * p.t),
    mobius e p.t, sign * mobius e (sign * p.h)⟩

/-- The center pinch scales the plus difference and preserves its relative minus. -/
private def pinch (c : ℚ) (r : Fin 3) (p : Chart) : Chart :=
  if r = 2 then ⟨p.u, c * p.v, p.t, p.h⟩ else sidePinch (retentionParameter c) (sideSign r) p

/-- Projective squaring, with the pinched minus difference equal to `p.h * p.v`. -/
private def squareChart (p : Chart) : Chart :=
  let N := 1 + p.u ^ 2 + p.v ^ 2
  ⟨2 * p.u / N, 2 * p.v / N, (p.t ^ 2 + p.h ^ 2 * p.v ^ 2) / N, p.t * p.h⟩

private def step (c : ℚ) (r : Fin 3) (p : Chart) : Chart := squareChart (pinch c r p)

/-- The cap immediately after one row. -/
def rowCap (c : ℚ) (r : Fin 3) (M : ℚ) : ℚ :=
  if r = 2 then M ^ 2 else mobius (retentionParameter c) M ^ 2

/-- Both signed side rows and the center row preserve the positive chart and
send the shared cap to the exact row-dependent upper bound. -/
private theorem step_relativeMinusCap (r : Fin 3) {c M : ℚ} {p : Chart}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hM₁ : M < 1) (hp : HasCap M p) :
    HasCap (rowCap c r M) (step c r p) := by
  obtain ⟨hu, hv, ht₀, ht, hh⟩ := hp
  by_cases hr : r = 2
  · simp only [HasCap, step, pinch, rowCap, hr, ite_true, squareChart]
    exact ⟨by positivity, by positivity, square_relativeMinusCap ht₀ ht hh⟩
  · simp only [HasCap, step, pinch, rowCap, hr, ite_false, sidePinch, squareChart]
    let e := retentionParameter c
    let sign := sideSign r
    have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr hc₁) (by positivity)
    have he₁ : e < 1 := (div_lt_one (show 0 < 1 + c by positivity)).2 (by linarith)
    have hs : |sign| = 1 := by by_cases hs : r = 0 <;> simp [sign, sideSign, hs]
    have hsh : |sign * p.h| ≤ M := by simpa [abs_mul, hs] using hh
    have hM : 0 ≤ M := ht₀.trans ht
    have heM : e * M < 1 := (mul_le_of_le_one_left hM he₁.le).trans_lt hM₁
    have hV : 0 < 1 + e * (sign * p.h) := by
      linarith only [heM, mul_le_mul_of_nonneg_left (abs_le.mp hsh).1 he]
    have hU : 0 < 1 - e := sub_pos.mpr he₁
    have hD : 0 < 1 + e * p.t := by positivity
    have hPlusU : 0 < (1 - e) * p.u / (1 + e * p.t) := by positivity
    have hPlusV : 0 < (1 + e * (sign * p.h)) * p.v / (1 + e * p.t) := by positivity
    change HasCap (mobius e M ^ 2) (squareChart (sidePinch e sign p))
    refine ⟨by dsimp [squareChart, sidePinch]; positivity,
      by dsimp [squareChart, sidePinch]; positivity, ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := side_relativeMinusCap
      (U := (1 - e) * p.u / (1 + e * p.t))
      (V := (1 + e * (sign * p.h)) * p.v / (1 + e * p.t))
      he he₁.le ht₀ ht hsh hM₁
    have hs_sq : sign ^ 2 = 1 := by by_cases hs : r = 0 <;> norm_num [sign, sideSign, hs]
    dsimp [squareChart, sidePinch]
    rw [show (sign * mobius e (sign * p.h)) ^ 2 = mobius e (sign * p.h) ^ 2 by
      rw [mul_pow, hs_sq, one_mul]]
    refine ⟨h₀, h₁, ?_⟩
    simpa only [abs_mul, hs, one_mul] using h₂

/-- Square a payload and divide the result by its trace. -/
def normalizedSquare (Y : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  ((Y * Y).trace)⁻¹ • (Y * Y)

structure Coefficients where
  w : ℚ
  x : ℚ
  a : ℚ
  b : ℚ
  z : ℚ

namespace Coefficients

/-- The Pell payload in the frozen matrix square, with arbitrary common scale. -/
def payload (p : Coefficients) : Matrix (Fin 4) (Fin 4) ℚ :=
  p.w • 1 + p.x • (square 2 0 + square 2 1) + p.a • square 0 2 -
    p.b • square 1 2 + p.z • square 2 2

def chart (p : Coefficients) : Chart :=
  ⟨2 * p.x / (p.w + p.z), (p.a + p.b) / (p.w + p.z),
    (p.w - p.z) / (p.w + p.z), (p.a - p.b) / (p.a + p.b)⟩

private def pinch (c : ℚ) (r : Fin 3) (p : Coefficients) : Coefficients :=
  ⟨p.w, if r = 2 then p.x else c * p.x, if r = 0 then p.a else c * p.a,
    if r = 1 then p.b else c * p.b, if r = 2 then p.z else c * p.z⟩

private def squared (p : Coefficients) : Coefficients :=
  ⟨p.w ^ 2 + 2 * p.x ^ 2 + p.a ^ 2 + p.b ^ 2 + p.z ^ 2, 2 * (p.w + p.z) * p.x,
    2 * (p.w * p.a + p.z * p.b), 2 * (p.w * p.b + p.z * p.a),
    2 * (p.w * p.z + p.x ^ 2 + p.a * p.b)⟩

private def scale (s : ℚ) (p : Coefficients) : Coefficients :=
  ⟨s * p.w, s * p.x, s * p.a, s * p.b, s * p.z⟩

/-- The coefficients after one comoving pinch and trace-normalized square. -/
def step (c : ℚ) (r : Fin 3) (p : Coefficients) : Coefficients :=
  let q := (p.pinch c r).squared
  q.scale (4 * q.w)⁻¹

set_option maxHeartbeats 2000000 in
-- Expanding the three pinches into matrix entries requires repeated ring normalization.
private theorem frameDephase_payload (c : ℚ) (r : Fin 3) (p : Coefficients) :
    frameDephase c r p.payload = (p.pinch c r).payload := by
  rw [frameDephase_eq]
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [frameProj, payload, pinch, square, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.one_apply] <;> ring

set_option maxHeartbeats 2000000 in
-- The entrywise matrix square normalizes a polynomial in each of the sixteen entries.
private theorem payload_sq (p : Coefficients) : p.payload * p.payload = p.squared.payload := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [payload, squared, square, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem smul_payload (s : ℚ) (p : Coefficients) :
    s • p.payload = (p.scale s).payload := by
  simp only [payload, scale, smul_add, smul_sub, smul_smul]

private theorem trace_payload (p : Coefficients) : p.payload.trace = 4 * p.w := by
  simp [payload, Matrix.trace, square, Fin.sum_univ_four]
  ring

private theorem normalizedSquare_frameDephase_payload (c : ℚ) (r : Fin 3) (p : Coefficients) :
    normalizedSquare (frameDephase c r p.payload) = (p.step c r).payload := by
  rw [frameDephase_payload, normalizedSquare, payload_sq, trace_payload, smul_payload]
  rfl

private theorem chart_scale {s : ℚ} (p : Coefficients) (hs : s ≠ 0) :
    (p.scale s).chart = p.chart := by
  simp only [chart, scale, ← mul_add, ← mul_sub, show 2 * (s * p.x) = s * (2 * p.x) by ring]
  simp only [mul_div_mul_left _ _ hs]

private theorem chart_squared {p : Coefficients} (hP : 0 < p.w + p.z)
    (hS : 0 < p.a + p.b) :
    p.squared.chart = PellRelativeMinusCap.squareChart p.chart := by
  have hPlus : p.squared.w + p.squared.z = (p.w + p.z) ^ 2 + (2 * p.x) ^ 2 + (p.a + p.b) ^ 2 := by
    simp only [squared]
    ring
  have hMinus : p.squared.w - p.squared.z = (p.w - p.z) ^ 2 + (p.a - p.b) ^ 2 := by
    simp only [squared]
    ring
  have hSum : p.squared.a + p.squared.b = 2 * (p.w + p.z) * (p.a + p.b) := by
    simp only [squared]
    ring
  have hDiff : p.squared.a - p.squared.b = 2 * (p.w - p.z) * (p.a - p.b) := by
    simp only [squared]
    ring
  have hN : 0 < 1 + (2 * p.x / (p.w + p.z)) ^ 2 + ((p.a + p.b) / (p.w + p.z)) ^ 2 :=
    by positivity
  have hPlusPos : 0 < (p.w + p.z) ^ 2 + (2 * p.x) ^ 2 + (p.a + p.b) ^ 2 := by positivity
  unfold chart PellRelativeMinusCap.squareChart
  rw [hPlus, hMinus, hSum, hDiff]
  congr 1 <;> simp only [squared] <;>
    field_simp [hP.ne', hS.ne', hN.ne', hPlusPos.ne']

private theorem chart_pinch {c : ℚ} (r : Fin 3) {p : Coefficients}
    (hc : 0 < c) (hw : 0 < p.w) (hz : 0 ≤ p.z) (ha : 0 < p.a) (hb : 0 < p.b) :
    (p.pinch c r).chart = PellRelativeMinusCap.pinch c r p.chart := by
  have hC : 0 < 1 + c := by positivity
  have hP : 0 < p.w + p.z := by positivity
  have hPc : 0 < p.w + c * p.z := by positivity
  have hS : 0 < p.a + p.b := by positivity
  have hS₀ : 0 < p.a + c * p.b := by positivity
  have hS₁ : 0 < c * p.a + p.b := by positivity
  have hD : 1 + (1 - c) / (1 + c) * ((p.w - p.z) / (p.w + p.z)) =
      2 * (p.w + c * p.z) / ((1 + c) * (p.w + p.z)) := by
    field_simp [hC.ne', hP.ne']
    ring
  have hG₀ : 1 + (1 - c) / (1 + c) * ((p.a - p.b) / (p.a + p.b)) =
      2 * (p.a + c * p.b) / ((1 + c) * (p.a + p.b)) := by
    field_simp [hC.ne', hS.ne']
    ring
  have hG₁ : 1 + (1 - c) / (1 + c) * (-((p.a - p.b) / (p.a + p.b))) =
      2 * (c * p.a + p.b) / ((1 + c) * (p.a + p.b)) := by
    field_simp [hC.ne', hS.ne']
    ring
  have hRows : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide
  rcases hRows with rfl | rfl | rfl <;>
    simp only [pinch, chart, PellRelativeMinusCap.pinch, PellRelativeMinusCap.sidePinch,
      PellRelativeMinusCap.sideSign, PellRelativeMinusCap.retentionParameter,
      PellRelativeMinusCap.mobius, Fin.reduceEq, ite_true, ite_false, one_mul, neg_one_mul]
  · simp only [hD, hG₀]
    congr 1 <;> field_simp [hC.ne', hP.ne', hPc.ne', hS.ne', hS₀.ne'] <;> ring
  · simp only [hD, hG₁]
    congr 1 <;> field_simp [hC.ne', hP.ne', hPc.ne', hS.ne', hS₁.ne'] <;> ring
  · rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hc.ne']
    simp only [mul_div_assoc]

/-- The frozen coefficient step induces the exact projective map in the positive chart. -/
private theorem step_chart {c : ℚ} (r : Fin 3) {p : Coefficients}
    (hc : 0 < c) (hw : 0 < p.w) (hz : 0 ≤ p.z) (ha : 0 < p.a) (hb : 0 < p.b) :
    (p.step c r).chart = PellRelativeMinusCap.step c r p.chart := by
  have hP : 0 < (p.pinch c r).w + (p.pinch c r).z := by
    unfold pinch
    split <;> positivity
  have hS : 0 < (p.pinch c r).a + (p.pinch c r).b := by
    unfold pinch
    split <;> split <;> positivity
  have hTrace : 0 < 4 * (p.pinch c r).squared.w := by
    dsimp [squared, pinch]
    positivity
  unfold step PellRelativeMinusCap.step
  rw [chart_scale _ (inv_ne_zero hTrace.ne'), chart_squared hP hS, chart_pinch r hc hw hz ha hb]

end Coefficients

/-- The row-dependent cap holds on the coefficients representing the actual
normalized matrix step. The input cap supplies positivity of both side coefficients. -/
theorem frameDephase_normalizedSquare_relativeMinusCap (r : Fin 3) {c M : ℚ}
    {p : Coefficients} (hc : 0 < c) (hc₁ : c ≤ 1) (hM : M < 1)
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (hp : HasCap M p.chart) :
    normalizedSquare (frameDephase c r p.payload) = (p.step c r).payload ∧
      HasCap (rowCap c r M) (p.step c r).chart := by
  have hP : 0 < p.w + p.z := by positivity
  have hS : 0 < p.a + p.b := (div_pos_iff_of_pos_right hP).mp hp.2.1
  have hRel : |(p.a - p.b) / (p.a + p.b)| < 1 := hp.2.2.2.2.trans_lt hM
  have ha : 0 < p.a := by
    have h := (lt_div_iff₀ hS).mp (abs_lt.mp hRel).1
    linarith only [h]
  have hb : 0 < p.b := by
    have h := (div_lt_iff₀ hS).mp (abs_lt.mp hRel).2
    linarith only [h]
  refine ⟨Coefficients.normalizedSquare_frameDephase_payload c r p, ?_⟩
  rw [Coefficients.step_chart r hc hw hz ha hb]
  exact PellRelativeMinusCap.step_relativeMinusCap r hc hc₁ hM hp


end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
