/- GID: D5/S3/Analytic/Asymptotics/MeasurementShellScreens
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/MeasurementShellScreens
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two symmetric optical kicks certify the sharp three-screen calibration. -/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three area screens recover the outgoing derivative in the free optical
model. Two positive-area optical paths establish the exact uncertainty. -/

namespace MeasurementShellScreens

/-- The signed area of a two-dimensional screen in free propagation. -/
noncomputable def screenArea (K : Matrix (Fin 2) (Fin 2) ℝ) (A t : ℝ) : ℝ :=
  A * (1 + t • K).det

/-- Derivative at the first of three screen readings by quadratic interpolation. -/
noncomputable def readDerivative (x H A0 Ax AH : ℝ) : ℝ :=
  -(H+x)/(H*x)*A0 + H/(x*(H-x))*Ax - x/(H*(H-x))*AH

private theorem readDerivative_quadratic (x H a b c : ℝ) (hx : 0 < x) (hH : x < H) :
    readDerivative x H a (a+b*x+c*x^2) (a+b*H+c*H^2) = b := by
  have hh : 0 < H := hx.trans hH
  have hd : 0 < H-x := sub_pos.mpr hH
  dsimp only [readDerivative]
  field_simp [hx.ne',hh.ne',hd.ne']
  ring

private theorem area_eq (K : Matrix (Fin 2) (Fin 2) ℝ) (A t : ℝ) :
    A * (1 + t • K).det = A + (A * K.trace) * t + (A * K.det) * t^2 := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

private theorem thin_kick_area_recovery (K : Matrix (Fin 2) (Fin 2) ℝ) (A x H : ℝ)
    (hx : 0 < x) (hH : x < H) :
    let area := fun t : ℝ => A * (1 + t • K).det
    let estimate := -(H+x)/(H*x)*area 0 + H/(x*(H-x))*area x - x/(H*(H-x))*area H
    HasDerivAt area (A * K.trace) 0 ∧ estimate = A * K.trace := by
  let area := fun t : ℝ => A * (1 + t • K).det
  have ha := area_eq K A
  change HasDerivAt area (A * K.trace) 0 ∧ readDerivative x H (area 0) (area x) (area H) = _
  constructor
  · rw [show area = fun t => A + (A*K.trace)*t+(A*K.det)*t^2 from funext ha]
    have hlin : HasDerivAt (fun t : ℝ => (A*K.trace)*t) (A*K.trace) 0 := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id (0 : ℝ)).const_mul (A*K.trace)
    have hquad : HasDerivAt (fun t : ℝ => (A*K.det)*t^2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (A*K.det)
    have h := HasDerivAt.add (HasDerivAt.add (hasDerivAt_const (0 : ℝ) A) hlin) hquad
    convert h using 1
    simp
  · have ha0 : area 0 = A := by
      change A * (1 + (0 : ℝ) • K).det = A
      simp
    have hax : area x = A + (A*K.trace)*x+(A*K.det)*x^2 := ha x
    have haH : area H = A + (A*K.trace)*H+(A*K.det)*H^2 := ha H
    rw [ha0, hax, haH]
    exact readDerivative_quadratic x H A (A*K.trace) (A*K.det) hx hH

private theorem three_screen_error (x H ε : ℝ) (hx : 0 < x) (hH : x < H) (hε : 0 ≤ ε) :
    let B := 2*H*ε/(x*(H-x))
    (∀ e0 ex eH : ℝ, |e0| ≤ ε → |ex| ≤ ε → |eH| ≤ ε →
      |-(H+x)/(H*x)*e0 + H/(x*(H-x))*ex - x/(H*(H-x))*eH| ≤ B) ∧
    8*ε/H ≤ B ∧
    (0 < ε → (B = 8*ε/H ↔ x = H/2)) := by
  let B := 2*H*ε/(x*(H-x))
  have hh : 0 < H := hx.trans hH
  have hd : 0 < H-x := sub_pos.mpr hH
  have hxh : 0 < x*(H-x) := mul_pos hx hd
  have h8 : 8 * x * (H-x) ≤ 2*H^2 := by nlinarith only [sq_nonneg (H-2*x)]
  have hB : 8*ε/H ≤ B := by
    apply (div_le_div_iff₀ hh hxh).mpr
    have hm := mul_le_mul_of_nonneg_right h8 hε
    calc
      8*ε*(x*(H-x)) = (8*x*(H-x))*ε := by ring
      _ ≤ (2*H^2)*ε := hm
      _ = 2*H*ε*H := by ring
  refine ⟨?_, hB, ?_⟩
  · intro e0 ex eH he0 hex heH
    have ha : 0 ≤ (H+x)/(H*x) := div_nonneg (by positivity) (mul_nonneg hh.le hx.le)
    have hb : 0 ≤ H/(x*(H-x)) := div_nonneg hh.le hxh.le
    have hc : 0 ≤ x/(H*(H-x)) := div_nonneg hx.le (mul_nonneg hh.le hd.le)
    calc
      _ ≤ (H+x)/(H*x)*|e0| + H/(x*(H-x))*|ex| + x/(H*(H-x))*|eH| := by
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul (x/(H*(H-x))), abs_of_nonneg hc]
        apply add_le_add_left
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (show 0 ≤ H+x by positivity),
            abs_of_nonneg (mul_nonneg hh.le hx.le), abs_mul, abs_of_nonneg hb])
      _ ≤ (H+x)/(H*x)*ε + H/(x*(H-x))*ε + x/(H*(H-x))*ε :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left he0 ha)
          (mul_le_mul_of_nonneg_left hex hb)) (mul_le_mul_of_nonneg_left heH hc)
      _ = B := by
        dsimp only [B]
        field_simp [hx.ne',hh.ne',hd.ne']
        ring
  · intro hεpos
    change B = 8*ε/H ↔ x = H/2
    constructor
    · intro heq
      have h := (div_eq_div_iff hxh.ne' hh.ne').mp heq
      have he : (2*(H-2*x)^2)*ε = 0 := by
        linear_combination h
      have hsq : 2*(H-2*x)^2 = 0 := (mul_eq_zero.mp he).resolve_right hεpos.ne'
      nlinarith only [hsq, sq_nonneg (H-2*x)]
    · intro he
      apply (div_eq_div_iff hxh.ne' hh.ne').mpr
      rw [he]
      ring

/-- Two symmetric kicks have positive areas up to the last screen, identical
allowed readouts, and derivative gap twice the sharp error radius. -/
private theorem three_screen_indistinguishable (x H ε : ℝ)
    (hx : 0 < x) (hH : x < H) (hε : 0 ≤ ε) :
    let B := 2 * H * ε / (x * (H - x))
    ∃ Kplus Kminus : Matrix (Fin 2) (Fin 2) ℝ, ∃ Aplus Aminus : ℝ,
      0 < Aplus ∧ 0 < Aminus ∧ Kplus.IsSymm ∧ Kminus.IsSymm ∧
      let aplus := fun t : ℝ => Aplus * (1 + t • Kplus).det
      let aminus := fun t : ℝ => Aminus * (1 + t • Kminus).det
      (∀ t, 0 ≤ t → t ≤ H → 0 < aplus t ∧ 0 < aminus t) ∧
      (aplus 0 + ε = 1 + ε ∧ aplus x - ε = 1 + 3 * ε ∧ aplus H + ε = 1 + ε) ∧
      (aminus 0 - ε = 1 + ε ∧ aminus x + ε = 1 + 3 * ε ∧ aminus H - ε = 1 + ε) ∧
      Aplus * Kplus.trace - Aminus * Kminus.trace = 2 * B ∧
      ∀ estimate : ℝ → ℝ → ℝ → ℝ,
        let value := estimate (1 + ε) (1 + 3 * ε) (1 + ε)
        B ≤ max |value - Aplus * Kplus.trace| |value - Aminus * Kminus.trace| := by
  let d := x * (H - x)
  let C := 4 * ε / d
  let s := C * H
  let D := Real.sqrt (s ^ 2 + 4 * C)
  let a := (s + D) / 2
  let b := (s - D) / 2
  let B := 2 * H * ε / (x * (H - x))
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hd : 0 < d := mul_pos hx (sub_pos.mpr hH)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) hε) hd.le
  have hD : D ^ 2 = s ^ 2 + 4 * C := Real.sq_sqrt (by
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hC))
  have hTr : K.trace = s := by
    rw [Matrix.trace_fin_two]
    change a + b = s
    dsimp only [a, b]
    ring
  have hDet : K.det = -C := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    change a * b = -C
    dsimp only [a, b]
    nlinarith only [hD]
  have harea (t : ℝ) : (1 + t • K).det = 1 + C * t * (H - t) := by
    have h := area_eq K 1 t
    rw [one_mul, one_mul, one_mul, hTr, hDet] at h
    rw [h]
    dsimp only [s]
    ring
  have hmid : C * x * (H-x) = 4 * ε := by
    calc
      C * x * (H - x) = C * d := by dsimp only [d]; ring
      _ = _ := div_mul_cancel₀ _ hd.ne'
  have hsB : s = 2 * B := by
    dsimp only [s, C, B, d]
    ring
  have hgap : 1 * K.trace - (1 + 2 * ε) * (0 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * B := by
    rw [hTr, Matrix.trace_zero]
    simpa only [one_mul, mul_zero, sub_zero] using hsB
  refine ⟨K, 0, 1, 1 + 2 * ε, one_pos, by linarith only [hε],
    Matrix.isSymm_diagonal _, Matrix.isSymm_zero, ?_, ?_, ?_, hgap, ?_⟩
  · intro t ht0 htH
    simp only [one_mul, harea, smul_zero, add_zero, Matrix.det_one, mul_one]
    have hpos := mul_nonneg (mul_nonneg hC ht0) (sub_nonneg.mpr htH)
    exact ⟨by linarith only [hpos], by linarith only [hε]⟩
  · simp only [one_mul, harea, mul_zero, zero_mul, sub_self, add_zero, hmid]
    constructor
    · trivial
    · constructor <;> first | ring | trivial
  · simp only [smul_zero, add_zero, Matrix.det_one, mul_one]
    constructor
    · ring
    · constructor <;> ring
  · intro estimate value
    let Eplus := |value - 1 * K.trace|
    let Eminus := |value - (1 + 2 * ε) * (0 : Matrix (Fin 2) (Fin 2) ℝ).trace|
    change B ≤ max Eplus Eminus
    have hupper := (neg_le_abs (value - 1 * K.trace)).trans (le_max_left Eplus Eminus)
    have hlower := (le_abs_self
      (value - (1 + 2 * ε) * (0 : Matrix (Fin 2) (Fin 2) ℝ).trace)).trans
        (le_max_right Eplus Eminus)
    linarith only [hgap, hupper, hlower]

/-- Recover the outgoing area derivative from three noisy readings. The
displayed radius is optimal among all estimators even for symmetric kicks
with positive area throughout the window. Positive readout error gives a
unique optimal middle screen. -/
theorem sharp_three_screen_calibration (x H ε : ℝ) (hx : 0 < x) (hH : x < H) (hε : 0 ≤ ε) :
    let middle := H / 2
    let B := 2 * H * ε / (x * (H - x))
    (∀ (K : Matrix (Fin 2) (Fin 2) ℝ) (A e0 ex eH : ℝ),
      |e0| ≤ ε → |ex| ≤ ε → |eH| ≤ ε →
      let area := screenArea K A
      HasDerivAt area (A * K.trace) 0 ∧
      |readDerivative x H (area 0 + e0) (area x + ex) (area H + eH) - A * K.trace| ≤ B) ∧
    8 * ε / H ≤ B ∧
    (0 < ε → (B = 8 * ε / H ↔ x = middle)) ∧
    ∃ Kplus Kminus : Matrix (Fin 2) (Fin 2) ℝ, ∃ Aplus Aminus : ℝ,
      0 < Aplus ∧ 0 < Aminus ∧ Kplus.IsSymm ∧ Kminus.IsSymm ∧
      let aplus := screenArea Kplus Aplus
      let aminus := screenArea Kminus Aminus
      (∀ t, 0 ≤ t → t ≤ H → 0 < aplus t ∧ 0 < aminus t) ∧
      (aplus 0 + ε = 1 + ε ∧ aplus x - ε = 1 + 3 * ε ∧ aplus H + ε = 1 + ε) ∧
      (aminus 0 - ε = 1 + ε ∧ aminus x + ε = 1 + 3 * ε ∧ aminus H - ε = 1 + ε) ∧
      Aplus * Kplus.trace - Aminus * Kminus.trace = 2 * B ∧
      ∀ estimate : ℝ → ℝ → ℝ → ℝ,
        let value := estimate (1 + ε) (1 + 3 * ε) (1 + ε)
        B ≤ max |value - Aplus * Kplus.trace| |value - Aminus * Kminus.trace| := by
  obtain ⟨herror, hminimum, hmiddle⟩ := three_screen_error x H ε hx hH hε
  refine ⟨?_, hminimum, hmiddle, three_screen_indistinguishable x H ε hx hH hε⟩
  intro K A e0 ex eH he0 hex heH
  let area := screenArea K A
  obtain ⟨hderiv, hexact⟩ := thin_kick_area_recovery K A x H hx hH
  refine ⟨hderiv, ?_⟩
  change readDerivative x H (area 0) (area x) (area H) = A * K.trace at hexact
  change |readDerivative x H (area 0 + e0) (area x + ex) (area H + eH) - A * K.trace| ≤ _
  rw [← hexact]
  convert herror e0 ex eH he0 hex heH using 1
  congr 1
  unfold readDerivative
  ring

end MeasurementShellScreens
