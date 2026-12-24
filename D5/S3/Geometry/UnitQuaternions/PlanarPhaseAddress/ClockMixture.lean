/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The three zero-clock preparations on the six-cell angular contrast. -/
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockBranchLaw
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Basic
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AreaReader
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
/-! A common phase reference cancels from the two-port product. The three
preparations retain both actual signed ordinates, reverse one sign, or redraw
independently. Calibration uses the jumps or six finite contrast measurements. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators ComplexConjugate
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability (node)

def relativePhase (cell : Cell) : ℂ := node (observed 0 cell) * conj (node (observed 3 cell))

private def rationalRe (cell : Cell) : ℚ :=
  let a := phaseCoordinates (observed 0 cell)
  let b := phaseCoordinates (observed 3 cell)
  a.1*b.1 + a.2*b.2

private def rationalIm (cell : Cell) : ℚ :=
  let a := phaseCoordinates (observed 0 cell)
  let b := phaseCoordinates (observed 3 cell)
  a.2*b.1 - a.1*b.2

private theorem relativePhase_coordinates (cell : Cell) :
    (relativePhase cell).re = rationalRe cell ∧ (relativePhase cell).im = rationalIm cell := by
  constructor
  · simp [relativePhase, node, rationalRe, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  · simp [relativePhase, node, rationalIm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
  (Interior Row Column cellChange readout_cellChange)

private def signedCell (cell : Cell) : ℤ :=
  (if cell.val = 205 then 1 else 0) + (if cell.val = 222 then 1 else 0) +
  (if cell.val = 236 then 1 else 0) - (if cell.val = 206 then 1 else 0) -
  (if cell.val = 220 then 1 else 0) - (if cell.val = 237 then 1 else 0)

/-- The six-cell movement in the frozen fixed-marginal chart. -/
noncomputable def cycleVariation (cell : Cell) : ℝ :=
  cellChange (fun r => witnessedDirection (rectangleIndex r))
    (cellIndex.symm cell).1 (cellIndex.symm cell).2

private theorem cycle_chart (g : Row) (h : Column) :
    cycleVariation (cellIndex (g,h)) =
      cellChange (fun r => witnessedDirection (rectangleIndex r)) g h := by
  simp only [cycleVariation, Equiv.symm_apply_apply]

/-- The source movement preserves the original row and column marginals. -/
private theorem cycle_marginals :
    (∀ g : Row, ∑ h : Column, cycleVariation (cellIndex (g,h)) = 0) ∧
    (∀ h : Column, ∑ g : Row, cycleVariation (cellIndex (g,h)) = 0) := by
  simp_rw [cycle_chart]
  exact Observability.fixed_marginals _

private def integerRectangle (r : Interior) (g : Row) (h : Column) : ℤ :=
  (if g.val = r.1.succ.val then 1 else 0) * (if h.val = r.2.succ.val then 1 else 0) -
  (if g.val = 0 then 1 else 0) * (if h.val = r.2.succ.val then 1 else 0) -
  (if g.val = r.1.succ.val then 1 else 0) * (if h.val = 0 then 1 else 0) +
  (if g.val = 0 then 1 else 0) * (if h.val = 0 then 1 else 0)

private theorem integerRectangle_cast (r : Interior) (g : Row) (h : Column) :
    (integerRectangle r g h : ℝ) = Observability.rectangle r g h := by
  simp only [integerRectangle, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ite,
    Int.cast_zero, Int.cast_one, Observability.rectangle, Fin.val_eq_val, Fin.val_eq_zero_iff]
  split_ifs <;> rfl

set_option maxRecDepth 8000 in
private theorem six_named_cells (g : Row) (h : Column) :
    cycleVariation (cellIndex (g,h)) = (signedCell (cellIndex (g,h)) : ℝ) := by
  rw [cycle_chart, cellChange]
  let term (j : Rectangle) := witnessedDirection j * Observability.rectangle (rectangleIndex.symm j) g h
  change (∑ r : Interior, term (rectangleIndex r)) = _
  rw [Equiv.sum_comp rectangleIndex term]
  simp only [term, witnessedDirection, add_mul, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have exactCells :
      integerRectangle (rectangleIndex.symm 150) g h - integerRectangle (rectangleIndex.symm 151) g h +
      integerRectangle (rectangleIndex.symm 163) g h - integerRectangle (rectangleIndex.symm 174) g h =
        signedCell (cellIndex (g,h)) := by
    revert g h
    decide +kernel
  rw [← integerRectangle_cast, ← integerRectangle_cast,
    ← integerRectangle_cast, ← integerRectangle_cast]
  exact_mod_cast exactCells

private theorem cycle_explicit (i : Cell) : cycleVariation i = (signedCell i : ℝ) := by
  obtain ⟨⟨g,h⟩, rfl⟩ := cellIndex.surjective i
  exact six_named_cells g h

def meanPhase (P : Cell → ℝ) : ℂ :=
  ∑ i, (P i : ℂ) * relativePhase i

private theorem coefficient_in_chart (r : Interior) :
    (contrastCoefficient (rectangleIndex r) : ℝ) =
      (relativePhase (cellIndex (r.1.succ,r.2.succ))).im -
      (relativePhase (cellIndex (0,r.2.succ))).im -
      (relativePhase (cellIndex (r.1.succ,0))).im + (relativePhase 0).im := by
  let j := rectangleIndex r
  let g := j.val / 3 + 1
  let h := j.val % 3 + 1
  have row : g = r.1.succ.val := by
    change (r.2.val + 3 * r.1.val) / 3 + 1 = r.1.val + 1
    have bound := r.2.isLt
    omega
  have column : h = r.2.succ.val := by
    change (r.2.val + 3 * r.1.val) % 3 + 1 = r.2.val + 1
    have bound := r.2.isLt
    omega
  have bound := j.isLt
  let a : Cell := ⟨4*g+h, by dsimp [g,h]; omega⟩
  let b : Cell := ⟨h, by dsimp [h]; omega⟩
  let c : Cell := ⟨4*g, by dsimp [g]; omega⟩
  have first : a = cellIndex (r.1.succ,r.2.succ) := by
    apply Fin.ext
    change 4*g+h = r.2.succ.val + 4*r.1.succ.val
    omega
  have second : b = cellIndex (0,r.2.succ) := Fin.ext column
  have third : c = cellIndex (r.1.succ,0) := by
    apply Fin.ext
    change 4*g = 0 + 4*r.1.succ.val
    omega
  change (↑(rationalIm a - rationalIm b - rationalIm c + rationalIm 0) : ℝ) = _
  simp only [first, second, third, (relativePhase_coordinates _).2]
  push_cast
  rfl

private theorem cycle_imaginary :
    (∑ i : Cell, cycleVariation i * (relativePhase i).im) = (16/5 : ℝ) := by
  let weight : Row → Column → ℝ := fun g h => (relativePhase (cellIndex (g,h))).im
  calc
    _ = ∑ g : Row, ∑ h : Column, weight g h * cellChange
        (fun r => witnessedDirection (rectangleIndex r)) g h := by
      rw [← Equiv.sum_comp cellIndex (fun i => cycleVariation i * (relativePhase i).im),
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro h _
      rw [cycle_chart, mul_comm]
    _ = ∑ r : Interior,
        (weight r.1.succ r.2.succ - weight 0 r.2.succ - weight r.1.succ 0 + weight 0 0) *
          witnessedDirection (rectangleIndex r) :=
      (readout_cellChange _ weight).symm
    _ = dotProduct witnessedDirection (fun j => (contrastCoefficient j : ℝ)) := by
      rw [dotProduct, ← Equiv.sum_comp rectangleIndex
        (fun j => witnessedDirection j * (contrastCoefficient j : ℝ))]
      apply Finset.sum_congr rfl
      intro r _
      rw [coefficient_in_chart, mul_comm]
      rfl
    _ = _ := masked_contrast_witness.2

private theorem cycle_phase :
    (∑ i : Cell, (cycleVariation i : ℂ) * relativePhase i) =
      ((16/5 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    have re : (∑ i : Cell, (signedCell i : ℚ) * rationalRe i) = 0 := by decide +kernel
    simp only [cycle_explicit, (relativePhase_coordinates _).1]
    exact_mod_cast re
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero]
    exact cycle_imaginary

theorem spatial_reference_cancels (a b reference : ℂ) (unit : Complex.normSq reference = 1) :
    (a*reference)*conj (b*reference) = a*conj b := by
  have normal : reference * conj reference = 1 := by
    rw [Complex.mul_conj, unit, Complex.ofReal_one]
  rw [map_mul]
  calc
    _ = (a*conj b)*(reference*conj reference) := by ring
    _ = _ := by rw [normal,mul_one]

theorem spatial_contrast (P : Cell → ℝ) (ε : ℝ) :
    meanPhase (fun i => P i + ε * cycleVariation i) - meanPhase P =
      ((ε * (16/5) : ℝ) : ℂ) * Complex.I := by
  unfold meanPhase
  push_cast
  simp_rw [add_mul, Finset.sum_add_distrib, add_sub_cancel_left, mul_assoc, ← Finset.mul_sum]
  rw [cycle_phase]
  push_cast
  ring

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

open MeasureTheory Complex
open scoped NNReal ENNReal
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockBranchLaw

open Set Real
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace
open ActualPoissonWidth ActualPoissonClockPeriods

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

def HasDerivativeJump (f : ℝ → ℝ) (t j : ℝ) : Prop :=
  ∃ left right, HasDerivWithinAt f left (Iic t) t ∧
    HasDerivWithinAt f right (Ici t) t ∧ right - left = j

private theorem jump_rescale_add {f g background : ℝ → ℝ} {t j : ℝ}
    (jump : HasDerivativeJump f t j)
    (dg : DifferentiableAt ℝ g t) (db : DifferentiableAt ℝ background t) :
    HasDerivativeJump (fun x => g x * f x + background x) t (g t * j) := by
  obtain ⟨l, r, hl, hr, hdiff⟩ := jump
  refine ⟨_, _, (dg.hasDerivAt.hasDerivWithinAt.mul hl).add db.hasDerivAt.hasDerivWithinAt,
    (dg.hasDerivAt.hasDerivWithinAt.mul hr).add db.hasDerivAt.hasDerivWithinAt, ?_⟩
  rw [← hdiff]
  ring

private theorem jump_comp_pos {f : ℝ → ℝ} {a t j : ℝ}
    (ha : 0 < a) (jump : HasDerivativeJump f (a*t) j) :
    HasDerivativeJump (fun x => f (a*x)) t (a*j) := by
  obtain ⟨l, r, hl, hr, hdiff⟩ := jump
  have h := (hasDerivAt_id t).const_mul a
  have ll := hl.comp t h.hasDerivWithinAt
    (show MapsTo (fun x => a*x) (Iic t) (Iic (a*t)) from
      fun _ hx => mul_le_mul_of_nonneg_left hx ha.le)
  have rr := hr.comp t h.hasDerivWithinAt
    (show MapsTo (fun x => a*x) (Ici t) (Ici (a*t)) from
      fun _ hx => mul_le_mul_of_nonneg_left hx ha.le)
  refine ⟨l * a, r * a, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using ll
  · simpa [Function.comp_def] using rr
  · rw [← hdiff]
    ring

open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration (clockVisibility actualSignedLaw actual_signed_char actual_trace_mass_logDeriv)

local notation "visibility" => clockVisibility

private theorem trace_mass_positive : 0 < actualTrace 1 0 := by
  have h : actualTrace 1 0 = ∑' i, actualWeight 1 i := by
    simp [actualTrace, actualWeight, actualFrequency]
  rw [h]
  exact (actualWeight_pos zero_lt_one 0).trans_le
    ((actualWeight_summable zero_lt_one).le_tsum 0 (fun i _ => (actualWeight_pos zero_lt_one i).le))

private theorem visibility_prime_two :
    HasDerivativeJump visibility (Real.log 2) ((Real.log 2 / Real.sqrt 2) / actualTrace 1 0) := by
  obtain ⟨hl, hr, hdiff⟩ :=
    (ActualPoissonPrimePowers.classify (by norm_num : (0 : ℝ) < 1)).2.2
      Nat.prime_two.isPrimePow
  refine ⟨_, _, hl.hasDerivWithinAt.div_const _, hr.hasDerivWithinAt.div_const _, ?_⟩
  rw [← sub_div, hdiff]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

private theorem visibility_below_prime_two {x : ℝ} (hx : 0 < x) (hy : x < Real.log 2) :
    DifferentiableAt ℝ visibility x := by
  apply DifferentiableAt.div_const
  apply ((ActualPoissonPrimePowers.classify (by norm_num : (0 : ℝ) < 1)).2.1 hx).2
  intro n hn equality
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
  have hlo : Real.log 2 ≤ Real.log n := log_le_log (by norm_num) h2
  linarith

theorem actual_three_delays {d c r contrast : ℝ} (total : d+c+r=1)
    (gain b₀ bPlus bMinus : ℝ → ℝ)
    (hg : DifferentiableAt ℝ gain (Real.log 2 / 3))
    (hb₀ : DifferentiableAt ℝ b₀ (Real.log 2 / 3))
    (hbPlus : DifferentiableAt ℝ bPlus (Real.log 2 / 3))
    (hbMinus : DifferentiableAt ℝ bMinus (Real.log 2 / 3)) :
    let t := Real.log 2 / 3
    let jump := 3 * gain t * contrast * ((Real.log 2 / Real.sqrt 2) / actualTrace 1 0)
    HasDerivativeJump (fun x => gain x * contrast * ((d+c+r)*visibility (3*x)) + b₀ x) t jump ∧
    HasDerivativeJump (fun x => gain x * contrast *
      (d*visibility x + c*visibility (3*x) + r*visibility x*visibility (2*x)) + bPlus x) t (jump*c) ∧
    HasDerivativeJump (fun x => gain x * contrast *
      (d*visibility (3*x) + c*visibility x + r*visibility x*visibility (2*x)) + bMinus x) t (jump*d) := by
  dsimp only
  let t := Real.log 2 / 3
  let J := (Real.log 2 / Real.sqrt 2) / actualTrace 1 0
  have at3 : 3*t = Real.log 2 := by dsimp [t]; ring
  have hsource : HasDerivativeJump visibility (3*t) J := by
    rw [at3]
    exact visibility_prime_two
  have j3 := jump_comp_pos (by norm_num : (0 : ℝ) < 3) hsource
  have dl : DifferentiableAt ℝ visibility t :=
    visibility_below_prime_two (by dsimp [t]; linarith [log_pos (show (1:ℝ) < 2 by norm_num)])
      (by dsimp [t]; linarith [log_pos (show (1:ℝ) < 2 by norm_num)])
  have d2 : DifferentiableAt ℝ (fun x => visibility (2*x)) t := by
    have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
    have h : DifferentiableAt ℝ visibility (2*t) :=
      visibility_below_prime_two (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    exact h.comp t ((differentiableAt_id (𝕜 := ℝ)).const_mul (2:ℝ))
  have dg : DifferentiableAt ℝ (fun x => gain x * contrast) t := hg.mul_const _
  have smoothPlus : DifferentiableAt ℝ
      (fun x => gain x * contrast * (d*visibility x + r*visibility x*visibility (2*x)) + bPlus x) t :=
    (dg.mul ((dl.const_mul d).add ((dl.const_mul r).mul d2))).add hbPlus
  have smoothMinus : DifferentiableAt ℝ
      (fun x => gain x * contrast * (c*visibility x + r*visibility x*visibility (2*x)) + bMinus x) t :=
    (dg.mul ((dl.const_mul c).add ((dl.const_mul r).mul d2))).add hbMinus
  refine ⟨?_, ?_, ?_⟩
  · simp only [total, one_mul]
    convert jump_rescale_add j3 dg hb₀ using 1
    ring
  · convert jump_rescale_add j3 (dg.mul_const c) smoothPlus using 1
    · funext x
      ring
    · ring
  · convert jump_rescale_add j3 (dg.mul_const d) smoothMinus using 1
    · funext x
      ring
    · ring

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

private theorem sub_abs_le (a b : ℝ) : |a| - |b| ≤ |a - b| := by
  have h := abs_add_le (a - b) b
  rw [sub_add_cancel] at h
  linarith

theorem finite_reconstruction {d c r x y z plus minus : ℝ}
    (total : d + c + r = 1)
    (forwardPlus : plus = d*x + c*z + r*x*y)
    (forwardMinus : minus = d*z + c*x + r*x*y)
    (diff : z - x ≠ 0) (sum : x + z - 2*x*y ≠ 0) :
    d - c = (minus - plus)/(z - x) ∧
    d + c = (plus + minus - 2*x*y)/(x + z - 2*x*y) := by
  have hr : r = 1 - d - c := by linarith
  rw [forwardPlus, forwardMinus, hr]
  exact ⟨(eq_div_iff diff).2 (by ring), (eq_div_iff sum).2 (by ring)⟩

theorem baseline_ratio_error {baseline measured value reading η : ℝ}
    (nonzero : baseline ≠ 0) (hη : η < 1) (unit : |value| ≤ 1)
    (baselineError : |measured - baseline| ≤ η * |baseline|)
    (readingError : |reading - baseline * value| ≤ η * |baseline|) :
    |reading / measured - value| ≤ 2*η/(1 - η) := by
  have denom : (1 - η)*|baseline| ≤ |measured| := by
    have h := sub_abs_le baseline (baseline - measured)
    rw [sub_sub_cancel, abs_sub_comm baseline measured] at h
    nlinarith
  have positive : 0 < |measured| :=
    (mul_pos (sub_pos.mpr hη) (abs_pos.mpr nonzero)).trans_le denom
  have hn : measured ≠ 0 := abs_pos.mp positive
  rw [show reading / measured - value = (reading - measured * value)/measured by
    field_simp, abs_div]
  have residual : |reading - measured * value| ≤ 2 * η * |baseline| := calc
    _ = |(reading - baseline * value) - (measured - baseline) * value| := by
      congr 1; ring
    _ ≤ |reading - baseline * value| + |(measured - baseline) * value| := abs_sub _ _
    _ ≤ η*|baseline| + η*|baseline| := by
      rw [abs_mul]
      exact add_le_add readingError ((mul_le_of_le_one_right (abs_nonneg _) unit).trans baselineError)
    _ = _ := by ring
  calc
    _ ≤ (2*η*|baseline|)/|measured| := div_le_div_of_nonneg_right residual positive.le
    _ ≤ (2*η*|baseline|)/((1 - η)*|baseline|) := by
      apply div_le_div_of_nonneg_left (le_trans (abs_nonneg _) residual)
        (mul_pos (sub_pos.mpr hη) (abs_pos.mpr nonzero)) denom
    _ = _ := by field_simp [abs_pos.mpr nonzero |>.ne', sub_ne_zero.mpr hη.ne']

private theorem quotient_error {estimate base actual residual floor : ℝ}
    (floorPos : 0 < floor) (floorLe : floor ≤ |base|)
    (bound : |estimate - actual*base| ≤ residual) :
    |estimate / base - actual| ≤ residual / floor := by
  have h : base ≠ 0 := abs_pos.mp (floorPos.trans_le floorLe)
  rw [show estimate / base - actual = (estimate - actual * base)/base by
    field_simp, abs_div]
  exact (div_le_div_of_nonneg_right bound (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans bound) floorPos floorLe)

private theorem product_error {x y xm ym e : ℝ} (he : 0 ≤ e)
    (hx : |xm - x| ≤ e) (hy : |ym - y| ≤ e) :
    |xm*ym-x*y| ≤ (|x| + |y| + e)*e := by
  have hy' : |ym| ≤ |y| + e := by
    have h := abs_add_le (ym-y) y
    rw [sub_add_cancel] at h
    linarith
  calc
    _ = |(xm-x)*ym + x*(ym-y)| := by congr 1; ring
    _ ≤ |(xm-x)*ym| + |x*(ym-y)| := abs_add_le ..
    _ ≤ e*(|y| + e) + |x| *e := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) he)
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = _ := by ring

theorem stability {d c r x y z plus minus xm ym zm pm mm e : ℝ}
    (total : d + c + r = 1) (hd : 0 ≤ d) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (forwardPlus : plus = d*x + c*z + r*x*y)
    (forwardMinus : minus = d*z + c*x + r*x*y)
    (smallX : |x| ≤ 0.144) (smallY : |y| ≤ 0.147)
    (diffFloor : 0.225 ≤ |z-x|) (sumFloor : 0.458 ≤ |x+z-2*x*y|)
    (eNonneg : 0 ≤ e) (eSmall : e ≤ 2/9999)
    (hx : |xm-x| ≤ e) (hy : |ym-y| ≤ e) (hz : |zm-z| ≤ e)
    (hp : |pm-plus| ≤ e) (hm : |mm-minus| ≤ e) :
    let diffEstimate := (mm-pm)/(zm-xm)
    let sumEstimate := (pm+mm-2*xm*ym)/(xm+zm-2*xm*ym)
    |(sumEstimate+diffEstimate)/2-d| < 0.00267 ∧
      |(sumEstimate-diffEstimate)/2-c| < 0.00267 ∧ |1-sumEstimate-r| < 0.00175 := by
  let diffEstimate := (mm-pm)/(zm-xm)
  let sumEstimate := (pm+mm-2*xm*ym)/(xm+zm-2*xm*ym)
  change |(sumEstimate+diffEstimate)/2-d| < _ ∧ |(sumEstimate-diffEstimate)/2-c| < _ ∧ |1-sumEstimate-r| < _
  have smallE : e ≤ 0.000201 := by linarith
  have pc : |xm*ym-x*y| ≤ (0.291+e)*e := (product_error eNonneg hx hy).trans
    (mul_le_mul_of_nonneg_right (by linarith) eNonneg)
  have pc' : |xm*ym-x*y| ≤ e := pc.trans (mul_le_of_le_one_left eNonneg (by linarith))
  have denDiff : |(z-x)-(zm-xm)| ≤ 2*e := calc
    _ = |(xm-x)-(zm-z)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have denSum : |(x+z-2*x*y)-(xm+zm-2*xm*ym)| ≤ (2.582+2*e)*e := calc
    _ = |-(xm-x)-(zm-z)+2*(xm*ym-x*y)| := by congr 1; ring
    _ ≤ |-(xm-x)-(zm-z)| + |2*(xm*ym-x*y)| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h := abs_sub (-(xm-x)) (zm-z)
      rw [abs_neg] at h
      linarith
  have diffError : |(mm-pm)-(d-c)*(zm-xm)| ≤ 4*e := calc
    _ = |(mm-minus)-(pm-plus)+(d-c)*((z-x)-(zm-xm))| := by
      rw [forwardPlus, forwardMinus]
      congr 1; ring
    _ ≤ |(mm-minus)-(pm-plus)| + |(d-c)*((z-x)-(zm-xm))| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul]
      have hdc : |d-c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h := (mul_le_of_le_one_left (abs_nonneg _) hdc).trans denDiff
      linarith [abs_sub (mm-minus) (pm-plus)]
  have sumError : |(pm+mm-2*xm*ym)-(d+c)*(xm+zm-2*xm*ym)| ≤ 4*e := calc
    _ = |(pm-plus)+(mm-minus) - (d+c)*((xm-x)+(zm-z)) - 2*r*(xm*ym-x*y)| := by
      rw [forwardPlus, forwardMinus]
      congr 1
      linear_combination 2 * (xm * ym) * total
    _ ≤ |(pm-plus)+(mm-minus) - (d+c)*((xm-x)+(zm-z))| + |2*r*(xm*ym-x*y)| := abs_sub _ _
    _ ≤ _ := by
      have h1 := abs_sub ((pm-plus)+(mm-minus)) ((d+c)*((xm-x)+(zm-z)))
      have h2 := abs_add_le (pm-plus) (mm-minus)
      have h3 := (abs_add_le (xm-x) (zm-z)).trans (by linarith : |xm-x| + |zm-z| ≤ 2*e)
      rw [abs_mul, abs_of_nonneg (add_nonneg hd hc)] at h1
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*r)]
      have h4 := mul_le_mul_of_nonneg_left h3 (add_nonneg hd hc)
      have h5 := mul_le_mul_of_nonneg_left pc' (show 0 ≤ 2*r by positivity)
      nlinarith [congrArg (fun a => a*e) total]
  have diffDen : 0.225-2*e ≤ |zm-xm| := by
    have hh := sub_abs_le (z-x) ((z-x)-(zm-xm))
    rw [sub_sub_cancel] at hh
    linarith
  have sumDen : 0.458-(2.582+2*e)*e ≤ |xm+zm-2*xm*ym| := by
    have hh := sub_abs_le (x+z-2*x*y) ((x+z-2*x*y)-(xm+zm-2*xm*ym))
    rw [sub_sub_cancel] at hh
    linarith
  have sumShift : (2.582+2*e)*e ≤ 0.00052 := by
    have h := mul_le_mul (b := (2.582+2*0.000201 : ℝ)) (d := (0.000201 : ℝ))
      (show 2.582+2*e ≤ 2.582+2*0.000201 by linarith) smallE eNonneg (by norm_num)
    linarith
  have bdiffEstimate : |diffEstimate-(d-c)| ≤ 4*e/0.22459 :=
    quotient_error (by norm_num) (by linarith) diffError
  have bsumEstimate : |sumEstimate-(d+c)| ≤ 4*e/0.45748 :=
    quotient_error (by norm_num) (by linarith) sumError
  have halfBound : (4*e/0.45748 + 4*e/0.22459)/2 < 0.00267 := by
    norm_num at *
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show (sumEstimate+diffEstimate)/2-d = ((sumEstimate-(d+c))+(diffEstimate-(d-c)))/2 by ring,
      abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add bsumEstimate bdiffEstimate))
      (by norm_num)).trans_lt halfBound
  · rw [show (sumEstimate-diffEstimate)/2-c = ((sumEstimate-(d+c))-(diffEstimate-(d-c)))/2 by ring,
      abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add bsumEstimate bdiffEstimate))
      (by norm_num)).trans_lt halfBound
  · rw [show 1-sumEstimate-r = (d+c)-sumEstimate by linarith, abs_sub_comm]
    apply bsumEstimate.trans_lt
    calc
      _ ≤ (4 * (2 / 9999) / 0.45748 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [eSmall]) (by norm_num)
      _ < _ := by norm_num

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
  (clockVisibility actualSignedLaw actual_signed_char actual_calibration_intervals)

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability (node)

private noncomputable def portSignal (port : Fin 6) (cell : Cell)
    (dial clock : ℝ) (reference : Circle) : ℂ :=
  (node (observed port cell) * Complex.exp ((↑(dial * clock) : ℂ) * Complex.I)) *
    (reference : ℂ)

private theorem port_product (cell : Cell) (u v : ℝ) (clocks : ℝ × ℝ)
    (reference : Circle) :
    portSignal 0 cell u clocks.1 reference * conj (portSignal 3 cell v clocks.2 reference) =
      relativePhase cell * phase u v clocks := by
  unfold portSignal
  rw [spatial_reference_cancels _ _ _ reference.normSq_coe, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  unfold relativePhase phase
  rw [show node (observed 0 cell) * Complex.exp (↑(u * clocks.1) * Complex.I) *
      (conj (node (observed 3 cell)) * Complex.exp (↑(v * clocks.2) * -Complex.I)) =
        (node (observed 0 cell) * conj (node (observed 3 cell))) *
        (Complex.exp (↑(u * clocks.1) * Complex.I) *
         Complex.exp (↑(v * clocks.2) * -Complex.I)) by ring,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The detector averages the two actual port amplitudes over addresses and clock
pairs. Each address uses the same clock law and shares its reference between ports. -/
noncomputable def quadrature (P : Cell → ℝ) (reference : Cell → (ℝ × ℝ) → Circle)
    (d c r : ℝ≥0) (u v : ℝ) : ℝ :=
  (∑ cell : Cell, (P cell : ℂ) * ∫ clocks,
    portSignal 0 cell u clocks.1 (reference cell clocks) *
      conj (portSignal 3 cell v clocks.2 (reference cell clocks))
    ∂branchLaw actualSignedLaw d c r).im

private theorem quadrature_factors (P : Cell → ℝ) (reference : Cell → (ℝ × ℝ) → Circle)
    (d c r : ℝ≥0) (u v : ℝ) :
    quadrature P reference d c r u v =
      (meanPhase P * ∫ clocks, phase u v clocks ∂branchLaw actualSignedLaw d c r).im := by
  unfold quadrature meanPhase
  simp_rw [port_product, integral_const_mul, ← mul_assoc, Finset.sum_mul]

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AreaReader (Point)
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability (Row Column)

/-- The original ray law is supported almost surely in its recorded cell interiors.
The independence of clock labels from the ray is expressed by using one branch law
inside every conditional expectation. -/
structure InteriorPreparation where
  law : Measure Point
  probability : IsProbabilityMeasure law
  address : Point → Cell
  measurable_address : Measurable address
  in_interior : ∀ᵐ ray ∂law, ray ∈ interior (AreaReader.cell (address ray))

/-- The probability of the recorded cell, including the entire interior ray law. -/
noncomputable def InteriorPreparation.cellWeight (prep : InteriorPreparation) (cell : Cell) : ℝ :=
  (prep.law.map prep.address).real {cell}

private noncomputable def interiorRaySignal (prep : InteriorPreparation)
    (reference : Point → (ℝ × ℝ) → Circle) (ν : Measure (ℝ × ℝ))
    (u v : ℝ) (ray : Point) : ℂ := by
  classical
  exact if ray ∈ interior (AreaReader.cell (prep.address ray)) then
    ∫ clocks, portSignal 0 (prep.address ray) u clocks.1 (reference ray clocks) *
      conj (portSignal 3 (prep.address ray) v clocks.2 (reference ray clocks)) ∂ν
    else 0

/-- Read both port signals of an interior ray and average over the independent clock assignment. -/
noncomputable def InteriorPreparation.reading (prep : InteriorPreparation)
    (reference : Point → (ℝ × ℝ) → Circle) (d c r : ℝ≥0) (u v : ℝ) : ℝ :=
  (∫ ray, interiorRaySignal prep reference (branchLaw actualSignedLaw d c r) u v ray ∂prep.law).im

private theorem interiorRaySignal_factors (prep : InteriorPreparation)
    (ref : Point → (ℝ × ℝ) → Circle) (ν : Measure (ℝ × ℝ)) (u v : ℝ) (ray : Point)
    (hit : ray ∈ interior (AreaReader.cell (prep.address ray))) :
    interiorRaySignal prep ref ν u v ray =
      relativePhase (prep.address ray) * ∫ p, phase u v p ∂ν := by
  classical
  unfold interiorRaySignal
  rw [if_pos hit]
  have perTrial : (fun clocks : ℝ × ℝ =>
      portSignal 0 (prep.address ray) u clocks.1 (ref ray clocks) *
        conj (portSignal 3 (prep.address ray) v clocks.2 (ref ray clocks))) =
    (fun clocks => relativePhase (prep.address ray) * phase u v clocks) :=
      funext (fun clocks => port_product (prep.address ray) u v clocks (ref ray clocks))
  rw [perTrial, integral_const_mul]

private theorem integral_weightedPhase (prep : InteriorPreparation) (C : ℂ) :
    (∫ ray, relativePhase (prep.address ray) * C ∂prep.law) =
      meanPhase prep.cellWeight * C := by
  let _ : IsProbabilityMeasure prep.law := prep.probability
  have hmeas : AEStronglyMeasurable (fun cell : Cell => relativePhase cell * C)
      (prep.law.map prep.address) := (Integrable.of_finite).aestronglyMeasurable
  rw [← integral_map prep.measurable_address.aemeasurable hmeas,
    integral_fintype (f := fun cell : Cell => relativePhase cell * C) Integrable.of_finite]
  simp_rw [Complex.real_smul, ← mul_assoc, ← Finset.sum_mul]
  rfl

private theorem interiorAverage (prep : InteriorPreparation)
    (ref : Point → (ℝ × ℝ) → Circle) (ν : Measure (ℝ × ℝ)) (u v : ℝ) :
    (∫ ray, interiorRaySignal prep ref ν u v ray ∂prep.law) =
      meanPhase prep.cellWeight * ∫ clocks, phase u v clocks ∂ν := by
  have eq : interiorRaySignal prep ref ν u v =ᵐ[prep.law]
      (fun ray => relativePhase (prep.address ray) * ∫ clocks, phase u v clocks ∂ν) :=
    prep.in_interior.mono (fun ray hit => interiorRaySignal_factors prep ref ν u v ray hit)
  exact (integral_congr_ae eq).trans (integral_weightedPhase prep _)

/-- The integral over actual interior rays reduces to the finite detector sum. -/
theorem interior_reading (prep : InteriorPreparation)
    (rayReference : Point → (ℝ × ℝ) → Circle)
    (cellReference : Cell → (ℝ × ℝ) → Circle) (d c r : ℝ≥0) (u v : ℝ) :
    prep.reading rayReference d c r u v = quadrature prep.cellWeight cellReference d c r u v :=
  (congrArg Complex.im (interiorAverage prep rayReference (branchLaw actualSignedLaw d c r) u v)).trans
    (quadrature_factors prep.cellWeight cellReference d c r u v).symm

theorem actual_spatial_clock_contrast (P : Cell → ℝ) (ε : ℝ)
    (reference perturbedReference : Cell → (ℝ × ℝ) → Circle)
    (d c r : ℝ≥0) (u v : ℝ) :
    quadrature (fun i => P i + ε * cycleVariation i) perturbedReference d c r u v -
      quadrature P reference d c r u v =
      (ε * (16/5)) * ((d : ℝ)*clockVisibility (u-v) + (c : ℝ)*clockVisibility (u+v) +
      (r : ℝ)*clockVisibility u*clockVisibility v) := by
  rw [quadrature_factors, quadrature_factors]
  let expectation := ∫ p, phase u v p ∂branchLaw actualSignedLaw d c r
  have h := congrArg (fun z : ℂ => (z * expectation).im) (spatial_contrast P ε)
  simp only [sub_mul, Complex.sub_im] at h
  rw [h]
  exact branch_quadrature actualSignedLaw d c r u v _ clockVisibility actual_signed_char

private theorem actual_readout_unit (t : ℝ) : |clockVisibility t| ≤ 1 := by
  by_cases ht : t = 0
  · subst t
    have h := actual_signed_char 0
    rw [MeasureTheory.charFun_zero] at h
    have hs : clockVisibility 0 = 1 := by
      have hr := congrArg Complex.re h
      simpa [clockVisibility] using hr.symm
    rw [hs, abs_one]
  · exact (actualTrace_strict_visibility zero_lt_one ht).le

private theorem mixture_unit {d c r x y z u : ℝ}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hr : 0 ≤ r) (total : d+c+r=1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hu : |u| ≤ 1) :
    |d*x + c*z + r*u*y| ≤ 1 := by
  calc
    _ ≤ |d*x| + |c*z| + |r*u*y| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ d+c+r := by
      simp only [abs_mul, abs_of_nonneg hd, abs_of_nonneg hc, abs_of_nonneg hr]
      have hxy := (mul_le_of_le_one_right (abs_nonneg u) hy).trans hu
      exact add_le_add (add_le_add (mul_le_of_le_one_right hd hx)
        (mul_le_of_le_one_right hc hz)) (by
          rw [mul_assoc]
          exact mul_le_of_le_one_right hr hxy)
    _ = 1 := total

noncomputable def trueReadings (d c r : ℝ) : Fin 6 → ℝ :=
  let t := Real.log 2 / 3
  let x := clockVisibility t
  let y := clockVisibility (2*t)
  let z := clockVisibility (3*t)
  ![1, x, y, z, d*x + c*z + r*x*y, d*z + c*x + r*x*y]

theorem actual_six_readings (d c r : ℝ) (total : d+c+r=1) :
    let F := trueReadings d c r
    d-c = (F 5-F 4)/(F 3-F 1) ∧ d+c = (F 4+F 5-2*F 1*F 2)/(F 1+F 3-2*F 1*F 2) := by
  obtain ⟨_,_,_,diff,sum⟩ := actual_calibration_intervals
  exact finite_reconstruction (d := d) (c := c) (r := r) total rfl rfl
    (abs_pos.mp (lt_trans (by norm_num) diff)) (abs_pos.mp (lt_trans (by norm_num) sum))

theorem actual_six_readings_robust (d c r baseline : ℝ) (raw : Fin 6 → ℝ)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hr : 0 ≤ r) (total : d+c+r=1) (nonzero : baseline ≠ 0)
    (accuracy : ∀ j, |raw j - baseline*trueReadings d c r j| ≤ (1/10000)*|baseline|) :
    let measured := fun j => raw j / raw 0
    let x := measured 1
    let y := measured 2
    let z := measured 3
    let plus := measured 4
    let minus := measured 5
    let difference := (minus-plus)/(z-x)
    let sum := (plus+minus-2*x*y)/(x+z-2*x*y)
    |(sum+difference)/2-d| < 0.00267 ∧ |(sum-difference)/2-c| < 0.00267 ∧
      |1-sum-r| < 0.00175 := by
  let F := trueReadings d c r
  have unity : ∀ j : Fin 6, |F j| ≤ 1 := by
    intro j
    fin_cases j
    · change |(1 : ℝ)| ≤ 1
      norm_num
    · exact actual_readout_unit _
    · exact actual_readout_unit _
    · exact actual_readout_unit _
    · exact mixture_unit hd hc hr total (actual_readout_unit _) (actual_readout_unit _)
        (actual_readout_unit _) (actual_readout_unit _)
    · exact mixture_unit hd hc hr total (actual_readout_unit _) (actual_readout_unit _)
        (actual_readout_unit _) (actual_readout_unit _)
  have rawZero : |raw 0 - baseline| ≤ (1/10000)*|baseline| := by
    have h := accuracy 0
    change |raw 0 - baseline * 1| ≤ _ at h
    simpa only [mul_one] using h
  have readBound (j : Fin 6) : |raw j / raw 0 - F j| ≤ 2/9999 := by
    have h := baseline_ratio_error nonzero (by norm_num : (1/10000 : ℝ) < 1)
      (unity j) rawZero (accuracy j)
    norm_num at h ⊢
    exact h
  obtain ⟨hx,hy,_,diff,sum⟩ := actual_calibration_intervals
  have smallX : |F 1| ≤ 0.144 := by
    change |clockVisibility (Real.log 2/3)| ≤ _
    exact abs_le.mpr ⟨hx.1.le, by linarith only [hx.2]⟩
  have smallY : |F 2| ≤ 0.147 := by
    change |clockVisibility (2*(Real.log 2/3))| ≤ _
    exact abs_le.mpr ⟨by linarith only [hy.1], hy.2.le⟩
  exact stability (x := F 1) (y := F 2) (z := F 3) total hd hc hr rfl rfl smallX smallY
    diff.le sum.le (by norm_num) (by rfl) (readBound 1) (readBound 2) (readBound 3)
    (readBound 4) (readBound 5)

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
  (clockVisibility actualSignedLaw actual_signed_char)

private theorem actual_visibility_zero : clockVisibility 0 = 1 := by
  exact div_self trace_mass_positive.ne'

private theorem actual_visibility_even (t : ℝ) : clockVisibility (-t) = clockVisibility t := by
  have hs := MeasureTheory.charFun_neg (μ := actualSignedLaw) t
  simpa only [actual_signed_char, Complex.conj_ofReal, Complex.ofReal_inj, clockVisibility] using hs

private noncomputable def settings : Fin 6 → ℝ × ℝ :=
  let t := Real.log 2/3
  ![(0,0),(t,0),(2*t,0),(3*t,0),(t,2*t),(t,-(2*t))]

/-- The six settings use the same gain and cancel the preparation-independent offset. -/
theorem six_setting_contrasts (P : Cell → ℝ) (ε gain : ℝ)
    (reference perturbedReference : Cell → (ℝ × ℝ) → Circle) (d c r : ℝ≥0)
    (total : (d:ℝ)+(c:ℝ)+(r:ℝ)=1) (background : Fin 6 → ℝ) (j : Fin 6) :
    let (u,v) := settings j
    (gain * quadrature (fun i => P i + ε * cycleVariation i) perturbedReference d c r u v + background j) -
      (gain * quadrature P reference d c r u v + background j) =
        (gain*ε*(16/5))*trueReadings (d:ℝ) (c:ℝ) (r:ℝ) j := by
  let u := (settings j).1
  let v := (settings j).2
  change gain * quadrature (fun i => P i + ε * cycleVariation i) perturbedReference d c r u v + background j -
    (gain * quadrature P reference d c r u v + background j) = _
  rw [show (gain * quadrature (fun i => P i + ε * cycleVariation i) perturbedReference d c r u v + background j) -
    (gain * quadrature P reference d c r u v + background j) =
      gain * (quadrature (fun i => P i + ε * cycleVariation i) perturbedReference d c r u v -
        quadrature P reference d c r u v) by ring, actual_spatial_clock_contrast]
  unfold u v
  fin_cases j
  · simp [settings, trueReadings, actual_visibility_zero]
    rw [total]
    ring
  · simp [settings, trueReadings, actual_visibility_zero]
    rw [show (d:ℝ)*clockVisibility (Real.log 2/3)+(c:ℝ)*clockVisibility (Real.log 2/3) +
      (r:ℝ)*clockVisibility (Real.log 2/3) = clockVisibility (Real.log 2/3) by
        rw [← add_mul, ← add_mul, total, one_mul]]
    ring
  · simp [settings, trueReadings, actual_visibility_zero]
    rw [show (d:ℝ)*clockVisibility (2*(Real.log 2/3))+(c:ℝ)*clockVisibility (2*(Real.log 2/3)) +
      (r:ℝ)*clockVisibility (2*(Real.log 2/3)) = clockVisibility (2*(Real.log 2/3)) by
        rw [← add_mul, ← add_mul, total, one_mul]]
    ring
  · simp [settings, trueReadings, actual_visibility_zero]
    rw [show (d:ℝ)*clockVisibility (3*(Real.log 2/3))+(c:ℝ)*clockVisibility (3*(Real.log 2/3)) +
      (r:ℝ)*clockVisibility (3*(Real.log 2/3)) = clockVisibility (3*(Real.log 2/3)) by
        rw [← add_mul, ← add_mul, total, one_mul]]
    ring
  · simp [settings, trueReadings]
    rw [show Real.log 2/3-2*(Real.log 2/3) = -(Real.log 2/3) by ring,
      show Real.log 2/3+2*(Real.log 2/3) = 3*(Real.log 2/3) by ring, actual_visibility_even]
    ring
  · simp [settings, trueReadings]
    rw [show Real.log 2/3+2*(Real.log 2/3) = 3*(Real.log 2/3) by ring,
      show Real.log 2/3+ -(2*(Real.log 2/3)) = -(Real.log 2/3) by ring, actual_visibility_even,
      actual_visibility_even]
    ring

/-- The six measured contrasts have a nonzero physical calibration reading and
their ratios identify the three preparation probabilities. -/
private theorem finite_table_identification (P : Cell → ℝ) (ε gain : ℝ)
    (reference perturbedReference : Cell → (ℝ × ℝ) → Circle) (d c r : ℝ≥0)
    (total : (d:ℝ)+(c:ℝ)+(r:ℝ)=1) (nonzero : ε ≠ 0) (gainNonzero : gain ≠ 0)
    (background : Fin 6 → ℝ) :
    let raw := fun j : Fin 6 =>
      let uv := settings j
      (gain * quadrature (fun i => P i + ε * cycleVariation i) perturbedReference
        d c r uv.1 uv.2 + background j) -
      (gain * quadrature P reference d c r uv.1 uv.2 + background j)
    let F := fun j : Fin 6 => raw j / raw 0
    raw 0 ≠ 0 ∧ (d : ℝ) - c = (F 5-F 4)/(F 3-F 1) ∧
      (d : ℝ) + c = (F 4+F 5-2*F 1*F 2)/(F 1+F 3-2*F 1*F 2) := by
  intro raw F
  let base := gain * ε * (16/5)
  let ideal := trueReadings (d:ℝ) (c:ℝ) (r:ℝ)
  have hbase : base ≠ 0 := mul_ne_zero (mul_ne_zero gainNonzero nonzero) (by norm_num)
  have hraw (j : Fin 6) : raw j = base * ideal j :=
    six_setting_contrasts P ε gain reference perturbedReference d c r total background j
  have ho : raw 0 = base := (hraw 0).trans (by change base * 1 = base; simp)
  have hn : F = ideal := by
    funext j
    change raw j / raw 0 = ideal j
    rw [hraw, ho, mul_div_cancel_left₀ _ hbase]
  refine ⟨ho ▸ hbase, ?_⟩
  rw [hn]
  exact actual_six_readings (d:ℝ) (c:ℝ) (r:ℝ) total

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
  (clockVisibility actual_trace_mass_logDeriv)
open D5.S3.Zeros.CompletedZeta (xiReading)

/-- The three physical detector traces acquire the signed jumps of the width-one clock. -/
private theorem table_detector_jumps (P : Cell → ℝ) (ε : ℝ)
    (reference perturbedReference : Cell → (ℝ × ℝ) → Circle) (d c r : ℝ≥0)
    (total : (d:ℝ)+(c:ℝ)+(r:ℝ)=1)
    (gain baseBackground plusBackground minusBackground : ℝ → ℝ)
    (nonzero : ε ≠ 0) (gainNonzero : gain (Real.log 2/3) ≠ 0)
    (hg : DifferentiableAt ℝ gain (Real.log 2/3))
    (hb : DifferentiableAt ℝ baseBackground (Real.log 2/3))
    (hp : DifferentiableAt ℝ plusBackground (Real.log 2/3))
    (hm : DifferentiableAt ℝ minusBackground (Real.log 2/3)) :
    let t := Real.log 2/3
    let contrast := fun u v =>
      quadrature (fun i => P i + ε * cycleVariation i) perturbedReference d c r u v - quadrature P reference d c r u v
    let J := (Real.log 2 / Real.sqrt 2) / (logDeriv xiReading (3/2 : ℂ)).re
    let jump := 3 * gain t * (ε*(16/5)) * J
    jump ≠ 0 ∧
    HasDerivativeJump (fun x => gain x * contrast (3*x) 0 + baseBackground x) t jump ∧
    HasDerivativeJump (fun x => gain x * contrast x (2*x) + plusBackground x) t (jump*c) ∧
    HasDerivativeJump (fun x => gain x * contrast x (-(2*x)) + minusBackground x) t (jump*d) ∧
    jump * (d : ℝ) / jump = d ∧ jump * (c : ℝ) / jump = c ∧
    1 - (jump * (d : ℝ) + jump * (c : ℝ)) / jump = r := by
  dsimp only
  obtain ⟨first, plus, minus⟩ := actual_three_delays (contrast := ε*(16/5)) total gain
    baseBackground plusBackground minusBackground hg hb hp hm
  rw [actual_trace_mass_logDeriv] at first plus minus
  have hJ : (Real.log 2 / Real.sqrt 2) / (logDeriv xiReading (3/2 : ℂ)).re ≠ 0 := by
    rw [← actual_trace_mass_logDeriv]
    exact div_ne_zero (div_ne_zero (Real.log_pos (by norm_num)).ne'
      (Real.sqrt_ne_zero'.mpr (by norm_num))) trace_mass_positive.ne'
  let jump := 3 * gain (Real.log 2/3) * (ε*(16/5)) *
    ((Real.log 2 / Real.sqrt 2) / (logDeriv xiReading (3/2 : ℂ)).re)
  have hj : jump ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) gainNonzero)
    (mul_ne_zero nonzero (by norm_num))) hJ
  change jump ≠ 0 ∧ _
  refine ⟨hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert first using 1
    funext x
    rw [actual_spatial_clock_contrast, add_zero, sub_zero, actual_visibility_zero, mul_one]
    ring
  · convert plus using 1
    funext x
    rw [actual_spatial_clock_contrast, show x-2*x = -x by ring,
      show x+2*x=3*x by ring, actual_visibility_even]
    ring
  · convert minus using 1
    funext x
    rw [actual_spatial_clock_contrast, show x- -(2*x)=3*x by ring,
      show x+ -(2*x)= -x by ring, actual_visibility_even, actual_visibility_even]
    ring
  · change jump * (d : ℝ) / jump = d
    field_simp [hj]
  · change jump * (c : ℝ) / jump = c
    field_simp [hj]
  · change 1 - (jump * (d : ℝ) + jump * (c : ℝ)) / jump = r
    rw [← mul_add, mul_div_cancel_left₀ _ hj]
    linarith only [total]

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AreaReader (Point)
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability (Row Column)

/-- With the prescribed six-cell change in address probabilities, the measured
interior-ray contrasts calibrate the detector and recover the branch fractions. -/
theorem actual_finite_identification (base perturbed : InteriorPreparation) (ε gain : ℝ)
    (reference perturbedReference : Point → (ℝ × ℝ) → Circle) (d c r : ℝ≥0)
    (cellChange : ∀ i, perturbed.cellWeight i = base.cellWeight i + ε * cycleVariation i)
    (total : (d:ℝ)+(c:ℝ)+(r:ℝ)=1) (nonzero : ε ≠ 0) (gainNonzero : gain ≠ 0)
    (background : Fin 6 → ℝ) :
    let raw := fun j : Fin 6 =>
      let uv := settings j
      (gain * perturbed.reading perturbedReference d c r uv.1 uv.2 + background j) -
      (gain * base.reading reference d c r uv.1 uv.2 + background j)
    let F := fun j : Fin 6 => raw j / raw 0
    (∀ g : Row, (∑ h : Column, perturbed.cellWeight (cellIndex (g,h))) =
      ∑ h : Column, base.cellWeight (cellIndex (g,h))) ∧
    (∀ h : Column, (∑ g : Row, perturbed.cellWeight (cellIndex (g,h))) =
      ∑ g : Row, base.cellWeight (cellIndex (g,h))) ∧
    raw 0 ≠ 0 ∧ (d : ℝ) - c = (F 5-F 4)/(F 3-F 1) ∧
      (d : ℝ) + c = (F 4+F 5-2*F 1*F 2)/(F 1+F 3-2*F 1*F 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    simp_rw [cellChange, Finset.sum_add_distrib, ← Finset.mul_sum,
      cycle_marginals.1 g, mul_zero, add_zero]
  · intro h
    simp_rw [cellChange, Finset.sum_add_distrib, ← Finset.mul_sum,
      cycle_marginals.2 h, mul_zero, add_zero]
  · let R : Cell → (ℝ × ℝ) → Circle := fun _ _ => 1
    have h := finite_table_identification base.cellWeight ε gain R R d c r
      total nonzero gainNonzero background
    simpa only [interior_reading base reference R, interior_reading perturbed perturbedReference R,
      funext cellChange] using h

/-- The actual interior-ray detector contrasts have jumps in the ratio
one to sign-reverse to direct, with a nonzero calibration jump. -/
theorem actual_detector_jumps (base perturbed : InteriorPreparation) (ε : ℝ)
    (reference perturbedReference : Point → (ℝ × ℝ) → Circle) (d c r : ℝ≥0)
    (cellChange : ∀ i, perturbed.cellWeight i = base.cellWeight i + ε * cycleVariation i)
    (total : (d:ℝ)+(c:ℝ)+(r:ℝ)=1)
    (gain baseBackground plusBackground minusBackground : ℝ → ℝ)
    (nonzero : ε ≠ 0) (gainNonzero : gain (Real.log 2/3) ≠ 0)
    (hg : DifferentiableAt ℝ gain (Real.log 2/3))
    (hb : DifferentiableAt ℝ baseBackground (Real.log 2/3))
    (hp : DifferentiableAt ℝ plusBackground (Real.log 2/3))
    (hm : DifferentiableAt ℝ minusBackground (Real.log 2/3)) :
    let t := Real.log 2/3
    let contrast := fun u v =>
      perturbed.reading perturbedReference d c r u v - base.reading reference d c r u v
    let J := (Real.log 2 / Real.sqrt 2) / (logDeriv xiReading (3/2 : ℂ)).re
    let jump := 3 * gain t * (ε*(16/5)) * J
    jump ≠ 0 ∧
    HasDerivativeJump (fun x => gain x * contrast (3*x) 0 + baseBackground x) t jump ∧
    HasDerivativeJump (fun x => gain x * contrast x (2*x) + plusBackground x) t (jump*c) ∧
    HasDerivativeJump (fun x => gain x * contrast x (-(2*x)) + minusBackground x) t (jump*d) ∧
    jump * (d : ℝ) / jump = d ∧ jump * (c : ℝ) / jump = c ∧
    1 - (jump * (d : ℝ) + jump * (c : ℝ)) / jump = r := by
  let R : Cell → (ℝ × ℝ) → Circle := fun _ _ => 1
  have h := table_detector_jumps base.cellWeight ε R R d c r total
    gain baseBackground plusBackground minusBackground nonzero gainNonzero hg hb hp hm
  simpa only [interior_reading base reference R, interior_reading perturbed perturbedReference R,
    funext cellChange] using h

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture
