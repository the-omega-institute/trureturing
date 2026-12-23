import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol
import Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the sharp five-probe five-band symbol floor. -/

namespace Reg.D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol (sharp_five_probe_symbol_floor)
open _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity (gram)
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity (normalization)
open _root_.Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
  (box box_memLp box_normalization box_support)
open MeasureTheory
open scoped ComplexConjugate ComplexOrder

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℂ)
    (fun _ => ℝ → ℕ → (ℤ → ℂ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 5) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ u => @gram 5 u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reading := ∀ {u : ℝ → ℂ} (_hu : MemLp u 2 volume)
    (_hU : 0 < normalization u) {L w b : ℝ} (_hL : 0 < L) (_hw : w < L)
    (_hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0),
    let r := 1 / Real.sqrt 3
    let p := (1 + 2 * r) / (2 * (1 + r))
    let x := Real.sqrt ((p - r) * (1 - r) / (p + 1))
    let admissible (a : ℤ → ℂ) :=
      a 0 = 1 ∧ (∀ j, 2 < |j| → a j = 0) ∧ (∀ j, a (-j) = conj (a j)) ∧
      (∀ t : Fin 5 → ℝ, (reading.readout () () u L 2 a t).PosSemidef)
    (∃ a, admissible a ∧ a 1 = ((-x : ℝ) : ℂ) ∧ a 2 = ((-r : ℝ) : ℂ) ∧
      1 + 2 * (a 1 + a 2).re = 1 - 2 * (x + r)) ∧
    (∀ a z, admissible a → ‖z‖ = 1 →
      1 - 2 * (x + r) ≤ 1 + 2 * (a 1 * z + a 2 * z ^ 2).re)

private def badCoefficients (j : ℤ) : ℂ := if j = 0 then 1 else if |j| = 1 then -3 else 0

private theorem badCoefficients_support (j : ℤ) (hj : 2 < |j|) :
    badCoefficients j = 0 := by
  have hj0 : j ≠ 0 := by
    intro h
    simp [h] at hj
  have hj1 : |j| ≠ 1 := by omega
  simp [badCoefficients, hj0, hj1]

private theorem badCoefficients_symmetry (j : ℤ) :
    badCoefficients (-j) = conj (badCoefficients j) := by
  by_cases hj0 : j = 0 <;> by_cases hj1 : |j| = 1 <;>
    simp [badCoefficients, hj0, hj1, map_ofNat]

private theorem no_positive_quintuple (reading : Realization signature) (h : arena.Law reading) :
    ¬ ∀ t : Fin 5 → ℝ, (reading.readout () () box 2 2 badCoefficients t).PosSemidef := by
  intro hall
  have hbox : 0 < normalization box := by rw [box_normalization]; norm_num
  have hlo := (@h box box_memLp hbox 2 1 0 (by norm_num) (by norm_num) box_support).2
  have hbad := hlo badCoefficients 1
    ⟨by simp [badCoefficients], badCoefficients_support, badCoefficients_symmetry, hall⟩
    (by simp)
  have hrhs : 1 + 2 * (badCoefficients 1 * 1 + badCoefficients 2 * (1 : ℂ)^2).re =
      -5 := by norm_num [badCoefficients]
  rw [hrhs] at hbad
  let r := 1 / Real.sqrt 3
  let p := (1 + 2 * r) / (2 * (1 + r))
  let x := Real.sqrt ((p - r) * (1 - r) / (p + 1))
  change 1 - 2 * (x + r) ≤ -5 at hbad
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ 1 := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))).2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp_le : p ≤ 1 := by
    dsimp only [p]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hx : x ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by norm_num, (div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith [mul_nonneg hr_nonneg (sub_nonneg.mpr hr),
      mul_nonneg hp (sub_nonneg.mpr hr)]
  linarith

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact no_positive_quintuple rejected h (fun _ => Matrix.PosSemidef.zero)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), fun _ => 0, box, ?_⟩
  intro h
  apply no_positive_quintuple actual @sharp_five_probe_symbol_floor
  intro t
  have he := congrFun (congrFun (congrFun (congrFun h 2) 2) badCoefficients) t
  change gram (fun _ => 0) 2 2 badCoefficients t = gram box 2 2 badCoefficients t at he
  change (gram box 2 2 badCoefficients t).PosSemidef
  rw [← he]
  have hzero : gram (fun _ => 0) 2 2 badCoefficients t = 0 := by
    ext i j
    simp [gram, _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity.kernel, normalization]
  rw [hzero]
  exact Matrix.PosSemidef.zero

def source : Registration arena (type_of% @sharp_five_probe_symbol_floor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_five_probe_symbol_floor, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_five_probe_symbol_floor) (Realization signature) Unit Unit where
  unitName := `FiveBandFiveProbeSharpSymbol.floor.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => @gram 5 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "value", "body", "arg", "arg", "arg", "body",
        "arg", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol
