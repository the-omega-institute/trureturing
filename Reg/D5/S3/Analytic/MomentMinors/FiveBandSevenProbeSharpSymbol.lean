import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol
import Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the sharp seven-probe five-band symbol floor. -/

namespace Reg.D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol (sharp_seven_probe_symbol_floor)
open _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity (gram sectionMatrix)
open _root_.D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol (attainingCoefficients)
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity (normalization)
open _root_.Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
  (box box_memLp box_normalization box_support)
open MeasureTheory
open scoped ComplexConjugate ComplexOrder

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℂ)
    (fun _ => ℝ → ℕ → (ℤ → ℂ) → (Fin 7 → ℝ) → Matrix (Fin 7) (Fin 7) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ u => @gram 7 u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reading := ∀ {u : ℝ → ℂ} (_hu : MemLp u 2 volume)
    (_hU : 0 < normalization u) {L w b : ℝ} (_hL : 0 < L) (_hw : w < L)
    (_hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0),
    let feasible (a : ℤ → ℂ) := a 0 = 1 ∧ (∀ d, 2 < |d| → a d = 0) ∧
      (∀ d, a (-d) = conj (a d)) ∧
      (∀ t : Fin 7 → ℝ, (reading.readout () () u L 2 a t).PosSemidef)
    ∃ r x : ℝ, r = 1 / (2 * Real.cos (Real.pi / 8)) ∧
      5411 / 10000 < r ∧ r < 5412 / 10000 ∧ 2 * r^4 - 4 * r^2 + 1 = 0 ∧
      93 / 1000 < x ∧ x < 47 / 500 ∧
      (1 - r - r^2) * (1 - 2 * r^2) - (4 + 5 * r + 4 * r^2) * x^2 + 2 * x^4 = 0 ∧
      IsGreatest {x' ∈ Set.Icc (0 : ℝ) r |
        (sectionMatrix (attainingCoefficients x' r) (fun i : Fin 7 => (i.val : ℤ))).PosSemidef} x ∧
      (∃ a, feasible a ∧ a 1 = ((-x : ℝ) : ℂ) ∧ a 2 = ((-r : ℝ) : ℂ) ∧
        1 + 2 * (a 1 + a 2).re = 1 - 2 * (x + r)) ∧
      (∀ a z, feasible a → ‖z‖ = 1 → 1 - 2 * (x + r) ≤ 1 + 2 * (a 1 * z + a 2 * z^2).re)

private def badCoefficients (j : ℤ) : ℂ := if j = 0 then 1 else if |j| = 1 then - 3 else 0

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

private theorem no_positive_septuple (reading : Realization signature) (h : arena.Law reading) :
    ¬ ∀ t : Fin 7 → ℝ, (reading.readout () () box 2 2 badCoefficients t).PosSemidef := by
  intro hall
  have hbox : 0 < normalization box := by rw [box_normalization]; norm_num
  obtain ⟨r, x, _, _, hr, _, _, hx, _, _, _, hlo⟩ :=
    @h box box_memLp hbox 2 1 0 (by norm_num) (by norm_num) box_support
  have hbad := hlo badCoefficients 1
    ⟨by simp [badCoefficients], badCoefficients_support, badCoefficients_symmetry, hall⟩
    (by simp)
  norm_num [badCoefficients] at hbad
  linarith

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact no_positive_septuple rejected h (fun _ => Matrix.PosSemidef.zero)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), fun _ => 0, box, ?_⟩
  intro h
  apply no_positive_septuple actual @sharp_seven_probe_symbol_floor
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

def source : Registration arena (type_of% @sharp_seven_probe_symbol_floor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_seven_probe_symbol_floor, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_seven_probe_symbol_floor) (Realization signature) Unit Unit where
  unitName := `FiveBandSevenProbeSharpSymbol.floor.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => @gram 7 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "body", "arg", "arg", "arg", "body",
        "arg", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol
