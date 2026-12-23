import D5.S3.Quantum.Analysis.NullConeGravity.CentralMomentumWickVariance
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Reg.Support.UniverseSingleReadout

/-! Registration for the dependence of the Wick variance on the radiation commutator. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.CentralMomentumWickVariance
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.CentralMomentumWickVariance

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => Block → Block → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => wickVariance c) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : ℝ → Block → Block → ℝ := R.readout () ()
    ∀ (c : ℝ) (g s : Block), 0 < s.pp →
      (∀ p x y, 0 ≤ g.quadratic p x y) →
      compatible c s →
      let r := conditional s
      let a := s.px / s.pp
      let b := s.py / s.pp
      let x := g.px + g.xx*a + g.xy*b
      let y := g.py + g.xy*a + g.yy*b
      restoreCentral r s.pp a b = s ∧
      0 ≤ readout c g r ∧
      0 ≤ r.quadratic 0 x y ∧
      readout c g s = readout c g r + 4*s.pp*r.quadratic 0 x y + 2*s.pp^2*(g.quadratic 1 a b)^2 ∧
      2*s.pp^2*(g.quadratic 1 a b)^2 ≤ readout c g s

private def readoutFixture : Block := ⟨1, 0, 0, 1, 0, 1⟩
private def plainFixture : Block := ⟨1, 0, 0, 1/2, 0, 1/2⟩

private theorem fixture_nonnegative (p x y : ℝ) : 0 ≤ readoutFixture.quadratic p x y := by
  simp [readoutFixture, Block.quadratic]
  positivity

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hv : 0 < plainFixture.pp := by norm_num [plainFixture]
  have hc : compatible 1 plainFixture := by
    norm_num [compatible, conditional, plainFixture, TwoClockWickCost.compatible]
  have hbad := (h 1 readoutFixture plainFixture hv fixture_nonnegative hc).2.2.2.2
  change 2 * plainFixture.pp^2 *
    (readoutFixture.quadratic 1 (plainFixture.px / plainFixture.pp)
      (plainFixture.py / plainFixture.pp))^2 ≤ 0 at hbad
  norm_num [plainFixture, readoutFixture, Block.quadratic] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have hscalar : wickVariance 0 readoutFixture plainFixture =
      wickVariance 1 readoutFixture plainFixture :=
    congrFun (congrFun heq readoutFixture) plainFixture
  norm_num [wickVariance, readoutFixture, plainFixture] at hscalar

def source : Registration arena (type_of% @central_momentum_wick_variance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@central_momentum_wick_variance, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@central_momentum_wick_variance) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``central_momentum_wick_variance "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ c => wickVariance c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.CentralMomentumWickVariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.CentralMomentumWickVariance
