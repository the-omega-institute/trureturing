import D5.S3.Quantum.Analysis.NullConeGravity.OddMaterialTransport
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the dependence of the curl residual on the background symbol. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.OddMaterialTransport
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.OddMaterialTransport

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Background)
    (fun _ => ThirdJet → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ => curlResidual) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : Background → ThirdJet → ℝ → ℝ := R.readout () ()
    ∀ (g : Background) (strain : ThirdJet) (vorticity : ℝ), Compatible g →
      (g.ell.mul (symbol g).derivative).first = nu g * (symbol g).lower.value ∧
      (g.ell.mul (symbol g).derivative).second =
        nuFirst g * (symbol g).lower.value + nu g * (symbol g).lower.first ∧
      vorticityRemainder g =
        4 * g.ell.value * g.e.value * g.hx.value * g.hz.value * (symbol g).lower.value^2 ∧
      readout g strain vorticity = (symbol g).lower.value^2 * primitiveResidual g strain vorticity

private def fixture : Background where
  ix := 1
  iz := 1
  kx := 1
  kz := 1
  hx := ⟨1, 0, 0⟩
  hz := ⟨0, 0, 0⟩
  ell := ⟨1 / 2, 1, 2⟩
  d := ⟨1, 0, 0⟩
  e := ⟨1, -4, 16⟩
  damping := 2

private def unitJerk : ThirdJet := ⟨⟨0, 0, 0⟩, 1⟩

private theorem fixture_compatible : Compatible fixture := by
  constructor <;> norm_num [fixture, shear, shearFirst, shearSecond]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbad := (h fixture unitJerk 0 fixture_compatible).2.2.2
  change 0 = (symbol fixture).lower.value^2 * primitiveResidual fixture unitJerk 0 at hbad
  norm_num [symbol, directionJet, primitiveResidual, fixture, unitJerk] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), fixture, { fixture with kx := 0, kz := 0 }, ?_⟩
  intro heq
  have hs : curlResidual fixture unitJerk 0 =
      curlResidual { fixture with kx := 0, kz := 0 } unitJerk 0 :=
    congrFun (congrFun heq unitJerk) 0
  norm_num [fixture, unitJerk, curlResidual, curlJet, vorticityCoefficient, symbol,
    directionJet, SecondJet.mul, ThirdJet.derivative, shear] at hs

def source : Registration arena (type_of% @odd_material_transport) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_material_transport, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@odd_material_transport) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``odd_material_transport "__information_unit"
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
  readout := some (realize signature (fun _ _ => curlResidual) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.OddMaterialTransport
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

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.OddMaterialTransport
