import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.ULift

/-! Source-bound observations of the cross coefficient and literal residual. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale

universe u
noncomputable section

private abbrev Scalar := ULift.{u} ℚ

local instance : IsStrictOrderedRing Scalar.{u} :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl

private abbrev CenterParams := Σ R : Type u, Σ _ : Field R, R

private abbrev centerSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature CenterParams.{u} (fun p => p.1) (fun p => p.1)

private def centerActual : Realization centerSignature.{u} :=
  realize centerSignature (fun _ p z =>
    letI := p.2.1
    4 * p.2.2 * z) (fun e => nomatch e)

private def centerBad : Realization centerSignature.{u} :=
  realize centerSignature (fun _ p _ =>
    letI := p.2.1
    (-5 / 4 : p.1)) (fun e => nomatch e)

abbrev centerArena : Arena where
  signature := centerSignature.{u}
  Law F := ∀ {R : Type u} [f : Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (U V z w r j : R)
    (_hU : 1/4<U) (_hU1 : U<1) (_hV : 1/4<V) (_hV1 : V<1)
    (_hw : 0<w) (_hz : w+1/2<z)
    (_hw2 : w^2=(1-U)*(1-V)) (_hr : 0<r) (_hrj : r*j=1),
    let a := 1-4*U^2
    let m := 1-4*V^2
    let b := 4*U^2*(1-U)
    let n := 4*V^2*(1-V)
    let c := F.readout () ⟨R, f, w⟩ z
    let d := w*(3*z^2+w^2-4*z)
    ¬ (d^2-b*r*n*j=0 ∧ 2*c*d-a*n*j-b*r*m=0 ∧ c^2-a*m=0)

private theorem centerBadFails : ¬ centerArena.{u}.Law centerBad := by
  intro h
  have hbad := h (3/4 : Scalar.{u}) (3/4) (7/4) (1/4) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply hbad
  norm_num [centerBad, realize]

def centerFamily : Registration centerArena.{u} (type_of% @physicalScalePolynomial.{u}) where
  actual := centerActual
  bridge := Iff.rfl
  variation := ⟨physicalScalePolynomial, centerBad, centerBadFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ centerBadFails
  dependence := by
    intro _
    refine ⟨⟨Scalar.{u}, inferInstance, 1⟩, 0, 1, ?_⟩
    norm_num [centerActual, realize]

private abbrev ResidualParams := Σ R : Type u, Σ _ : Field R, R × R × R × R × R × R

private abbrev residualSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature ResidualParams.{u} (fun p => p.1) (fun p => p.1)

private def residualActual : Realization residualSignature.{u} :=
  realize residualSignature (fun _ p k =>
    letI := p.2.1
    physicalResidual p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 k)
    (fun e => nomatch e)

private def residualBad : Realization residualSignature.{u} :=
  realize residualSignature (fun _ p _ =>
    letI := p.2.1
    0) (fun e => nomatch e)

abbrev residualArena : Arena where
  signature := residualSignature.{u}
  Law F := ∀ {R : Type u} [f : Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (U V P Q r j k₁ k₂ k₃ : R)
    (_hU : 1/4<U) (_hU1 : U<1) (_hV : 1/4<V) (_hV1 : V<1)
    (_hQ : 1/4<Q) (_hPQ : Q<P)
    (_hW : (P-Q)^2=(1-U)*(1-V)) (_hr : 0<r) (_hrj : r*j=1)
    (_h₁ : F.readout () ⟨R, f, U, V, P, Q, r, j⟩ k₁=0)
    (_h₂ : physicalResidual U V P Q r j k₂=0)
    (_h₃ : physicalResidual U V P Q r j k₃=0),
    k₁=k₂ ∨ k₁=k₃ ∨ k₂=k₃

private theorem residualBadFails : ¬ residualArena.{u}.Law residualBad := by
  intro h
  have hbad := h (3/4 : Scalar.{u}) (3/4) (5/8) (3/8) 1 1 0 (16/21) (48/17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [residualBad, realize])
    (by norm_num [physicalResidual, physicalDeficit])
    (by norm_num [physicalResidual, physicalDeficit])
  norm_num at hbad

def residualFamily : Registration residualArena.{u}
    (type_of% @physicalResidual_atMostTwo.{u}) where
  actual := residualActual
  bridge := Iff.rfl
  variation := ⟨physicalResidual_atMostTwo, residualBad, residualBadFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ residualBadFails
  dependence := by
    intro _
    refine ⟨⟨Scalar.{u}, inferInstance, 3/4, 3/4, 5/8, 3/8, 1, 1⟩, 0, 16/21, ?_⟩
    norm_num [residualActual, realize, physicalResidual, physicalDeficit]

def centerRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physicalScalePolynomial.{u}) (Realization centerSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale.physicalScalePolynomial.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale.centerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨centerArena⟩
  objectArena := .source ⟨centerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centerArena ⟨centerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize centerSignature centerActual.readout centerActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def residualRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physicalResidual_atMostTwo.{u}) (Realization residualSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale.physicalResidual_atMostTwo.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale.residualFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residualArena⟩
  objectArena := .source ⟨residualArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residualArena ⟨residualFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residualSignature residualActual.readout residualActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
    definition := none
    coordinates := #[0, 4, 5, 6, 7, 8, 9]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "domain", "fn",
        "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
