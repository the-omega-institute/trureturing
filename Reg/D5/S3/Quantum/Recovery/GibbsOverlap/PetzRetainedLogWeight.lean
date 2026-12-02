import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.GibbsOverlap.PetzRetainedLogWeight
import Reg.Support.SingleDependentReadout

/-! Source-bound comparison of the actual rare mass and its logarithmic derivative bound. -/

set_option autoImplicit false

noncomputable section

universe u

open LeanInformationAudit Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Divergence.LogDerivTrace (logDeriv)
open _root_.D5.S3.Quantum.Recovery.GibbsOverlap.MarginalMatchedGibbs (rareRecovery)
open _root_.D5.S3.Quantum.Recovery.PetzRetainedLogWeight
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.Recovery.GibbsOverlap.PetzRetainedLogWeight.RareMass

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} [Nonempty n] (hQ : Q.PosDef)
    {P Z : Matrix n n ℂ} (hP : P.PosSemidef) (hZ : Z.PosSemidef),
    R.readout () () (rareRecovery P Q Z).trace.re
      (optimalConstant hQ * (P * logDeriv Q Z).trace.re)

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  have hQ : (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ).PosDef := Matrix.PosDef.one
  exact h hQ Matrix.PosSemidef.zero Matrix.PosSemidef.zero

private theorem dependence : ObservationalDependence scalarSignature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h₀ : (0 : ℝ) ≤ 0 := le_rfl
  have h₁ : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) h₀
  exact (not_le_of_gt zero_lt_one) h₁

def family : Registration arena.{u} (type_of% @rareMass_le_optimal.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rareMass_le_optimal.{u}, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rareMass_le_optimal.{u}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.PetzRetainedLogWeight.rareMass_le_optimal.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.GibbsOverlap.PetzRetainedLogWeight.RareMass.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.GibbsOverlap.PetzRetainedLogWeight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Recovery.GibbsOverlap.PetzRetainedLogWeight.RareMass
