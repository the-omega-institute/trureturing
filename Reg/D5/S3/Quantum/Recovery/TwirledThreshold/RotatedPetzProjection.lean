import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection
import Reg.Support.SingleDependentReadout

/-! Source-bound four-slot registrations for complementary projection residuals and the
quadratic infidelity bound. -/

set_option autoImplicit false

noncomputable section

universe u v w

open LeanInformationAudit Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection

open private channelOutput_posSemidef
  from D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

namespace Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection

private abbrev scalarSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actualLe : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejectedFalse : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependenceLe : ObservationalDependence scalarSignature actualLe := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) h0
  exact (not_le_of_gt zero_lt_one) h1

private def unitDensity : DensityState (ULift.{u} Unit) :=
  ⟨1, zero_le_one, by
    change Matrix.trace (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) = 1
    simp⟩

private abbrev unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ :=
  fun _ _ => (1 : ℂ)

private lemma unitKrausNorm :
    (∑ _a : ULift.{w} Unit,
      (unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ)ᴴ *
      (unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ)) =
      (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) := by
  ext ⟨⟨⟩⟩ ⟨⟨⟩⟩
  simp [unitMatrix, Matrix.mul_apply]

namespace FidelityLeOne

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ), (∑ a : s, (K a)ᴴ * K a) = 1 →
    ∀ (σ : DensityState d) (t : ℝ),
    let M := CStarMatrix.ofMatrix.symm σ.1
    let hM := density_posSemidef σ
    let τ := channelOutput K M
    let hτ := channelOutput_posSemidef K hM
    let ft := fun u : ℝ => ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower M hM (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b))
    R.readout () () (ft t) 1

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse :=
  fun h => h (fun _ : ULift.{w} Unit => (unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ))
    unitKrausNorm unitDensity.{u} 0

def family : Registration arena.{u, v, w} (type_of% @rotatedPetz_fidelity_le_one.{u, v, w}) where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@rotatedPetz_fidelity_le_one.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rotatedPetz_fidelity_le_one.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection.rotatedPetz_fidelity_le_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection.FidelityLeOne.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FidelityLeOne

namespace QuadraticInfidelity

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ), (∑ a : s, (K a)ᴴ * K a) = 1 →
    ∀ (σ : DensityState d) (t : ℝ),
    let M := CStarMatrix.ofMatrix.symm σ.1
    let hM := density_posSemidef σ
    let τ := channelOutput K M
    let hτ := channelOutput_posSemidef K hM
    let ft := fun u : ℝ => ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower M hM (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b))
    R.readout () () (1 - ft t) ((1 + t ^ 2) * (1 - ft 0))

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse :=
  fun h => h (fun _ : ULift.{w} Unit => (unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ))
    unitKrausNorm unitDensity.{u} 0

def family : Registration arena.{u, v, w}
    (type_of% @one_sub_rotatedPetz_le_one_add_sq.{u, v, w}) where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@one_sub_rotatedPetz_le_one_add_sq.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@one_sub_rotatedPetz_le_one_add_sq.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection.one_sub_rotatedPetz_le_one_add_sq.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection.QuadraticInfidelity.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuadraticInfidelity

end Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection
