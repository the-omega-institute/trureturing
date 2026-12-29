import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

/-! Source-bound four-slot registrations for complex spectral powers and the HS Lipschitz bound. -/

set_option autoImplicit false

noncomputable section

universe u v

open LeanInformationAudit Matrix
open scoped ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower

namespace Reg.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower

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

namespace ScalarLipschitz

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ (t : ℝ) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    R.readout () ()
      ‖scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) a -
        scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) b‖
      (Real.sqrt (1 + t ^ 2) * |a - b|)

private theorem rejectedLaw : ¬ arena.Law rejectedFalse :=
  fun h => h 0 le_rfl le_rfl

def family : Registration arena (type_of% @norm_scalarPosPower_sub_le) where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@norm_scalarPosPower_sub_le, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_scalarPosPower_sub_le) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower.norm_scalarPosPower_sub_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower.ScalarLipschitz.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScalarLipschitz

namespace GramTransport

private abbrev matSignature : Signature.{u + 1, u, 0, u, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun m => Matrix m m ℂ) (fun m => Matrix m m ℂ → Prop)

private def actualMatEq : Realization matSignature.{u} :=
  realize matSignature (fun _ _ A B => A = B) (fun e => nomatch e)

private def rejectedMatFalse : Realization matSignature.{u} :=
  realize matSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := matSignature.{u}
  Law R := ∀ {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) (α : ℂ),
    R.readout () m
      (X * posPower (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X) (-α) * Xᴴ)
      (posPower (X * Xᴴ) (Matrix.posSemidef_self_mul_conjTranspose X) (1 - α))

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejectedMatFalse := by
  intro h
  exact h (0 : Matrix (ULift.{u} Unit) (ULift.{v} Unit) ℂ) 0

private theorem dependenceMat : ObservationalDependence matSignature.{u} actualMatEq := by
  intro _
  refine ⟨ULift.{u} Unit, (0 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ), 1, ?_⟩
  intro h
  have h0 : (0 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) = 0 := rfl
  have h1 : (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) = 0 := Eq.mp (congrFun h 0) h0
  have hent := congrFun (congrFun h1 ⟨()⟩) ⟨()⟩
  simp at hent

def family : Registration arena.{u, v} (type_of% @gram_power_transport.{u, v}) where
  actual := actualMatEq
  bridge := Iff.rfl
  variation := ⟨@gram_power_transport.{u, v}, rejectedMatFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actualMatEq rejectedMatFalse rejectedLaw
  dependence := dependenceMat

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gram_power_transport.{u, v}) (Realization matSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower.gram_power_transport.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower.GramTransport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matSignature (fun _ _ A B => A = B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GramTransport

namespace HSLipschitz

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ),
    R.readout () ()
      (hsNormSq (posPower A hA ((1 : ℂ) - (t : ℂ) * Complex.I) -
        posPower B hB ((1 : ℂ) - (t : ℂ) * Complex.I)))
      ((1 + t ^ 2) * hsNormSq (A - B))

private theorem rejectedLaw : ¬ arena.{u}.Law rejectedFalse := by
  intro h
  exact h (0 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) 0
    Matrix.PosSemidef.zero Matrix.PosSemidef.zero 0

def family : Registration arena.{u} (type_of% @hsNormSq_posPower_one_sub_I_le.{u}) where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@hsNormSq_posPower_one_sub_I_le.{u}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hsNormSq_posPower_one_sub_I_le.{u}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower.hsNormSq_posPower_one_sub_I_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower.HSLipschitz.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HSLipschitz

end Reg.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
