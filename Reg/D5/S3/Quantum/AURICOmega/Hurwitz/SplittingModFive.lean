import D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the matrix of a quaternion and of the preimage of a matrix in the
statements on the integer quaternions modulo five. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive

open _root_.D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (Quaternion)
open Omega.Hurwitz
open Omega.Hurwitz.FreeGroup

noncomputable section

namespace Homomorphism

private abbrev sig : Signature :=
  signature Unit (fun _ => Quaternion) (fun _ => Matrix5)

private def actual : Realization sig :=
  realize sig (fun _ _ q => quaternionSplit5 q) (fun e => nomatch e)

/-- Every quaternion is sent to the zero matrix. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => Matrix5.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ p q : Quaternion,
      quaternionSplit5 (p.add q) = (R.readout () () p).add (quaternionSplit5 q)) ∧
    (∀ p q : Quaternion, quaternionSplit5 (p.mul q) =
      (quaternionSplit5 p).mul (quaternionSplit5 q)) ∧
    quaternionSplit5 Quaternion.zero = Matrix5.zero ∧ quaternionSplit5 Quaternion.one = matrixOne

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (congrArg (fun A => A.a.toNat) (h.1 Quaternion.one Quaternion.zero)) (by decide)

private theorem dependence : ObservationalDependence sig actual :=
  fun () => ⟨(), Quaternion.zero, Quaternion.one,
    fun h => absurd (congrArg (fun A => A.a.toNat) h) (by decide)⟩

def source : Registration arena (type_of% @splitting_ring_homomorphism) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@splitting_ring_homomorphism, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@splitting_ring_homomorphism) (Realization sig) Unit Unit where
  unitName := .str ``splitting_ring_homomorphism "audit"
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
  readout := some (realize sig (fun _ _ q => quaternionSplit5 q)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Homomorphism

namespace Fibres

private abbrev sig : Signature :=
  signature Unit (fun _ => Matrix5) (fun _ => Quaternion)

private def actual : Realization sig :=
  realize sig (fun _ _ A => splitPreimage A) (fun e => nomatch e)

/-- Every matrix receives the quaternion zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => Quaternion.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ A : Matrix5, quaternionSplit5 (R.readout () () A) = A) ∧
    (∀ p q : Quaternion, quaternionSplit5 p = quaternionSplit5 q ↔ CongruentModFive p q) ∧
    ∀ q : Quaternion, quaternionSplit5 q = Matrix5.zero ↔ AllDivisibleByFive q

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (congrArg (fun A => A.a.toNat) (h.1 matrixOne)) (by decide)

private theorem dependence : ObservationalDependence sig actual :=
  fun () => ⟨(), Matrix5.zero, matrixOne, fun h =>
    absurd (congrArg (fun q => (quaternionSplit5 q).a.toNat) h) (by decide)⟩

def source : Registration arena (type_of% @splitting_surjective_fibres) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@splitting_surjective_fibres, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@splitting_surjective_fibres) (Realization sig) Unit Unit where
  unitName := .str ``splitting_surjective_fibres "audit"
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
  readout := some (realize sig (fun _ _ A => splitPreimage A)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fibres

end

end Reg.D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive
