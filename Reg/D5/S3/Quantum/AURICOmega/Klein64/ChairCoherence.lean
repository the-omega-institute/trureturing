import D5.S3.Quantum.AURICOmega.Klein64.ChairCoherence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the forward coefficient of the repeated chair matrix at a pair of slots. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64.ChairCoherence

open _root_.ChairCoherence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

private abbrev Params := Σ S : Type u, Σ _ : S, Σ _ : Nat → Nat → S, Σ _ : Nat, Σ _ : Nat, Nat

private abbrev coeffSignature :=
  signature Params.{u} (fun _ => Nat) (fun p => p.1)

private def coefficient (p : Params.{u}) (v : Nat) : p.1 :=
  entry p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 v

private def actual : Realization coeffSignature.{u} :=
  realize _ (fun _ p v => coefficient p v) (fun e => nomatch e)

private def erased : Realization coeffSignature.{u} :=
  realize _ (fun _ p _ => p.2.1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := coeffSignature.{u}
  Law obs := ∀ {S : Type u} (n : Nat) (z : S) (conj : S → S), conj z = z →
    ∀ (B : Nat → Nat → S),
      (∀ g p i j, g ≤ n → p ≤ n → i ≤ n → j ≤ n → g ≠ p → i ≠ j →
        obs.readout () ⟨S, z, B, g, p, i⟩ j = conj (entry z B p g j i)) ↔
      ∃ c, conj c = c ∧ ∀ i j, i ≤ n → j ≤ n → i ≠ 0 → j ≠ 0 →
        B i j = if i = j then c else z

private abbrev Bit := ULift.{u} Bool

private theorem rejected : ¬ arena.{u}.Law erased := by
  intro law
  have h := (law (S := Bit.{u}) 1 ⟨false⟩ id rfl (fun _ _ => ⟨true⟩)).mpr
    ⟨⟨true⟩, rfl, fun i j hi hj h0 k0 => by
      have eq : i = j := by omega
      rw [ite_eq_left eq]⟩
  have bad := h 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Bool.false_ne_true (congrArg ULift.down bad)

private theorem depends : ObservationalDependence coeffSignature.{u} actual := by
  intro _
  refine ⟨⟨Bit.{u}, ⟨false⟩, fun _ _ => ⟨true⟩, 1, 0, 1⟩, 2, 0, ?_⟩
  exact fun h => Bool.false_ne_true (congrArg ULift.down h)

def coefficientSource :
    Registration arena.{u} (type_of% @adjoint_iff_scalar.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨adjoint_iff_scalar, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def coefficientAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjoint_iff_scalar.{u}) (Realization coeffSignature.{u}) Unit Unit where
  unitName := .str ``adjoint_iff_scalar "audit"
  realizationName := ``coefficientSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨coefficientSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize coeffSignature (fun _ p v => coefficient p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.ChairCoherence
    definition := none
    coordinates := #[0, 2, 5, 6, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Klein64.ChairCoherence
