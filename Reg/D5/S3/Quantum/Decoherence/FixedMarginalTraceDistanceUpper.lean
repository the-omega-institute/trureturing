import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper
import Reg.Support.SingleDependentReadout

/-! Read the square root at the radicand in the general fixed-marginal bound. -/

namespace Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open LeanInformationAudit Matrix
open scoped BigOperators CStarAlgebra Matrix

set_option autoImplicit false
noncomputable section

private abbrev radicalSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization radicalSignature :=
  realize radicalSignature (fun _ _ x => Real.sqrt x) (fun x => nomatch x)

private def rejected : Realization radicalSignature :=
  realize radicalSignature (fun _ _ _ => -1) (fun x => nomatch x)

private abbrev radicalArena.{u, v} : Arena where
  signature := radicalSignature
  Law R := ∀ {S : Type u} {E : Type v} [Fintype S] [Fintype E]
    [DecidableEq S] [DecidableEq E] (a : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (X : DensityState (S × E)),
    let e := leakage a X
    distance a ha X ≤ (e + R.readout () () (4 * e - 3 * e ^ 2)) / 2

private theorem rejected_law.{u, v} : ¬ radicalArena.{u, v}.Law rejected := by
  intro h
  let a : ULift.{v} (Fin 2) → ℂ := fun i => ![1, 0] i.down
  have ha : star a ⬝ᵥ a = 1 := by
    change (∑ i : ULift.{v} (Fin 2), star (a i) * a i) = 1
    rw [← (Equiv.ulift : ULift.{v} (Fin 2) ≃ Fin 2).symm.sum_comp]
    norm_num [a, Fin.sum_univ_two]
  obtain ⟨X, he, hd⟩ := (lower_endpoint_attainable (S := ULift.{u} Unit) a ha 0).mpr (by simp)
  have hbad := h a ha X
  change distance a ha X ≤ (leakage a X + (-1)) / 2 at hbad
  rw [he, hd] at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence radicalSignature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change Real.sqrt 0 ≠ Real.sqrt 1
  norm_num

def generalUpperFamily.{u, v} :
    Registration radicalArena.{u, v} (type_of% @general_upper_bound.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@general_upper_bound.{u, v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    radicalArena.{u, v}.Law actual rejected rejected_law.{u, v}
  dependence := dependence

def generalUpperRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@general_upper_bound.{u, v}) (Realization radicalSignature) Unit Unit where
  unitName := .str ``generalUpperFamily "unit"
  realizationName := ``generalUpperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨radicalArena.{u, v}⟩
  objectArena := .source ⟨radicalArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source radicalArena.{u, v} ⟨generalUpperFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radicalSignature (fun _ _ x => Real.sqrt x) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper
