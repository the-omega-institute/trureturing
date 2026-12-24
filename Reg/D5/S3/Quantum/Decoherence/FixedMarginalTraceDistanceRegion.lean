import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceRegion
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the scalar bound and the two exact upper endpoints. -/

namespace Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceRegion

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open LeanInformationAudit Matrix
open scoped BigOperators CStarAlgebra Matrix

set_option autoImplicit false
noncomputable section

private abbrev endpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ e => Real.sqrt e) (fun x => nomatch x)

private def rejected : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ => -1) (fun x => nomatch x)

private def firstBasis.{v} (i : ULift.{v} (Fin 2)) : ℂ :=
  ![1, 0] i.down

private theorem firstBasis_unit.{v} : star (firstBasis.{v}) ⬝ᵥ firstBasis.{v} = 1 := by
  change (∑ i : ULift.{v} (Fin 2), star (firstBasis i) * firstBasis i) = 1
  rw [← (Equiv.ulift : ULift.{v} (Fin 2) ≃ Fin 2).symm.sum_comp]
  norm_num [firstBasis, Fin.sum_univ_two]

private abbrev endpointArena.{u, v} : Arena where
  signature := endpointSignature
  Law R := ∀ {S : Type u} {E : Type v} [Fintype S] [Fintype E]
    [DecidableEq S] [DecidableEq E] [Nonempty S] [Subsingleton S] [Nontrivial E]
    (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) (e d : ℝ),
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = d) ↔
    0 ≤ e ∧ e ≤ 1 ∧ e ≤ d ∧ d ≤ R.readout () () e

private theorem rejected_law.{u, v} : ¬ endpointArena.{u, v}.Law rejected := by
  intro h
  have hzero :=
    (scalar_system_region (S := ULift.{u} Unit) firstBasis.{v} firstBasis_unit 0 0).mpr (by simp)
  have hbad := ((h (S := ULift.{u} Unit) firstBasis.{v} firstBasis_unit 0 0).mp hzero).2.2.2
  change (0 : ℝ) ≤ -1 at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence endpointSignature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  change Real.sqrt 0 ≠ Real.sqrt 1
  norm_num

private abbrev scalarUpperArena.{u, v} : Arena where
  signature := endpointSignature
  Law R := ∀ {S : Type u} {E : Type v} [Fintype S] [Fintype E]
    [DecidableEq S] [DecidableEq E] [Subsingleton S] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (X : DensityState (S × E)),
    distance a ha X ≤ R.readout () () (leakage a X)

private theorem scalar_upper_rejected_law.{u, v} : ¬ scalarUpperArena.{u, v}.Law rejected := by
  intro h
  obtain ⟨X, _, hd⟩ := (scalar_system_region (S := ULift.{u} Unit)
    firstBasis.{v} firstBasis_unit 0 0).mpr (by simp)
  have hbad := h firstBasis.{v} firstBasis_unit X
  rw [hd] at hbad
  change (0 : ℝ) ≤ -1 at hbad
  norm_num at hbad

def scalarUpperFamily.{u, v} :
    Registration scalarUpperArena.{u, v} (type_of% @scalar_system_upper_bound.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_system_upper_bound.{u, v}, rejected, scalar_upper_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scalarUpperArena.{u, v}.Law actual rejected scalar_upper_rejected_law.{u, v}
  dependence := dependence

def scalarUpperRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@scalar_system_upper_bound.{u, v}) (Realization endpointSignature) Unit Unit where
  unitName := .str ``scalarUpperFamily "unit"
  realizationName := ``scalarUpperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scalarUpperArena.{u, v}⟩
  objectArena := .source ⟨scalarUpperArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarUpperArena.{u, v} ⟨scalarUpperFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ _ e => Real.sqrt e) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def scalarRegionFamily.{u, v} :
    Registration endpointArena.{u, v} (type_of% @scalar_system_region.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_system_region.{u, v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    endpointArena.{u, v}.Law actual rejected rejected_law.{u, v}
  dependence := dependence

def scalarRegionRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@scalar_system_region.{u, v}) (Realization endpointSignature) Unit Unit where
  unitName := .str ``scalarRegionFamily "unit"
  realizationName := ``scalarRegionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena.{u, v}⟩
  objectArena := .source ⟨endpointArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena.{u, v} ⟨scalarRegionFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ _ e => Real.sqrt e) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def nontrivialActual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ e => (e + Real.sqrt (4 * e - 3 * e ^ 2)) / 2)
    (fun x => nomatch x)

private abbrev nontrivialArena.{u, v} : Arena where
  signature := endpointSignature
  Law R := ∀ {S : Type u} {E : Type v} [Fintype S] [Fintype E]
    [DecidableEq S] [DecidableEq E] [Nontrivial S] [Nontrivial E]
    (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) (e d : ℝ),
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = d) ↔
    0 ≤ e ∧ e ≤ 1 ∧ e ≤ d ∧ d ≤ R.readout () () e

private theorem nontrivial_rejected_law.{u, v} : ¬ nontrivialArena.{u, v}.Law rejected := by
  intro h
  have hzero :=
    (nontrivial_system_region (S := ULift.{u} (Fin 2)) firstBasis.{v} firstBasis_unit 0 0).mpr
      (by norm_num)
  have hbad :=
    ((h (S := ULift.{u} (Fin 2)) firstBasis.{v} firstBasis_unit 0 0).mp hzero).2.2.2
  change (0 : ℝ) ≤ -1 at hbad
  norm_num at hbad

private theorem nontrivial_dependence :
    ObservationalDependence endpointSignature nontrivialActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  have hi : i = () := Subsingleton.elim _ _
  subst i
  norm_num [nontrivialActual, realize]

def nontrivialRegionFamily.{u, v} :
    Registration nontrivialArena.{u, v} (type_of% @nontrivial_system_region.{u, v}) where
  actual := nontrivialActual
  bridge := Iff.rfl
  variation := ⟨@nontrivial_system_region.{u, v}, rejected, nontrivial_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    nontrivialArena.{u, v}.Law nontrivialActual rejected nontrivial_rejected_law.{u, v}
  dependence := nontrivial_dependence

def nontrivialRegionRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nontrivial_system_region.{u, v}) (Realization endpointSignature) Unit Unit where
  unitName := .str ``nontrivialRegionFamily "unit"
  realizationName := ``nontrivialRegionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nontrivialArena.{u, v}⟩
  objectArena := .source ⟨nontrivialArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nontrivialArena.{u, v} ⟨nontrivialRegionFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature
    (fun _ _ e => (e + Real.sqrt (4 * e - 3 * e ^ 2)) / 2) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceRegion
