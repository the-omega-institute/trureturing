import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the leakage bounds and the attained diagonal. -/

namespace Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open LeanInformationAudit Matrix
open scoped BigOperators CStarAlgebra Matrix

set_option autoImplicit false
noncomputable section

private def firstBasis.{v} (i : ULift.{v} (Fin 2)) : ℂ :=
  ![1, 0] i.down

private theorem firstBasis_unit.{v} : star firstBasis.{v} ⬝ᵥ firstBasis.{v} = 1 := by
  change (∑ i : ULift.{v} (Fin 2), star (firstBasis i) * firstBasis i) = 1
  rw [← (Equiv.ulift : ULift.{v} (Fin 2) ≃ Fin 2).symm.sum_comp]
  norm_num [firstBasis, Fin.sum_univ_two]

private abbrev LeakageParameters.{u, v} :=
  Σ S : Type u, Σ E : Type v, Σ _ : Fintype S, Σ _ : Fintype E,
    Σ _ : DecidableEq S, Σ _ : DecidableEq E, E → ℂ

private abbrev leakageState.{u, v} (p : LeakageParameters.{u, v}) : Type (max u v) :=
  match p with
  | ⟨S, E, fS, fE, decS, decE, _⟩ =>
    letI := fS
    letI := fE
    letI := decS
    letI := decE
    DensityState (S × E)

private abbrev leakageSignature.{u, v} : Signature where
  Params := LeakageParameters.{u, v}
  State := leakageState
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def leakageReadout.{u, v} (p : LeakageParameters.{u, v}) : leakageState p → ℝ :=
  match p with
  | ⟨S, E, fS, fE, decS, decE, a⟩ =>
    letI := fS
    letI := fE
    letI := decS
    letI := decE
    leakage (S := S) (E := E) a

private def leakageActual.{u, v} : Realization leakageSignature.{u, v} :=
  realize leakageSignature (fun _ => leakageReadout) (fun x => nomatch x)

private def leakageRejected.{u, v} : Realization leakageSignature.{u, v} :=
  realize leakageSignature (fun _ _ _ => 2) (fun x => nomatch x)

private theorem leakage_dependence.{u, v} : ObservationalDependence leakageSignature.{u, v}
    leakageActual := by
  intro i
  obtain ⟨X, hX, _⟩ :=
    (lower_endpoint_attainable (S := ULift.{u} Unit) firstBasis.{v} firstBasis_unit 0).mpr (by simp)
  obtain ⟨Y, hY, _⟩ :=
    (lower_endpoint_attainable (S := ULift.{u} Unit) firstBasis.{v} firstBasis_unit 1).mpr (by simp)
  refine ⟨⟨ULift.{u} Unit, ULift.{v} (Fin 2), inferInstance, inferInstance,
    inferInstance, inferInstance, firstBasis.{v}⟩, X, Y, ?_⟩
  change leakage firstBasis.{v} X ≠ leakage firstBasis.{v} Y
  rw [hX, hY]
  exact zero_ne_one

private theorem leakage_sensitivity.{u, v} (A : Arena) (h : A.signature = leakageSignature.{u, v}) :
    ∀ (bad : Realization A.signature), (¬ A.Law bad) →
      ∀ (actual : Realization A.signature), Sensitivity A actual := by
  rcases A with ⟨signature, law⟩
  change signature = leakageSignature.{u, v} at h
  subst signature
  intro bad hbad actual
  constructor
  · intro i
    refine ⟨bad, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, hbad⟩
    funext anchor
    exact nomatch anchor
  · intro anchor
    exact nomatch anchor

private abbrev lowerArena.{u, v} : Arena where
  signature := leakageSignature.{u, v}
  Law R := ∀ {S : Type u} {E : Type v} [fS : Fintype S] [fE : Fintype E]
    [decS : DecidableEq S] [decE : DecidableEq E] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (X : DensityState (S × E)),
    0 ≤ leakage a X ∧ R.readout () ⟨S, E, fS, fE, decS, decE, a⟩ X ≤ 1 ∧
      leakage a X ≤ distance a ha X ∧
      (distance a ha X = leakage a X ↔
        retained a * CStarMatrix.ofMatrix.symm X.val * (1 - retained a) = 0)

private theorem lower_rejected.{u, v} : ¬ lowerArena.{u, v}.Law leakageRejected := by
  intro h
  obtain ⟨X, _, _⟩ :=
    (lower_endpoint_attainable (S := ULift.{u} Unit) firstBasis.{v} firstBasis_unit 0).mpr (by simp)
  have hbad := (h firstBasis.{v} firstBasis_unit X).2.1
  change (2 : ℝ) ≤ 1 at hbad
  norm_num at hbad

private abbrev endpointsArena.{u, v} : Arena where
  signature := leakageSignature.{u, v}
  Law R := ∀ {S : Type u} {E : Type v} [fS : Fintype S] [fE : Fintype E]
    [decS : DecidableEq S] [decE : DecidableEq E] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (X : DensityState (S × E))
    (_ : leakage a X = 0 ∨ leakage a X = 1),
    distance a ha X = R.readout () ⟨S, E, fS, fE, decS, decE, a⟩ X

private theorem endpoints_rejected.{u, v} : ¬ endpointsArena.{u, v}.Law leakageRejected := by
  intro h
  obtain ⟨X, he, hd⟩ :=
    (lower_endpoint_attainable (S := ULift.{u} Unit) firstBasis.{v} firstBasis_unit 0).mpr (by simp)
  have hbad := h firstBasis.{v} firstBasis_unit X (Or.inl he)
  rw [hd] at hbad
  change (0 : ℝ) = 2 at hbad
  norm_num at hbad

private abbrev cutoffSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Bool)

private def cutoffActual : Realization cutoffSignature :=
  realize cutoffSignature (fun _ _ e => decide (e ≤ 1)) (fun x => nomatch x)

private def cutoffRejected : Realization cutoffSignature :=
  realize cutoffSignature (fun _ _ _ => false) (fun x => nomatch x)

private abbrev cutoffArena.{u, v} : Arena where
  signature := cutoffSignature
  Law R := ∀ {S : Type u} {E : Type v} [Fintype S] [Fintype E]
    [DecidableEq S] [DecidableEq E] [Nonempty S] [Nontrivial E]
    (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) (e : ℝ),
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = e) ↔
      0 ≤ e ∧ R.readout () () e = true

private theorem cutoff_bridge.{u, v} : (type_of% @lower_endpoint_attainable.{u, v}) ↔
    cutoffArena.{u, v}.Law cutoffActual := by
  simp only [cutoffActual, realize, decide_eq_true_eq]

private theorem cutoff_rejected.{u, v} : ¬ cutoffArena.{u, v}.Law cutoffRejected := by
  intro h
  have hzero := (lower_endpoint_attainable (S := ULift.{u} Unit)
    firstBasis.{v} firstBasis_unit 0).mpr (by simp)
  have hbad := ((h (S := ULift.{u} Unit) firstBasis.{v} firstBasis_unit 0).mp hzero).2
  change false = true at hbad
  contradiction

private theorem cutoff_dependence : ObservationalDependence cutoffSignature cutoffActual := by
  intro _
  refine ⟨(), 0, 2, ?_⟩
  change decide ((0 : ℝ) ≤ 1) ≠ decide ((2 : ℝ) ≤ 1)
  norm_num

def lowerFamily.{u, v} :
    Registration lowerArena.{u, v} (type_of% @lower_endpoint.{u, v}) where
  actual := leakageActual
  bridge := Iff.rfl
  variation := ⟨@lower_endpoint.{u, v}, leakageRejected, lower_rejected⟩
  sensitivity := leakage_sensitivity lowerArena rfl _ lower_rejected _
  dependence := leakage_dependence

def lowerRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lower_endpoint.{u, v}) (Realization leakageSignature.{u, v}) Unit Unit where
  unitName := .str ``lowerFamily "unit"
  realizationName := ``lowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena.{u, v}⟩
  objectArena := .source ⟨lowerArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowerArena.{u, v} ⟨lowerFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leakageSignature (fun _ => leakageReadout) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def endpointsFamily.{u, v} :
    Registration endpointsArena.{u, v} (type_of% @distance_at_leakage_endpoints.{u, v}) where
  actual := leakageActual
  bridge := Iff.rfl
  variation := ⟨@distance_at_leakage_endpoints.{u, v}, leakageRejected, endpoints_rejected⟩
  sensitivity := leakage_sensitivity endpointsArena rfl _ endpoints_rejected _
  dependence := leakage_dependence

def endpointsRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@distance_at_leakage_endpoints.{u, v}) (Realization leakageSignature.{u, v}) Unit Unit where
  unitName := .str ``endpointsFamily "unit"
  realizationName := ``endpointsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointsArena.{u, v}⟩
  objectArena := .source ⟨endpointsArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointsArena.{u, v} ⟨endpointsFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leakageSignature (fun _ => leakageReadout) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cutoffFamily.{u, v} :
    Registration cutoffArena.{u, v} (type_of% @lower_endpoint_attainable.{u, v}) where
  actual := cutoffActual
  bridge := cutoff_bridge
  variation := ⟨cutoff_bridge.mp (@lower_endpoint_attainable.{u, v}),
    cutoffRejected, cutoff_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    cutoffArena.Law cutoffActual cutoffRejected cutoff_rejected
  dependence := cutoff_dependence

def cutoffRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lower_endpoint_attainable.{u, v}) (Realization cutoffSignature) Unit Unit where
  unitName := .str ``cutoffFamily "unit"
  realizationName := ``cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cutoffArena.{u, v}⟩
  objectArena := .source ⟨cutoffArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutoffArena.{u, v} ⟨cutoffFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cutoffSignature (fun _ _ e => decide (e ≤ 1)) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def originActual : Realization cutoffSignature :=
  realize cutoffSignature (fun _ _ e => decide (e = 0)) (fun x => nomatch x)

private abbrev originArena.{u, v} : Arena where
  signature := cutoffSignature
  Law R := ∀ {S : Type u} {E : Type v} [Fintype S] [Fintype E]
    [DecidableEq S] [DecidableEq E] [Nonempty S] [Subsingleton E]
    (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) (e d : ℝ),
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = d) ↔
      R.readout () () e = true ∧ d = 0

private theorem origin_bridge.{u, v} : (type_of% @singleton_environment_region.{u, v}) ↔
    originArena.{u, v}.Law originActual := by
  simp only [originActual, realize, decide_eq_true_eq]

private theorem origin_rejected.{u, v} : ¬ originArena.{u, v}.Law cutoffRejected := by
  intro h
  let a : ULift.{v} Unit → ℂ := fun _ => 1
  have ha : star a ⬝ᵥ a = 1 := by simp [dotProduct, a]
  have hzero := (singleton_environment_region (S := ULift.{u} Unit) a ha 0 0).mpr ⟨rfl, rfl⟩
  have hbad := ((h (S := ULift.{u} Unit) a ha 0 0).mp hzero).1
  change false = true at hbad
  contradiction

private theorem origin_dependence : ObservationalDependence cutoffSignature originActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change decide ((0 : ℝ) = 0) ≠ decide ((1 : ℝ) = 0)
  norm_num

def originFamily.{u, v} :
    Registration originArena.{u, v} (type_of% @singleton_environment_region.{u, v}) where
  actual := originActual
  bridge := origin_bridge
  variation := ⟨origin_bridge.mp (@singleton_environment_region.{u, v}),
    cutoffRejected, origin_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    originArena.Law originActual cutoffRejected origin_rejected
  dependence := origin_dependence

def originRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@singleton_environment_region.{u, v}) (Realization cutoffSignature) Unit Unit where
  unitName := .str ``originFamily "unit"
  realizationName := ``originFamily
  realizationSource := none
  generated := false
  arena := .source ⟨originArena.{u, v}⟩
  objectArena := .source ⟨originArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source originArena.{u, v} ⟨originFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cutoffSignature (fun _ _ e => decide (e = 0)) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
