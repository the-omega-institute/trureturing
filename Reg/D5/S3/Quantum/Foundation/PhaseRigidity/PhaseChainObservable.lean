import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable

/-! Source registrations for the phase-chain observable and its chapter applications. -/

noncomputable section
open LeanInformationAudit
open Set Matrix
open scoped Real
open _root_.D5.S3.Quantum.Foundation.PhaseChainObservable
open _root_.D5.S3.Quantum.Foundation.RayPhaseRigidity (PreservesRay)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable

private abbrev Chain (N : ℕ) := Fin (N + 1) → Circle
private abbrev Operator (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ

private abbrev scalarSignature : Signature where
  Params := ℕ
  State := Chain
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev operatorSignature : Signature where
  Params := ℕ
  State := Chain
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ => Operator
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem unit_sensitivity {A : Arena} {actual rejected : Realization A.signature}
    (role : A.signature.Role = Unit) (anchor : A.signature.Anchor = Empty)
    (h : ¬ A.Law rejected) : Sensitivity A actual := by
  have : Subsingleton A.signature.Role := role ▸ (inferInstance : Subsingleton Unit)
  have : IsEmpty A.signature.Anchor := anchor ▸ (inferInstance : IsEmpty Empty)
  constructor
  · intro i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
      Subsingleton.elim _ _, h⟩
  · exact isEmptyElim

private def flat (N : ℕ) : Chain N := fun _ => 1

private def oneEdgeFlip : Chain 1 := fun j => if j = 0 then 1 else -1

private theorem flat_failure : balancedFailure (1 : Circle) 1 = 0 := by
  norm_num [balancedFailure, Complex.normSq_apply]

private theorem flipped_failure : balancedFailure (1 : Circle) (-1) = 1 := by
  norm_num [balancedFailure, Complex.normSq_apply]

private theorem flat_energy (N : ℕ) : energy (flat N) = 0 := by
  simp [energy, flat, flat_failure]

private theorem flipped_energy : energy oneEdgeFlip = 1 := by
  simp [energy, oneEdgeFlip, flipped_failure]

private def imageActual : Realization scalarSignature :=
  realize scalarSignature (fun _ N z => @energy N z) (fun e => nomatch e)

private def scalarRejected : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 2) (fun e => nomatch e)

private def imageArena : Arena where
  signature := scalarSignature
  Law R := ∀ {N : ℕ} (_hN : 0 < N) (a b : Circle),
    R.readout () N '' {z : Chain N | z 0 = a ∧ z (Fin.last N) = b} =
      Icc (equalStepCost N (principalAngle a b))
        ((N : ℝ) - equalStepCost N
          (if Even N then principalAngle a b else π - principalAngle a b))

private theorem image_rejected : ¬ imageArena.Law scalarRejected := by
  intro h
  have hActual := phase_chain_image (N := 1) (by decide) 1 1
  have hz : (0 : ℝ) ∈ energy '' {z : Chain 1 | z 0 = 1 ∧ z (Fin.last 1) = 1} :=
    ⟨flat 1, ⟨rfl, rfl⟩, flat_energy 1⟩
  rw [hActual, ← h (N := 1) (by decide) 1 1] at hz
  obtain ⟨z, _, hzero⟩ := hz
  norm_num [scalarRejected, realize] at hzero

def imageFamily : Registration imageArena (type_of% @phase_chain_image) where
  actual := imageActual
  bridge := Iff.rfl
  variation := ⟨@phase_chain_image, scalarRejected, image_rejected⟩
  sensitivity := unit_sensitivity rfl rfl image_rejected
  dependence := by
    intro i
    refine ⟨(1 : ℕ), flat 1, oneEdgeFlip, ?_⟩
    change energy (flat 1) ≠ energy oneEdgeFlip
    rw [flat_energy, flipped_energy]
    exact zero_ne_one

private def operatorActual : Realization operatorSignature :=
  realize operatorSignature (fun _ _ z => Matrix.diagonal (fun i => (z i : ℂ)))
    (fun e => nomatch e)

private def operatorRejected : Realization operatorSignature :=
  realize operatorSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def operatorArena : Arena where
  signature := operatorSignature
  Law R := ∀ {N : ℕ} (A : Operator N)
    (_hA : A ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ)
    (_hcoord : ∀ i, PreservesRay A (Pi.single i 1)),
    ∃ z : Chain N, A = R.readout () N z ∧
      ∀ i j, i ≠ j →
        balancedRayFailure A i j = balancedFailure (z i) (z j) ∧
        balancedFailure (z i) (z j) = ‖(z i : ℂ) - (z j : ℂ)‖ ^ 2 / 4

private theorem operator_rejected : ¬ operatorArena.Law operatorRejected := by
  intro h
  have hcoord (i : Fin 1) : PreservesRay (1 : Operator 0) (Pi.single i 1) := by
    rw [PreservesRay, Matrix.one_mulVec]
    exact Submodule.mem_span_singleton_self (R := ℂ) _
  obtain ⟨z, he, _⟩ := h (N := 0) 1 ((Matrix.unitaryGroup _ _).one_mem) hcoord
  exact one_ne_zero (show (1 : Operator 0) = 0 from he)

def operatorFamily :
    Registration operatorArena (type_of% @balanced_failure_of_coordinate_tests) where
  actual := operatorActual
  bridge := Iff.rfl
  variation := ⟨@balanced_failure_of_coordinate_tests, operatorRejected, operator_rejected⟩
  sensitivity := unit_sensitivity rfl rfl operator_rejected
  dependence := by
    intro i
    refine ⟨(0 : ℕ), flat 0, fun _ => -1, ?_⟩
    intro h
    have he := congrArg (fun A : Operator 0 => A 0 0) h
    norm_num [operatorActual, realize, flat] at he

private def budgetActual : Realization scalarSignature :=
  realize scalarSignature (fun _ N z => balancedFailure (z 0) (z (Fin.last N)))
    (fun e => nomatch e)

private def budgetArena : Arena where
  signature := scalarSignature
  Law R := ∀ {N : ℕ} (_hN : 0 < N) (B : ℝ) (_hB : 0 ≤ B),
    IsGreatest {e : ℝ | ∃ z : Chain N, energy z ≤ B ∧ R.readout () N z = e}
      (Real.sin ((N : ℝ) * Real.arcsin (√(min B (equalStepCost N π) / (N : ℝ)))) ^ 2)

private theorem budget_rejected : ¬ budgetArena.Law scalarRejected := by
  intro h
  have hmax : Real.sin ((1 : ℝ) *
      Real.arcsin (√(min 0 (equalStepCost 1 π) / (1 : ℝ)))) ^ 2 = 0 := by
    rw [min_eq_left (by unfold equalStepCost; positivity)]
    simp
  obtain ⟨z, _, hz⟩ := (h (N := 1) (by decide) 0 le_rfl).1
  have he : (2 : ℝ) = Real.sin ((1 : ℝ) *
      Real.arcsin (√(min 0 (equalStepCost 1 π) / (1 : ℝ)))) ^ 2 := by
    simpa only [Nat.cast_one, scalarRejected, realize] using hz
  rw [hmax] at he
  norm_num at he

def budgetFamily : Registration budgetArena (type_of% @sharp_budget_attainment) where
  actual := budgetActual
  bridge := Iff.rfl
  variation := ⟨@sharp_budget_attainment, scalarRejected, budget_rejected⟩
  sensitivity := unit_sensitivity rfl rfl budget_rejected
  dependence := by
    intro i
    refine ⟨(1 : ℕ), flat 1, oneEdgeFlip, ?_⟩
    change balancedFailure (1 : Circle) 1 ≠
      balancedFailure (oneEdgeFlip 0) (oneEdgeFlip (Fin.last 1))
    simp [oneEdgeFlip, flat_failure, flipped_failure]

def imageRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_chain_image) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable.phase_chain_image.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable.imageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨imageArena⟩
  objectArena := .source ⟨imageArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source imageArena ⟨imageFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature
    (fun _ N z => @energy N z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def operatorRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_failure_of_coordinate_tests) (Realization operatorSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable.balanced_failure_of_coordinate_tests.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable.operatorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨operatorArena⟩
  objectArena := .source ⟨operatorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source operatorArena ⟨operatorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize operatorSignature
    (fun _ _ z => Matrix.diagonal (fun i => (z i : ℂ))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def budgetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_budget_attainment) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable.sharp_budget_attainment.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable.budgetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨budgetArena⟩
  objectArena := .source ⟨budgetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source budgetArena ⟨budgetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature
    (fun _ N z => balancedFailure (z 0) (z (Fin.last N))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg",
        "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Foundation.PhaseRigidity.PhaseChainObservable
