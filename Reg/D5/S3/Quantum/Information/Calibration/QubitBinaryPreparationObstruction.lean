import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction

namespace Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def leReadout : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)
def eqReadout : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)
def ltReadout : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)
def bad : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem leDependence : ObservationalDependence signature leReadout := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have h := congrFun he 0
  norm_num [leReadout, realize] at h

private theorem eqDependence : ObservationalDependence signature eqReadout := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have h := congrFun he 0
  norm_num [eqReadout, realize] at h

private theorem ltDependence : ObservationalDependence signature ltReadout := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have h := congrFun he 1
  norm_num [ltReadout, realize] at h

abbrev featureArena : Arena where
  signature := signature
  Law R := ∀ (a b : Bloch), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    ∀ (p q : ℝ), p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      R.readout () () |feature ((1-p)•a+p•b)-feature ((1-q)•a+q•b)| |p-q|

private theorem featureBad : ¬ featureArena.Law bad := by
  intro h
  exact h 0 0 (by simp) (by simp) 0 0 (by norm_num) (by norm_num)

abbrev binaryArena : Arena where
  signature := signature
  Law R := ∀ (a b : Ball) (p q : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1),
      R.readout () () (counterDistance (mix a b p hp) (mix a b q hq)) |p-q|

private theorem binaryBad : ¬ binaryArena.Law bad := by
  intro h
  exact h witnessLeft witnessLeft 0 0 (by norm_num) (by norm_num)

abbrev processingArena : Arena where
  signature := signature
  Law R := ∀ (S : BallMap) (x y : Ball),
    R.readout () () (counterDistance (act S x) (act S y)) (counterDistance x y)

private theorem processingBad : ¬ processingArena.Law bad := by
  intro h
  exact h ⟨AffineMap.id ℝ Bloch, fun _ hx => hx⟩ witnessLeft witnessLeft

abbrev diameterArena : Arena where
  signature := signature
  Law R := ∀ (a b : Ball), ‖b.val-a.val‖ = 2 →
    ∀ (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1),
      R.readout () () (counterDistance (mix a b p hp) (mix a b q hq)) |p-q|

private theorem diameterBad : ¬ diameterArena.Law bad := by
  intro h
  let e : Bloch := WithLp.toLp 2 ![1,0,0]
  have he2 : ‖e‖^2 = 1 := by
    norm_num [e, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have he : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
  let a : Ball := ⟨-e, by simpa using he.le⟩
  let b : Ball := ⟨e, he.le⟩
  have hab : ‖b.val-a.val‖ = 2 := by
    change ‖e-(-e)‖ = 2
    rw [show e-(-e) = (2 : ℝ)•e by module, norm_smul, he]
    norm_num
  exact h a b hab 0 0 (by norm_num) (by norm_num)

abbrev witnessArena : Arena where
  signature := signature
  Law R := traceDistance witnessLeft witnessRight = 1/16 ∧
    273/(2048*Real.sqrt 3) ≤ counterDistance witnessLeft witnessRight ∧
    R.readout () () (1/16) (273/(2048*Real.sqrt 3))

private theorem witnessBad : ¬ witnessArena.Law bad := by
  intro h
  exact h.2.2

def featureFamily : Registration featureArena (type_of% (@binary_feature_bound)) where
  actual := leReadout
  bridge := Iff.rfl
  variation := ⟨@binary_feature_bound, bad, featureBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity featureArena.Law
    leReadout bad featureBad
  dependence := leDependence

def featureRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@binary_feature_bound) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.featureUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.featureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨featureArena⟩
  objectArena := .source ⟨featureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source featureArena ⟨featureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms featureFamily
def binaryFamily : Registration binaryArena (type_of% (@counter_binary)) where
  actual := leReadout
  bridge := Iff.rfl
  variation := ⟨@counter_binary, bad, binaryBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity binaryArena.Law
    leReadout bad binaryBad
  dependence := leDependence

def binaryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counter_binary) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.binaryUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.binaryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨binaryArena⟩
  objectArena := .source ⟨binaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source binaryArena ⟨binaryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms binaryFamily
def processingFamily : Registration processingArena (type_of% (@counter_data_processing)) where
  actual := leReadout
  bridge := Iff.rfl
  variation := ⟨@counter_data_processing, bad, processingBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity processingArena.Law
    leReadout bad processingBad
  dependence := leDependence

def processingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counter_data_processing) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.processingUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.processingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨processingArena⟩
  objectArena := .source ⟨processingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source processingArena ⟨processingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms processingFamily
def diameterFamily : Registration diameterArena (type_of% (@diameter_calibration)) where
  actual := eqReadout
  bridge := Iff.rfl
  variation := ⟨@diameter_calibration, bad, diameterBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity diameterArena.Law
    eqReadout bad diameterBad
  dependence := eqDependence

def diameterRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diameter_calibration) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.diameterUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.diameterFamily
  realizationSource := none
  generated := false
  arena := .source ⟨diameterArena⟩
  objectArena := .source ⟨diameterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source diameterArena ⟨diameterFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms diameterFamily
def witnessFamily : Registration witnessArena (type_of% (@strict_witness)) where
  actual := ltReadout
  bridge := Iff.rfl
  variation := ⟨@strict_witness, bad, witnessBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity witnessArena.Law
    ltReadout bad witnessBad
  dependence := ltDependence

def witnessRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strict_witness) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.witnessUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms witnessFamily

end
end Reg.D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction
