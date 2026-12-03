import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
open _root_.D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Address)
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance (Axis)
abbrev directionSig : Signature := SingleDependentReadout.signature Unit (fun _ => Axis) (fun _ => Axis)
def directionActual : Realization directionSig := realize directionSig (fun _ _ x => x) (fun x => nomatch x)
def directionErased : Realization directionSig := realize directionSig (fun _ _ _ => (fun _ => 0)) (fun x => nomatch x)
private theorem directionDependence : ObservationalDependence directionSig directionActual := by
  intro _
  refine ⟨(),(fun _ => 0),(fun _ => 1),?_⟩
  intro e
  have z := congrFun e (0 : Fin 3)
  norm_num [directionActual,realize] at z

abbrev directionArena : Arena where
  signature := directionSig
  Law R := ∀ (n : ℕ),
    (∀ (w : Fin n → Address) (v : Axis) (i : Fin 3),
      (runAxis n w (R.readout () () v) i)^2=(v (i-offset w))^2) ∧
    (∀ w : Fin n → Address, returned w ↔ offset w=0) ∧
    3*side n 0=(8:ℤ)^n+2*(-4)^n ∧
    (∀ p q : Bool, bilateralCount n p q=
      (if p then side n 0 else (8:ℤ)^n-side n 0)*
      (if q then side n 0 else (8:ℤ)^n-side n 0))

private theorem directionFails : ¬ directionArena.Law directionErased := by
  intro h
  have e := (h 0).1 (fun i => Fin.elim0 i) (fun _ => (1:ℝ)) 0
  norm_num [directionErased,realize,runAxis] at e

def directionEvidence : Registration directionArena (type_of% (@native_word_counts)) where
  actual := directionActual
  bridge := Iff.rfl
  variation := ⟨@native_word_counts,directionErased,directionFails⟩
  sensitivity := SingleDependentReadout.sensitivity directionArena.Law directionActual directionErased directionFails
  dependence := directionDependence

def directionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_word_counts) (Realization directionSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner.native_word_counts.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner.directionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨directionArena⟩
  objectArena := .source ⟨directionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source directionArena ⟨directionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize directionSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the direction.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","body","body","body","fn","arg","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem half_ne : halfTurn ≠ 1 := by
  intro eq
  have h := congrArg (fun f : Equiv.Perm Axis => f (fun _ => 1) (1:Fin 3)) eq
  change (-1 : ℝ)*1=1 at h
  norm_num at h

abbrev transformSig : Signature := SingleDependentReadout.signature Unit (fun _ => (Equiv.Perm Axis)) (fun _ => (Equiv.Perm Axis))
def transformActual : Realization transformSig := realize transformSig (fun _ _ x => x) (fun x => nomatch x)
def transformErased : Realization transformSig := realize transformSig (fun _ _ _ => (1 : Equiv.Perm Axis)) (fun x => nomatch x)
private theorem transformDependence : ObservationalDependence transformSig transformActual := by
  intro _
  refine ⟨(),halfTurn,1,?_⟩
  change halfTurn≠1
  exact half_ne

abbrev transformArena : Arena where
  signature := transformSig
  Law R := ∀ {n : ℕ} (left right : Fin n → Address),
    (∀ x y : Equiv.Perm Axis, agree rotationFiber (wordPerm n left) (wordPerm n right) x y ↔
      R.readout () () y=x ∨ y=mirror halfTurn x ∧ transported halfTurn (wordPerm n left)*x=x*transported halfTurn (wordPerm n right)) ∧
    (returned left ∧ returned right → ∀ x : Equiv.Perm Axis,
      agree rotationFiber (wordPerm n left) (wordPerm n right) x (mirror halfTurn x)) ∧
    ((returned left ∧ ¬returned right ∨ ¬returned left ∧ returned right) →
      ∀ x y : Equiv.Perm Axis, agree rotationFiber (wordPerm n left) (wordPerm n right) x y → y=x)

private theorem transformFails : ¬ transformArena.Law transformErased := by
  intro h
  let empty : Fin 0 → Address := Fin.elim0
  have yes := ((@h 0 empty empty).1 (1:Equiv.Perm Axis) halfTurn).mpr (Or.inl rfl)
  have inside : halfTurn ∈ rotationFiber halfTurn := by simp [rotationFiber]
  rw [yes.1] at inside
  simp [rotationFiber,mirror,half_ne] at inside

def transformEvidence : Registration transformArena (type_of% (@native_ambiguity)) where
  actual := transformActual
  bridge := Iff.rfl
  variation := ⟨@native_ambiguity,transformErased,transformFails⟩
  sensitivity := SingleDependentReadout.sensitivity transformArena.Law transformActual transformErased transformFails
  dependence := transformDependence

def transformRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_ambiguity) (Realization transformSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner.native_ambiguity.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner.transformEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨transformArena⟩
  objectArena := .source ⟨transformArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transformArena ⟨transformEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transformSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the direction.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","body","body","arg","fn","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
