import LeanInformationAuditInterface.Contract.Registration
import D5.S3.TotalVariation.HeightReuseIdentifiability
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic

noncomputable section
namespace Reg.D5.S3.TotalVariation.HeightReuseIdentifiability
open _root_.D5.S3.TotalVariation.HeightReuseIdentifiability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
universe u v

abbrev sig : Signature :=
  UniverseSingleReadout.signature (Type v) (fun Z => Z → ℝ) (fun Z => Z → ℝ)

def actual : Realization sig.{v} := realize sig (fun _ _ w => w) (fun x => nomatch x)
def vanished : Realization sig.{v} := realize sig (fun _ _ _ _ => 0) (fun x => nomatch x)

private theorem dependence : ObservationalDependence sig.{v} actual := by
  intro _
  refine ⟨ULift.{v} Unit, fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have := congrFun h (ULift.up ())
  norm_num [actual,realize] at this

abbrev arenaDeterminant : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {Z : Type v} [Fintype I] [Fintype Z] [DecidableEq I]
    (w : Z → ℝ) (x y : I → Z → ℝ),
    (momentMatrix (R.readout () Z w) x y).det = ∏ S : Finset I, ∑ z, w z * ∏ i ∈ S, (y i z - x i z)

private theorem badDeterminant : ¬ arenaDeterminant.{u,v}.Law vanished := by
  intro h
  let I := ULift.{u} Unit
  let Z := ULift.{v} Unit
  have b := @h I Z inferInstance inferInstance inferInstance
    (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1)
  rw [mask_moment_determinant] at b
  norm_num [vanished,realize,I,Z] at b
def evidenceDeterminant : Registration arenaDeterminant.{u,v} (type_of% (@mask_moment_determinant.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mask_moment_determinant.{u,v},vanished,badDeterminant⟩
  sensitivity := UniverseSingleReadout.sensitivity arenaDeterminant.Law actual vanished badDeterminant
  dependence := dependence

def registrationDeterminant : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mask_moment_determinant.{u,v}) (Realization sig.{v}) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeightReuseIdentifiability.mask_moment_determinant.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeightReuseIdentifiability.evidenceDeterminant
  realizationSource := none
  generated := false
  arena := .source ⟨arenaDeterminant.{u,v}⟩
  objectArena := .source ⟨arenaDeterminant.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaDeterminant.{u,v} ⟨evidenceDeterminant⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{v} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeightReuseIdentifiability
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","fn","arg","arg","fn","fn","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



abbrev arenaIdentifiability : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {Z : Type v} [Fintype I] [Fintype Z] [DecidableEq I]
    (w : Z → ℝ) (x y : I → Z → ℝ) (_hw : ∑ z, w z = 1),
    Set.InjOn (momentMatrix (R.readout () Z w) x y).mulVec ({p : Finset I → ℝ | (∀ T, 0 ≤ p T) ∧ ∑ T, p T = 1}) ↔
      ∀ S : Finset I, (∑ z, w z * ∏ i ∈ S, (y i z - x i z)) ≠ 0

private theorem badIdentifiability : ¬ arenaIdentifiability.{u,v}.Law vanished := by
  intro h
  let I := ULift.{u} Unit
  let Z := ULift.{v} Unit
  have b := @h I Z inferInstance inferInstance inferInstance
    (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1)
  specialize b (by simp [Z])
  have inj := b.mpr (by intro S; simp [Z])
  let p (T : Finset I) : ℝ := if T = ∅ then 1 else 0
  let q (T : Finset I) : ℝ := if T = Finset.univ then 1 else 0
  have hp : (∀ T, 0 ≤ p T) ∧ ∑ T, p T = 1 := by
    constructor
    · intro T; simp [p]; positivity
    · simp [p]
  have hq : (∀ T, 0 ≤ q T) ∧ ∑ T, q T = 1 := by
    constructor
    · intro T; simp [q]; positivity
    · simp [q]
  have eq := inj hp hq (by ext T; simp [momentMatrix,vanished,realize,Matrix.mulVec,dotProduct])
  have := congrFun eq ∅
  norm_num [p,q,I] at this
def evidenceIdentifiability : Registration arenaIdentifiability.{u,v} (type_of% (@mask_moment_identifiability.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mask_moment_identifiability.{u,v},vanished,badIdentifiability⟩
  sensitivity := UniverseSingleReadout.sensitivity arenaIdentifiability.Law actual vanished badIdentifiability
  dependence := dependence

def registrationIdentifiability : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mask_moment_identifiability.{u,v}) (Realization sig.{v}) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeightReuseIdentifiability.mask_moment_identifiability.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeightReuseIdentifiability.evidenceIdentifiability
  realizationSource := none
  generated := false
  arena := .source ⟨arenaIdentifiability.{u,v}⟩
  objectArena := .source ⟨arenaIdentifiability.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaIdentifiability.{u,v} ⟨evidenceIdentifiability⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{v} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeightReuseIdentifiability
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg","fn","arg","arg","fn","fn","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end Reg.D5.S3.TotalVariation.HeightReuseIdentifiability
