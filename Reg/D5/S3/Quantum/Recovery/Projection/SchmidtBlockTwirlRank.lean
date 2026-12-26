import D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank.ProfileSaturation
open _root_.TwirlRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
universe u
private abbrev sig : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ I : Type u, Σ _ : Finset I, Σ _ : I → ℕ, I → ℕ) (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p k => profileRank p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {I : Type u} (s : Finset I) (d m : I → ℕ),
    (∀ i ∈ s, 0 < d i) → ∀ k : ℕ,
      (V.readout () ⟨I,s,d,m⟩ k = ∑ i ∈ s, d i*d i ↔ ∀ i ∈ s, d i ≤ m i*k)
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let I := ULift.{u} Unit
  have hc := h ({⟨()⟩} : Finset I) (fun _ => 1) (fun _ => 1) (by simp) 1
  simp [rejected, realize] at hc
private theorem dependence : ObservationalDependence sig.{u} actual := by
  classical
  intro i
  cases i
  let I := ULift.{u} Unit
  refine ⟨⟨I,({⟨()⟩} : Finset I),fun _ => 1,fun _ => 1⟩,0,1,?_⟩
  simp [actual, realize, profileRank]
def family : Registration arena.{u} (type_of% @_root_.TwirlRank.profileRank_saturated.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.TwirlRank.profileRank_saturated.{u},rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.TwirlRank.profileRank_saturated.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `TwirlRank.profileRank_saturated.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank.ProfileSaturation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p k => profileRank p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank.ProfileSaturation

namespace Reg.D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank.BlockUpper
open _root_.TwirlRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
universe u
private abbrev sig : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ I : Type u, Σ _ : Finset I, Σ d : I → ℕ, Σ _ : (i : I) → Fin (d i), I → ℝ) (fun p => (i : p.1) → Fin (p.2.2.1 i) → ℂ) (fun _ => ℝ)
private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p x => blockP p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {I : Type u} (s : Finset I) (d : I → ℕ)
    (j0 : (i : I) → Fin (d i)) (a : I → ℝ)
    (_ha : ∀ i ∈ s, 0 < a i) (_hd : ∀ i ∈ s, 0 < d i)
    (x : (i : I) → Fin (d i) → ℂ),
      V.readout () ⟨I,s,d,j0,a⟩ x ≤ (∑ i ∈ s, (d i : ℝ)) * blockQ s d a x
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let I := ULift.{u} Unit
  have hc := h ({⟨()⟩} : Finset I) (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (by simp) (by simp) (fun _ _ => 0)
  simp [rejected, realize, blockQ] at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig.{u} actual := by
  classical
  intro i
  cases i
  let I := ULift.{u} Unit
  refine ⟨⟨I,({⟨()⟩} : Finset I),fun _ => 1,fun _ => 0,fun _ => 1⟩,
    (fun _ _ => 0),(fun _ _ => 1),?_⟩
  simp [actual, realize, blockP]
def family : Registration arena.{u} (type_of% @_root_.TwirlRank.block_upper.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.TwirlRank.block_upper.{u},rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.TwirlRank.block_upper.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `TwirlRank.block_upper.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank.BlockUpper.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p x => blockP p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank
    definition := none
    coordinates := #[0,1,2,3,4]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.SchmidtBlockTwirlRank.BlockUpper

end
