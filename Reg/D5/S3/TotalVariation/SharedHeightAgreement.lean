import LeanInformationAuditInterface.Contract.Registration
import D5.S3.TotalVariation.SharedHeightAgreement
import Reg.Support.DependentFamily
import Mathlib.Tactic

noncomputable section
namespace Reg.D5.S3.TotalVariation.SharedHeightAgreement
open _root_.D5.S3.TotalVariation.SharedHeightAgreement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
universe u v t

abbrev sig : Signature where
  Params := Type v
  State H := H → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ H := H → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig.{v} := realize sig (fun _ _ w => w) (fun x => nomatch x)
def vanished : Realization sig.{v} := realize sig (fun _ _ _ _ => 0) (fun x => nomatch x)

private theorem dependence : ObservationalDependence sig.{v} actual := by
  intro _
  refine ⟨ULift.{v} Unit, fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have := congrFun h (ULift.up ())
  norm_num [actual,realize] at this

abbrev arenaMoment : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {H : Type v} {K : Type t} [Fintype I] [Fintype H] [Fintype K] [DecidableEq I]
    (w : H → ℝ) (v : K → ℝ) (a : I → H → ℝ)
    (b : I → K → ℝ) (M S : Finset I),
    walsh S (agreementLaw (R.readout () H w) v a b M) =
      (∑ h, w h * (gateProduct a S h * gateProduct a (S∩M) h)) *
      (∑ k, v k * gateProduct b (S\M) k)

private theorem badMoment : ¬ arenaMoment.{u,v,t}.Law vanished := by
  intro h
  let I := ULift.{u} Unit
  let H := ULift.{v} Unit
  let K := ULift.{t} Unit
  have b := @h I H K inferInstance inferInstance inferInstance inferInstance
    (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) Finset.univ Finset.univ
  norm_num [agreementLaw,walsh,character,gateProduct,bitSign,vanished,realize,I,H,K] at b
def evidenceMoment : Registration arenaMoment.{u,v,t} (type_of% (@agreement_walsh_moments.{u,v,t})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@agreement_walsh_moments.{u,v,t},vanished,badMoment⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨vanished,?_,rfl,badMoment⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registrationMoment : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@agreement_walsh_moments.{u,v,t}) (Realization sig.{v}) Unit Unit where
  unitName := `D5.S3.TotalVariation.SharedHeightAgreement.agreement_walsh_moments.audit
  realizationName := `Reg.D5.S3.TotalVariation.SharedHeightAgreement.evidenceMoment
  realizationSource := none
  generated := false
  arena := .source ⟨arenaMoment.{u,v,t}⟩
  objectArena := .source ⟨arenaMoment.{u,v,t}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaMoment.{u,v,t} ⟨evidenceMoment⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{v} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.SharedHeightAgreement
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","arg","fn","fn","fn","fn","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



abbrev arenaCell : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {H : Type v} {K : Type t} [Fintype I] [Fintype H] [Fintype K] [DecidableEq I]
    (w : H → ℝ) (v : K → ℝ) (a : I → H → ℝ)
    (b : I → K → ℝ) (M : Finset I) (o : I → Bool),
    (2:ℝ)^Fintype.card I * agreementLaw (R.readout () H w) v a b M o =
      ∑ S : Finset I, character S o *
        ((∑ h, w h*(gateProduct a S h*gateProduct a (S∩M) h)) *
         (∑ k, v k*gateProduct b (S\M) k))

private theorem badCell : ¬ arenaCell.{u,v,t}.Law vanished := by
  intro h
  let I := ULift.{u} Unit
  let H := ULift.{v} Unit
  let K := ULift.{t} Unit
  have b := @h I H K inferInstance inferInstance inferInstance inferInstance
    (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) Finset.univ (fun _ => true)
  norm_num [agreementLaw,walsh,character,gateProduct,bitSign,vanished,realize,I,H,K] at b
def evidenceCell : Registration arenaCell.{u,v,t} (type_of% (@agreement_cell_reconstruction.{u,v,t})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@agreement_cell_reconstruction.{u,v,t},vanished,badCell⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨vanished,?_,rfl,badCell⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registrationCell : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@agreement_cell_reconstruction.{u,v,t}) (Realization sig.{v}) Unit Unit where
  unitName := `D5.S3.TotalVariation.SharedHeightAgreement.agreement_cell_reconstruction.audit
  realizationName := `Reg.D5.S3.TotalVariation.SharedHeightAgreement.evidenceCell
  realizationSource := none
  generated := false
  arena := .source ⟨arenaCell.{u,v,t}⟩
  objectArena := .source ⟨arenaCell.{u,v,t}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaCell.{u,v,t} ⟨evidenceCell⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{v} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.SharedHeightAgreement
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","arg","fn","fn","fn","fn","fn","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end Reg.D5.S3.TotalVariation.SharedHeightAgreement
