import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.BooleanCubePhaseMajority
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.BooleanCubePhaseMajority
open _root_.D5.S3.Observer.Conditioning.BooleanCubePhaseMajority
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev cubeSignature := SingleDependentReadout.signature ℕ Fit (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => agreement p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def zeroFit (c : ℂ) : Fit 0 := ⟨fun _ => false,c,Fin.elim0⟩

private theorem zero_score (c : ℂ) : agreement (zeroFit c) = if c=1 then 1 else 0 := by
  classical
  have h : (Finset.univ : Finset (Address 0))={∅} := by
    ext x
    have p : x=∅ := Subsingleton.elim _ _
    exact ⟨fun _ => Finset.mem_singleton.mpr p,fun _ => Finset.mem_univ _⟩
  unfold agreement
  change (Finset.univ.filter fun x => output (zeroFit c) x=sign ((zeroFit c).target x)).card=_
  rw [h]
  rw [Finset.filter_singleton]
  by_cases one : c=1 <;> simp [output,zeroFit,sign,one]

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  refine ⟨0,zeroFit 0,zeroFit 1,?_⟩
  change agreement (zeroFit 0)≠agreement (zeroFit 1)
  rw [zero_score,zero_score];norm_num

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ {n : ℕ} (f : Fit n),
    (Fintype.card (Address n)<2*observer.readout () n f → isSign f.offset ∧ ∀ i,isSign (f.slopes i)) ∧
      ∃ (c : ℂ) (g : Fin n → ℂ), isSign c ∧ (∀ i,isSign (g i)) ∧
        agreement f≤agreement (refit f c g)

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  have bad := (law (zeroFit 0)).1 (by change Fintype.card (Finset (Fin 0))<2*1; simp)
  have sign : isSign (0:ℂ) := bad.1
  norm_num [isSign] at sign

def registrationEvidence : Registration cubeArena (type_of% (@signed_fit_dominates)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@signed_fit_dominates, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_fit_dominates) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.BooleanCubePhaseMajority.signed_fit_dominates.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.BooleanCubePhaseMajority.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => agreement p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of exact complex matches for the supplied role table and phase fit.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.BooleanCubePhaseMajority
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg","domain","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.BooleanCubePhaseMajority
