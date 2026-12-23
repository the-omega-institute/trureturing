import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
open _root_.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev cubeSignature := SingleDependentReadout.signature ℕ Trial (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => phaseScore p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 2) (fun e => nomatch e)

private def point (z a : Phase) : Trial 0 := ⟨fun _ => false,z,a,Fin.elim0⟩

private theorem point_score (z a : Phase) : phaseScore (point z a) = if a=0 then 1 else 0 := by
  classical
  have addr : (Finset.univ : Finset (Word 0))={∅} := by
    ext x
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _),fun _ => Finset.mem_univ _⟩
  change (Finset.univ.filter fun x : Word 0 =>
    a + (∑ i∈x,(Fin.elim0 i : Phase))=(0:ℤ) • z).card = _
  rw [addr,Finset.filter_singleton]
  by_cases h : a=0 <;> simp [h]

private theorem phase_point : ∃ z : Phase, z ≠ 0 := by
  refine ⟨((1/2:ℝ) : Phase),?_⟩
  intro zero
  have mem : (1/2:ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have h := (AddCircle.coe_eq_zero_iff_of_mem_Ico mem).1 zero
  norm_num at h

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  obtain ⟨z,hz⟩ := phase_point
  refine ⟨0,point z 0,point z z,?_⟩
  change phaseScore (point z 0)≠phaseScore (point z z)
  simp [point_score,hz]

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ {n : ℕ} (t : Trial n), nonwrapping n t.contrast →
    (∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ observer.readout () n t ≤ integerScore t c e) ∧
    ∀ (c : ℤ) (e : Fin n→ℤ), integerScore t c e ≤ phaseScore (install t c e)

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  obtain ⟨z,hz⟩ := phase_point
  have faith : nonwrapping 0 (point z 0).contrast := by
    intro k hk kill
    change k • z=0 at kill
    have bound : -1 ≤ k ∧ k ≤ 1 := by simpa using (abs_le.mp hk)
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl|rfl|rfl <;> simp_all
  obtain ⟨c,e,_,bad⟩ := (law (point z 0) faith).1
  have high : 2 ≤ integerScore (point z 0) c e := bad
  have upper : integerScore (point z 0) c e ≤ Fintype.card (Word 0) :=
    Finset.card_le_univ _
  simp [Word] at upper
  omega

def registrationEvidence : Registration cubeArena (type_of% (@integer_phase_fit_comparison)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@integer_phase_fit_comparison, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_phase_fit_comparison) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits.integer_phase_fit_comparison.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => phaseScore p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of exact circle matches on the supplied binary target.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","arg","body","arg","body","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
