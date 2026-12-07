import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
open _root_.D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
open _root_.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev cubeSignature := SingleDependentReadout.signature ℕ Window (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 2) (fun e => nomatch e)

private def point (z a : Phase) : Window 0 := ⟨⟨fun _ => false,z,a,Fin.elim0⟩,0⟩

private theorem point_score (z a : Phase) : observed (point z a) = if a=0 then 1 else 0 := by
  classical
  have addr : (Finset.univ : Finset (Word 0))={∅} := by
    ext x
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _),fun _ => Finset.mem_univ _⟩
  change (Finset.univ.filter fun x : Word 0 =>
    ‖a + (∑ i∈x,(Fin.elim0 i : Phase))-(0:ℤ) • z‖ ≤ 0).card = _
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
  change observed (point z 0)≠observed (point z z)
  simp [point_score,hz]

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ {n : ℕ} (p : Window n), 0≤p.radius → separated n p.trial.contrast p.radius →
    (∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ observer.readout () n p ≤ integerScore p.trial c e) ∧
    ∀ (c : ℤ) (e : Fin n→ℤ), integerScore p.trial c e ≤ noisyScore (install p.trial c e) p.radius

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  obtain ⟨z,hz⟩ := phase_point
  have faith : separated 0 (point z 0).trial.contrast (point z 0).radius := by
    intro impossible
    omega
  obtain ⟨c,e,_,bad⟩ := (law (point z 0) (by exact le_rfl) faith).1
  have high : 2 ≤ integerScore (point z 0).trial c e := bad
  have upper : integerScore (point z 0).trial c e ≤ Fintype.card (Word 0) := Finset.card_le_univ _
  simp [Word] at upper
  omega

def registrationEvidence : Registration cubeArena (type_of% (@stable_agreement_comparison)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@stable_agreement_comparison, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_agreement_comparison) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement.stable_agreement_comparison.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of measured circle residuals in the supplied closed angular window.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg","body","arg","body","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Edge

abbrev signature := SingleDependentReadout.signature ℕ Trial (fun _ => ℝ → ℕ)
def measured : Realization signature :=
  realize signature (fun _ _ t => noisyScore t) (fun e => nomatch e)
def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law observer := ∀ {n : ℕ} (t : Trial n) (ε : ℝ) (i : Fin n),
    Fintype.card (Word n) < 2 * observer.readout () n t ε →
      ∃ x, i ∉ x ∧ x ∈ retained t ε ∧ insert i x ∈ retained t ε

private theorem depends : ObservationalDependence signature measured := by
  intro _
  obtain ⟨z,hz⟩ := phase_point
  refine ⟨0,(point z 0).trial,(point z z).trial,?_⟩
  intro eq
  have value := congrFun eq 0
  change observed (point z 0) = observed (point z z) at value
  simp [point_score,hz] at value

private theorem erased_fails : ¬arena.Law erased := by
  intro law
  let t : Trial 1 := ⟨fun _ => false, 0, 0, fun _ => 0⟩
  have enough : Fintype.card (Word 1) < 2 * 2 := by simp [Word]
  obtain ⟨x, _, hx, _⟩ := law t (-1) 0 enough
  have bound := (Finset.mem_filter.mp hx).2
  have pos := norm_nonneg (offsetError t x)
  linarith

def registrationEvidence : Registration arena (type_of% (@edge)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@edge, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edge) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement.edge.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement.Edge.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => noisyScore t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","domain","arg","arg","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Edge

namespace Offset

abbrev arena : Arena where
  signature := Edge.signature
  Law observer := ∀ {n : ℕ} (t : Trial n) (ε : ℝ) (e : Fin n → ℤ) (allowed : ℤ → Prop),
    (∀ i, |e i| ≤ 1) →
    (∀ i, ‖t.increments i-e i • t.contrast‖ ≤ 2*ε) →
    (∀ x y : Word n, allowed (((∑ i∈x,e i)-(∑ i∈y,e i))-(value (t.role x)-value (t.role y)))) →
    (∀ k : ℤ, k ≠ 0 → |k| ≤ (((n+1)/2 : ℕ) : ℤ) + 1 → allowed k →
      2*((((n+1)/2 : ℕ) : ℝ)+1)*ε < ‖k • t.contrast‖) →
    0 ≤ ε → Fintype.card (Word n) < 2*(retained t ε).card →
    ∃ c : ℤ, observer.readout () n t ε ≤ integerScore t c e

private theorem erased_fails : ¬arena.Law Edge.erased := by
  intro law
  let t := (point 0 0).trial
  let e : Fin 0 → ℤ := Fin.elim0
  have admitted (x y : Word 0) :
      ((∑ i∈x,e i)-(∑ i∈y,e i))-(value (t.role x)-value (t.role y))=0 := by
    rw [Subsingleton.elim x y]
    simp
  have many : Fintype.card (Word 0) < 2*(retained t 0).card := by
    change Fintype.card (Word 0) < 2*observed (point 0 0)
    simp [Word,point_score]
  obtain ⟨c,tooMany⟩ := law t 0 e (fun k => k=0)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) admitted
    (fun _ nz _ zero => (nz zero).elim) le_rfl many
  have upper : integerScore t c e ≤ Fintype.card (Word 0) := Finset.card_le_univ _
  change 2 ≤ integerScore t c e at tooMany
  simp [Word] at upper
  omega

def registrationEvidence : Registration arena (type_of% (@majority_integer_offset)) where
  actual := Edge.measured
  bridge := Iff.rfl
  variation := ⟨@majority_integer_offset, Edge.erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law Edge.measured Edge.erased erased_fails
  dependence := Edge.depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@majority_integer_offset) (Realization Edge.signature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement.majority_integer_offset.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement.Offset.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Edge.signature (fun _ _ t => noisyScore t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","arg","body","fn","arg","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Offset

end Reg.D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
