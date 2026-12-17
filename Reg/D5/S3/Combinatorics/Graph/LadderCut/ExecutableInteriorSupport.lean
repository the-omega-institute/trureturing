import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport
import Reg.Support.UniverseSingleReadout

/-! The literal support statements depend on the pointwise outputs of the
classifier and of the executable family at their respective inputs. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport

open LeanInformationAudit
open _root_.BipartiteLadder
open _root_.BipartiteLadder.ExecutableInteriorSupport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev ClassifierInput := Σ n : ℕ, Finset (Vertex n)

private abbrev ClassifierSignature :=
  signature ClassifierInput (fun p => Finset (Vertex p.1) → Bool) (fun _ => Bool)

private def classify : Realization ClassifierSignature :=
  realize ClassifierSignature (fun _ p test => test p.2) (fun e => nomatch e)

private def rejectAll : Realization ClassifierSignature :=
  realize ClassifierSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev classifierArena : Arena where
  signature := ClassifierSignature
  Law R := ∀ {n : ℕ} (t : Bool) (i : Fin n) (s : Bool)
      (hi : 3 ≤ i.val) (hnext : i.val + 1 < n) (A : Finset (Vertex n)),
    letI : NeZero n := ⟨by omega⟩
    R.readout () ⟨n, A⟩ (supportedFourBool t (show 3 ≤ n from by omega) (i, s)) = true ↔
      A ∈ supportedFourSets t (by omega) (i, s)

private theorem rejectAll_invalid : ¬ classifierArena.Law rejectAll := by
  intro bad
  let twisted := separatedGapsInput.1
  let m := separatedGapsInput.2.1
  let A := separatedGapsInput.2.2
  have accepted : supportedFourBool twisted (by decide) m A = true := by decide
  have literal := (supportedFourBool_eq_true_iff twisted m.1 m.2
    (by decide) (by decide) A).mp accepted
  exact Bool.false_ne_true ((bad twisted m.1 m.2 (by decide) (by decide) A).mpr literal)

private theorem classifier_varies : ObservationalDependence ClassifierSignature classify := by
  rintro ⟨⟩
  refine ⟨⟨5, separatedGapsInput.2.2⟩,
    supportedFourBool separatedGapsInput.1 (by decide) separatedGapsInput.2.1,
    (fun _ => false), ?_⟩
  decide

def classifierEvidence :
    Registration classifierArena (type_of% @supportedFourBool_eq_true_iff) where
  actual := classify
  bridge := Iff.rfl
  variation := ⟨@supportedFourBool_eq_true_iff, rejectAll, rejectAll_invalid⟩
  sensitivity := sensitivity classifierArena.Law classify rejectAll rejectAll_invalid
  dependence := classifier_varies

def classifierRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@supportedFourBool_eq_true_iff) (Realization ClassifierSignature) Unit Unit where
  unitName := `BipartiteLadder.ExecutableInteriorSupport.supportedFourBool_eq_true_iff.audit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport.classifierEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨classifierArena⟩
  objectArena := .source ⟨classifierArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classifierArena ⟨classifierEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ClassifierSignature (fun _ p test => test p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev FamilyInput := Σ n : ℕ, Σ _ : Fin n, Bool

private abbrev FamilySignature :=
  signature FamilyInput (fun p => Vertex p.1 → Finset (Finset (Vertex p.1)))
    (fun p => Finset (Finset (Vertex p.1)))

private def enumerate : Realization FamilySignature :=
  realize FamilySignature (fun _ p sets => sets (p.2.1, p.2.2)) (fun e => nomatch e)

private def emptyFamily : Realization FamilySignature :=
  realize FamilySignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev familyArena : Arena where
  signature := FamilySignature
  Law R := ∀ {n : ℕ} (t : Bool) (i : Fin n) (s : Bool)
      (hi : 3 ≤ i.val) (hnext : i.val + 1 < n),
    letI : NeZero n := ⟨by omega⟩
    R.readout () ⟨n, i, s⟩ (executableSupportedFourSets t (show 3 ≤ n from by omega)) =
      supportedFourSets t (by omega) (i, s)

private theorem emptyFamily_invalid : ¬ familyArena.Law emptyFamily := by
  intro bad
  let twisted := separatedGapsInput.1
  let m := separatedGapsInput.2.1
  let A := separatedGapsInput.2.2
  have accepted : supportedFourBool twisted (by decide) m A = true := by decide
  have literal := (supportedFourBool_eq_true_iff twisted m.1 m.2
    (by decide) (by decide) A).mp accepted
  have eq : (∅ : Finset (Finset (Vertex 5))) = supportedFourSets twisted (by decide) m :=
    bad twisted m.1 m.2 (by decide) (by decide)
  exact Finset.notMem_empty _ (eq.symm ▸ literal)

private theorem family_varies : ObservationalDependence FamilySignature enumerate := by
  rintro ⟨⟩
  let m := separatedGapsInput.2.1
  refine ⟨⟨5, m.1, m.2⟩, executableSupportedFourSets separatedGapsInput.1 (by decide),
    (fun _ => ∅), ?_⟩
  decide

def familyEvidence : Registration familyArena (type_of% @executableSupportedFourSets_eq) where
  actual := enumerate
  bridge := Iff.rfl
  variation := ⟨@executableSupportedFourSets_eq, emptyFamily, emptyFamily_invalid⟩
  sensitivity := sensitivity familyArena.Law enumerate emptyFamily emptyFamily_invalid
  dependence := family_varies

def familyRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@executableSupportedFourSets_eq) (Realization FamilySignature) Unit Unit where
  unitName := `BipartiteLadder.ExecutableInteriorSupport.executableSupportedFourSets_eq.audit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport.familyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨familyArena⟩
  objectArena := .source ⟨familyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source familyArena ⟨familyEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize FamilySignature (fun _ p sets => sets (p.2.1, p.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport
