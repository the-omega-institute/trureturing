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
  Law R := ∀ {n : ℕ} (t : Bool) (hn : 3 ≤ n) (i : Fin n) (s : Bool)
      (hi : 4 ≤ i.val) (hnext : i.val + 1 < n) (A : Finset (Vertex n)),
    letI : NeZero n := ⟨by omega⟩
    R.readout () ⟨n, A⟩ (supportedFourBool t hn (i, s)) = true ↔
      A ∈ supportedFourSets t (by omega) (i, s)

private def separatedGaps : Finset (Vertex 6) :=
  {(0, false), (0, true), (2, false), (2, true)}

private theorem rejectAll_invalid : ¬ classifierArena.Law rejectAll := by
  intro bad
  have accepted : supportedFourBool false (by decide) ((4 : Fin 6), false) separatedGaps =
      true := by decide
  have literal := (supportedFourBool_eq_true_iff false (by decide) (4 : Fin 6) false
    (by decide) (by decide) separatedGaps).mp accepted
  exact Bool.false_ne_true ((bad false (by decide) (4 : Fin 6) false
    (by decide) (by decide) separatedGaps).mpr literal)

private theorem classifier_varies : ObservationalDependence ClassifierSignature classify := by
  rintro ⟨⟩
  refine ⟨⟨6, separatedGaps⟩,
    supportedFourBool false (by decide) ((4 : Fin 6), false), (fun _ => false), ?_⟩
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
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport.classifierEvidence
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
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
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
  Law R := ∀ {n : ℕ} (t : Bool) (hn : 3 ≤ n) (i : Fin n) (s : Bool)
      (hi : 4 ≤ i.val) (hnext : i.val + 1 < n),
    letI : NeZero n := ⟨by omega⟩
    R.readout () ⟨n, i, s⟩ (executableSupportedFourSets t hn) =
      supportedFourSets t (by omega) (i, s)

private theorem emptyFamily_invalid : ¬ familyArena.Law emptyFamily := by
  intro bad
  have accepted : supportedFourBool false (by decide) ((4 : Fin 6), false) separatedGaps =
      true := by decide
  have literal := (supportedFourBool_eq_true_iff false (by decide) (4 : Fin 6) false
    (by decide) (by decide) separatedGaps).mp accepted
  have eq : (∅ : Finset (Finset (Vertex 6))) = supportedFourSets false (by decide)
      ((4 : Fin 6), false) := bad false (by decide) (4 : Fin 6) false (by decide) (by decide)
  exact Finset.notMem_empty _ (eq.symm ▸ literal)

private theorem family_varies : ObservationalDependence FamilySignature enumerate := by
  rintro ⟨⟩
  refine ⟨⟨6, 4, false⟩, executableSupportedFourSets false (by decide), (fun _ => ∅), ?_⟩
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
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport.familyEvidence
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
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.ExecutableInteriorSupport
