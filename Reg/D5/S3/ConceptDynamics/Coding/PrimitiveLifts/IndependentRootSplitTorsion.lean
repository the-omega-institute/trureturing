import D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootCoherenceSeparation
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootSplitTorsion

open _root_.D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootCoherenceSeparation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped DirectSum

private abbrev splitLaw (m : ℕ) : Prop :=
  ∃ F : (⨁ n : ℕ, ZMod m) →+ G, ∃ R : G →+ (⨁ n : ℕ, ZMod m),
    R.comp F = AddMonoidHom.id _ ∧
      ∀ z : (⨁ n : ℕ, ZMod m), m • F z = 0

private abbrev signature : Signature where
  Params := ℕ
  State _ := Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev actual : Realization signature :=
  realize signature (fun _ m p => p ∧ splitLaw m) (fun e => nomatch e)

private abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ m : ℕ, 1 < m → R.readout () m True

private theorem actual_law : arena.Law actual := by
  intro m hm
  exact ⟨True.intro, split_torsion_direct_sum m hm⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h 2 (by decide))

private def family : Registration arena (type_of% split_torsion_direct_sum) where
  actual := actual
  bridge := by
    constructor
    · intro h m hm
      exact ⟨True.intro, h m hm⟩
    · intro h m hm
      exact (h m hm).2
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨2, False, True, ?_⟩
    change (False ∧ splitLaw 2) ≠ (True ∧ splitLaw 2)
    intro h
    have hp : splitLaw 2 := split_torsion_direct_sum 2 (by decide)
    have hq : (False : Prop) = True := by simpa [hp] using h
    simpa using hq

def registration : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    split_torsion_direct_sum (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootSplitTorsion.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m p => p ∧ splitLaw m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootCoherenceSeparation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"],
      stateBinder := 2,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootSplitTorsion
