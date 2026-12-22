import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Words.RunLength.DestutterRecovery

/-! Source-bound audits for positional and sampled recovery from destuttering. -/

namespace Reg.D5.S1.Words.RunLength.DestutterRecovery

open _root_.D5.S1.Words.RunLength.DestutterRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

abbrev signature : Signature where
  Params := Σ A : Type u, DecidableEq A
  State p := List p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := List p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p l => by
    letI : DecidableEq p.1 := p.2
    exact l.destutter (· ≠ ·)) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev TestAlphabet := ULift.{u} Bool
private def testFalse : TestAlphabet.{u} := ⟨false⟩
private def testTrue : TestAlphabet.{u} := ⟨true⟩

private theorem actual_depends : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  refine ⟨⟨TestAlphabet.{u}, inferInstance⟩, [], [testFalse], ?_⟩
  change ([] : List TestAlphabet.{u}) ≠ [testFalse]
  decide

private theorem erased_sensitivity (law : Realization signature.{u} → Prop)
    (rejects : ¬ law erased.{u}) :
    Sensitivity ⟨signature.{u}, law⟩ actual.{u} := by
  constructor
  · intro i
    refine ⟨erased, ?_, rfl, rejects⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

namespace Positional

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [d : DecidableEq A] (l : List A) {i : Nat} (_ : i < l.length),
    (R.readout () ⟨A, d⟩ l)[prefixChanges l i]? = l[i]?

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have wrong := @h TestAlphabet.{u} inferInstance [testFalse] 0 (Nat.zero_lt_succ 0)
  change (none : Option TestAlphabet.{u}) = some testFalse at wrong
  cases wrong

def family : Registration arena.{u} (type_of% @getElemOpt_destutter_prefixChanges.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@getElemOpt_destutter_prefixChanges.{u}, erased, erased_fails⟩
  sensitivity := erased_sensitivity arena.Law erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@getElemOpt_destutter_prefixChanges.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S1.Words.RunLength.DestutterRecovery.getElemOpt_destutter_prefixChanges.__information_unit
  realizationName := `Reg.D5.S1.Words.RunLength.DestutterRecovery.Positional.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.RunLength.DestutterRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Positional

namespace Sampling

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [d : DecidableEq A] [Nontrivial A] (N : Nat) (S : Set (Fin N)),
    (∀ l m : List A, l.length = N → m.length = N →
      R.readout () ⟨A, d⟩ l = R.readout () ⟨A, d⟩ m →
      (∀ i : Fin N, i ∈ S → prefixChanges l i.val = prefixChanges m i.val) →
      l = m) ↔
    ∀ i : Fin N, 0 < i.val → i.val + 1 < N → i ∈ S

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  letI : Nontrivial TestAlphabet.{u} := ⟨⟨testFalse, testTrue, by decide⟩⟩
  have hcase := @h TestAlphabet.{u} inferInstance inferInstance 1 ∅
  have cover : ∀ i : Fin 1, 0 < i.val → i.val + 1 < 1 → i ∈ (∅ : Set (Fin 1)) := by
    intro i _ impossible
    omega
  have wrong := hcase.mpr cover [testFalse] [testTrue] rfl rfl rfl (by
    intro i hi
    exact (Set.notMem_empty i hi).elim)
  exact (by decide : ([testFalse] : List TestAlphabet.{u}) ≠ [testTrue]) wrong

def family : Registration arena.{u} (type_of% @sampled_recovery_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sampled_recovery_iff.{u}, erased, erased_fails⟩
  sensitivity := erased_sensitivity arena.Law erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sampled_recovery_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S1.Words.RunLength.DestutterRecovery.sampled_recovery_iff.__information_unit
  realizationName := `Reg.D5.S1.Words.RunLength.DestutterRecovery.Sampling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.RunLength.DestutterRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Sampling

end Reg.D5.S1.Words.RunLength.DestutterRecovery
