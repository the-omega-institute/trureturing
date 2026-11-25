import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenPrefixPowers

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenPrefixPowers

open _root_.D5.S3.ConceptDynamics.InformationEscape
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace QuotientAction

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenPrefixPowers

private def testRows : Vector (List (Fin 2)) 2 := #v[[0], []]

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ K : ℕ, Σ _ : Vector (List (Fin K)) K, Fin K → ℤ)
    (fun p => Fin p.1) (fun _ => ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ p i => ((p.2.1[i.val] : Multiset (Fin p.1)).map p.2.2).sum)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {K : ℕ} (rows : Vector (List (Fin K)) K) (v : Fin K → ℤ) (i : Fin K),
    (quotientTransfer rows).mulVec v i = R.readout () ⟨K, rows, v⟩ i

abbrev sourceScope := type_of% (@quotient_mulVec)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (quotient_mulVec testRows (fun _ => 1) 0).symm.trans (h testRows (fun _ => 1) 0)
  have nonzero : ((testRows[0] : Multiset (Fin 2)).map (fun _ => (1 : ℤ))).sum ≠ 0 := by
    decide +kernel
  exact nonzero eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨2, testRows, fun _ => 1⟩, 0, 1, ?_⟩
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@quotient_mulVec), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@quotient_mulVec) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenPrefixPowers.quotient_mulVec.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenPrefixPowers.QuotientAction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ p i => ((p.2.1[i.val] : Multiset (Fin p.1)).map p.2.2).sum)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenPrefixPowers
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuotientAction

namespace PrefixStepsAudit

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenPrefixPowers

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 25) (fun _ => Fin 50 → ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ k => asPowerTable prefixPowers k)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ k : Fin 24,
    R.readout () () k.succ =
      (quotientTransfer c7QuotientRows).mulVec
        (asPowerTable prefixPowers k.castSucc)

abbrev sourceScope := type_of% (@prefixSteps)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (prefixSteps 0).trans (h 0).symm
  have atFirst := congrFun eq 0
  have nonzero : asPowerTable prefixPowers 1 0 ≠ 0 := by decide +kernel
  exact nonzero atFirst

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  intro eq
  have atFirst := congrFun eq 0
  have different : asPowerTable prefixPowers 0 0 ≠ asPowerTable prefixPowers 1 0 := by
    decide +kernel
  exact different atFirst

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@prefixSteps), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@prefixSteps) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenPrefixPowers.prefixSteps.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenPrefixPowers.PrefixStepsAudit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ k => asPowerTable prefixPowers k)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenPrefixPowers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrefixStepsAudit

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenPrefixPowers
