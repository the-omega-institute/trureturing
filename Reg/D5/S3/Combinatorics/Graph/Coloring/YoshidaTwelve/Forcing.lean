import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Forcing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the upper index test of the joined ranges. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Forcing

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Coloring

open YoshidaTwelve

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Nat (fun _ => Nat) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ stop i => decide (i < stop)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {P : Nat → Prop} {start mid stop : Nat},
    (∀ i, start ≤ i → i < mid → P i) →
    (∀ i, mid ≤ i → i < stop → P i) →
    ∀ i, start ≤ i → R.readout () stop i = true → P i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have falseBound : 1 < 1 := @h (· < 1) 0 0 1
    (fun i _ hi => (Nat.not_lt_zero i hi).elim) (fun _ _ hi => hi) 1 (by decide) rfl
  exact (Nat.lt_irrefl 1) falseBound

noncomputable def sourceRegistration : Registration arena (type_of% (@split_cover)) where
  actual := actual
  bridge := ⟨fun h _ _ _ _ left right i hl hh => h left right i hl (of_decide_eq_true hh),
    fun h _ _ _ _ left right i hl hh => h left right i hl (decide_eq_true hh)⟩
  variation := ⟨fun left right i hl hh => split_cover left right i hl (of_decide_eq_true hh),
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨1, 0, 1, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@split_cover) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Forcing.split_cover.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Forcing.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ stop i => decide (i < stop)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Forcing
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Forcing
