import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.CayleyTables.EvansMammolitiWanless
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.ULift

/-! Source-bound registration of the row-order observation in Conjecture 4.1. -/

namespace Reg.D5.S3.Combinatorics.CayleyTables.EvansMammolitiWanless

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.EvansMammolitiWanless
open LeanInformationAudit Finset
open scoped Pointwise

noncomputable section
universe u

private abbrev Parameters := Σ G : Type u, Σ _ : Group G, Σ _ : DecidableEq G, Finset G

private abbrev signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => Finset p.1) (fun _ => ℕ)

private def symbolCount (p : Parameters.{u}) (Y : Finset p.1) : ℕ :=
  letI : Group p.1 := p.2.1
  letI : DecidableEq p.1 := p.2.2.1
  #(p.2.2.2 * Y)

private def actual : Realization signature.{u} :=
  realize signature (fun _ => symbolCount) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {G : Type u} [group : Group G] [deq : DecidableEq G] (X Y : Finset G),
    #(X * Y) < 2 * #X → 2 * #(X * Y) < 3 * #Y →
    ∃ R C : Finset G, X ⊆ R ∧ Y ⊆ C ∧ #R = r.readout () ⟨G, group, deq, X⟩ Y ∧
      #C = #(X * Y) ∧ IsCayleySubsquare R C (X * Y)

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let X : Finset (ULift.{u} (PUnit : Type)) := {1}
  obtain ⟨R, _, hR, _, hz, _, _⟩ :=
    h X X (by simp [X, singleton_mul_singleton]) (by simp [X, singleton_mul_singleton])
  have he : #R = 0 := hz
  have hm := hR (mem_singleton_self (1 : ULift.{u} (PUnit : Type)))
  exact (card_pos.mpr ⟨_, hm⟩).ne' he

private theorem depends : ObservationalDependence signature.{u} actual.{u} := by
  intro i
  let G := ULift.{u} (PUnit : Type)
  let p : Parameters.{u} := ⟨G, inferInstance, inferInstance, {1}⟩
  refine ⟨p, ∅, {1}, ?_⟩
  change #(({1} : Finset G) * ∅) ≠ #(({1} : Finset G) * {1})
  simp [singleton_mul_singleton]

def family : Registration arena.{u} (type_of% @conjecture_4_1.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@conjecture_4_1.{u}, rejected.{u}, rejected_law.{u}⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := depends.{u}

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjecture_4_1.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `EvansMammolitiWanless.conjecture_4_1.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ => symbolCount) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.CayleyTables.EvansMammolitiWanless
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.CayleyTables.EvansMammolitiWanless
