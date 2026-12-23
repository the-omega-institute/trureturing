import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.Quandles.PrimeMedialRacks
import Reg.Support.DependentFamily

/-! Source-bound audit of the prime-order rack count difference. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.Quandles.PrimeMedialRacks
open scoped Quandles

namespace Reg.D5.S3.FiniteGroups.Quandles.PrimeMedialRacks

universe u

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ p => p - 2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ p => p - 2 + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ) (_hp : p.Prime),
    medialRackCount p - reductiveRackCount p = r.readout () () p ∧
    medialQuandleCount p - reductiveQuandleCount p = p - 2 ∧
    ∀ (R : Type u) [Rack R], Nat.card R = p → Rack.IsAbelian R →
      ¬ TwoReductive R → ∀ x : R, x ◃ x = x

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hbad := (h 2 Nat.prime_two).1
  have hactual := (result.{u} 2 Nat.prime_two).1
  rw [hactual] at hbad
  exact Nat.zero_ne_one hbad

def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result.{u}, rejected, rejected_law.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law.{u}⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := fun _ => ⟨(), 2, 3, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.FiniteGroups.Quandles.PrimeMedialRacks.result.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.Quandles.PrimeMedialRacks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p - 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.Quandles.PrimeMedialRacks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.Quandles.PrimeMedialRacks
