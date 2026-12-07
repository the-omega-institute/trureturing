import D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source binding for the attained threshold in Sikora's Question 9.3. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal

open _root_.D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => (n - 2) ^ 2 / 8) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (_hn : 1 ≤ n),
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      ∃ k : ℕ, IsLeast {j : ℕ | Success G j} k ∧ k ≤ (n - 2) ^ 2 / 8) ∧
    (Fintype.card ((i : Fin 2) × Fin (balancedSizes n i)) = n ∧
      IsLeast {k : ℕ | Success (balancedGraph n) k} (R.readout () () n))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have hzero : IsLeast {k : ℕ | Success (balancedGraph 6) k} 0 :=
    (law 6 (by decide)).2.2
  have htwo : IsLeast {k : ℕ | Success (balancedGraph 6) k} 2 :=
    (sikora_question_9_3.{u} 6 (by decide)).2.2
  exact (by decide : (0 : ℕ) ≠ 2) (hzero.unique htwo)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  exact ⟨(), 2, 6, by decide⟩

def sourceRegistration : Registration arena.{u} (type_of% @sikora_question_9_3.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sikora_question_9_3.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sikora_question_9_3.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => (n - 2) ^ 2 / 8) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal
