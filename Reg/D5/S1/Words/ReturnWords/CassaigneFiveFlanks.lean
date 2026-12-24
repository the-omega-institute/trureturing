import D5.S1.Words.ReturnWords.CassaigneFiveFlanks
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open _root_.D5.S1.Words.Complexity
open _root_.D5.S1.Words.ReturnWords.CassaigneReturnGapBound
open _root_.D5.S1.Words.ReturnWords.CassaigneFiveFlanks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S1.Words.ReturnWords.CassaigneFiveFlanks

universe u

abbrev signature : Signature where
  Params := Σ A : Type u, ℕ → A
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, word⟩ n => minGap word n) (fun e => nomatch e)

def raised : Realization signature.{u} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} {word context : ℕ → A} {n p q : ℕ},
    PrefixVisit word context n p → PrefixVisit word context n q → p < q →
      R.readout () ⟨A, word⟩ n ≤ q - p

private theorem raised_fails : ¬ arena.{u}.Law raised := by
  intro h
  let word : ℕ → ULift.{u} Unit := fun _ => ⟨()⟩
  have hp : PrefixVisit word word 0 0 := rfl
  have hq : PrefixVisit word word 0 1 := rfl
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (h hp hq (by decide))

private def alternating (n : ℕ) : ULift.{u} (Fin 2) :=
  ⟨⟨n % 2, Nat.mod_lt _ (by decide)⟩⟩

private theorem varies :
    minGap alternating.{u} 0 ≠ minGap alternating.{u} 1 := by
  have upper : minGap alternating.{u} 0 ≤ 1 :=
    min_le_gap (i := 0) (j := 1) (by decide) (funext fun k => Fin.elim0 k)
  obtain ⟨i, j, hij, heq, hdist⟩ := minGap_spec alternating.{u} 1
  have parity := congrArg (fun letter : ULift.{u} (Fin 2) => letter.down.val)
    (congrFun heq (0 : Fin 1))
  simp only [wordFactor, alternating, Fin.val_zero, Nat.add_zero] at parity
  omega

noncomputable def minGapFamily :
    Registration arena.{u} (type_of% (@min_le_prefixVisit_gap.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@min_le_prefixVisit_gap.{u}, raised, raised_fails⟩
  sensitivity := by
    refine ⟨?_, fun e => nomatch e⟩
    intro i
    refine ⟨raised, ?_, rfl, raised_fails⟩
    exact fun j hj => (hj (Subsingleton.elim j i)).elim
  dependence := by
    intro i
    cases i
    exact ⟨⟨ULift.{u} (Fin 2), alternating.{u}⟩, 0, 1, varies⟩

open LeanInformationAudit in
noncomputable def minGapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@min_le_prefixVisit_gap.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S1.Words.ReturnWords.CassaigneFiveFlanks.min_le_prefixVisit_gap.__information_unit
  realizationName := `Reg.D5.S1.Words.ReturnWords.CassaigneFiveFlanks.minGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨minGapFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, word⟩ n => minGap word n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.ReturnWords.CassaigneFiveFlanks
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Words.ReturnWords.CassaigneFiveFlanks
