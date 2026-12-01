import D5.S1.Words.Forbidden.NaimiDirectedOverlap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The left directed border table in the all-words characterization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Words.Forbidden.NaimiDirectedOverlap

open _root_.D5.S1.Words.Forbidden.NaimiDirectedOverlap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Parameters := Σ _ : Type u, Σ _ : ℕ, ℕ

private abbrev signature : Signature where
  Params := Parameters.{u}
  State P := Fin P.2.2 → Word P.1 P.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ P := Fin P.2.2 → Fin P.2.2 → ℕ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ p => borderTable p) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} {m c : ℕ} [Finite α] (p : Fin c → Word α m)
    (_cycleSize : 3 ≤ c) (_positiveLength : 0 < m) (_distinct : Function.Injective p),
    CanReplace p (finRotate c) ↔
      ∀ i j k, R.readout () ⟨α, m, c⟩ p i j k ↔
        borderTable p (finRotate c i) (finRotate c j) k

private def patterns : Fin 3 → Word (ULift.{u} (Fin 3)) 1 :=
  fun i _ => ⟨i⟩

private theorem patterns_injective : Function.Injective patterns.{u} := by
  intro i j h
  exact congrArg (fun w => (w 0).down) h

private theorem empty_border {α : Type u} {m c : ℕ} (p : Fin c → Word α m) (i j : Fin c) :
    borderTable p i j 0 := by
  simp [borderTable, Border]

private theorem rejected_law : ¬ arena.Law rejected.{u} := by
  intro hypothetical
  have actualTable : DirectedInvariant patterns.{u} (finRotate 3) := by
    intro i j k
    rcases k with _ | _ | k
    · exact iff_of_true (empty_border _ _ _) (empty_border _ _ _)
    · simp [borderTable, Border, patterns]
    · have hk : ¬ k + 1 + 1 ≤ 1 := by omega
      simp [borderTable, Border, hk]
  have replacement : CanReplace patterns.{u} (finRotate 3) :=
    (result patterns (by decide) (by decide) patterns_injective).mpr actualTable
  exact ((hypothetical patterns (by decide) (by decide) patterns_injective).mp
    replacement 0 0 0).mpr (empty_border _ _ _)

private theorem actual_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨⟨ULift.{u} (Fin 3), 1, 3⟩, patterns, (fun _ _ => ⟨0⟩), ?_⟩
  intro tables
  have h := congrFun (congrFun (congrFun tables (0 : Fin 3)) (1 : Fin 3)) (1 : ℕ)
  change borderTable patterns 0 1 1 = borderTable (fun (_ : Fin 3) (_ : Fin 1) =>
    (⟨0⟩ : ULift.{u} (Fin 3))) 0 1 1 at h
  have constantBorder : borderTable (fun (_ : Fin 3) (_ : Fin 1) =>
      (⟨0⟩ : ULift.{u} (Fin 3))) 0 1 1 := by
    simp [borderTable, Border]
  have distinct : ¬ borderTable patterns.{u} 0 1 1 := by
    simp [borderTable, Border, patterns]
  exact distinct (h.symm ▸ constantBorder)

def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S1.Words.Forbidden.NaimiDirectedOverlap.result.__information_unit
  realizationName := `Reg.D5.S1.Words.Forbidden.NaimiDirectedOverlap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => borderTable p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Forbidden.NaimiDirectedOverlap
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Words.Forbidden.NaimiDirectedOverlap
