import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex

/-! The observed half-tail in the first-index bounds and the floor of the complete quotient. -/

noncomputable section

namespace Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex

open _root_.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Bounds

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ N => halfTail N) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := (169 / 1681 : ℝ) < R.readout () () 1 ∧ halfTail 1 < (49 / 484 : ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h : (169 / 1681 : ℝ) < 0 := law.1
  norm_num at h

def family : Registration arena (type_of% @small_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨small_bounds, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 1, 5, ?_⟩
    change halfTail 1 ≠ halfTail 5
    have h₁ := small_bounds.1
    have h₅ := (halfTail_bounds 5 (by decide)).2
    norm_num [upper, lower] at h₅
    exact ne_of_gt (by linarith)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@small_bounds) (Realization signature) Unit Unit where
  unitName := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.small_bounds.__information_unit
  realizationName :=
    `Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex.Bounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => halfTail N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bounds

namespace Window

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ x => ⌊x⌋) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ x : ℝ, 1 < x ∧ halfTail 1 = mobSq 3 x ∧ R.readout () () x = (1 : ℤ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨_, _, _, h⟩
  change (0 : ℤ) = 1 at h
  norm_num at h

def family : Registration arena (type_of% @small_window) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨small_window, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (2 : ℝ), (3 : ℝ), ?_⟩
    norm_num [actual, realize]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@small_window) (Realization signature) Unit Unit where
  unitName := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.small_window.__information_unit
  realizationName :=
    `Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex.Window.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => ⌊x⌋) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Window

end Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex
