import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.RationalWindow

/-! The integer floor of the quotient recovered inside the rational window. -/

noncomputable section

namespace Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.RationalWindow

open _root_.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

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
  Law R := ∀ (N : ℕ) (_hN : 2 ≤ N) {r : ℝ}
    (_hr : lower (2 * (N : ℝ) + 1) < r ∧ r < upper (2 * (N : ℝ) + 1)),
    ∃ x : ℝ, 1 < x ∧ r = mobSq (2 * (N : ℝ) + 1) x ∧
      R.readout () () x = (((12 * N + 6) / 19 : ℕ) : ℤ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℤ)) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hr := halfTail_bounds 2 (by decide)
  obtain ⟨_, _, _, hfloor⟩ := law 2 (by decide) hr
  change (-1 : ℤ) = (((12 * 2 + 6) / 19 : ℕ) : ℤ) at hfloor
  norm_num at hfloor

def family : Registration arena (type_of% @floor_window) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@floor_window, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j different
      exact (different (Subsingleton.elim j role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), (2 : ℝ), (3 : ℝ), ?_⟩
    norm_num [actual, realize]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@floor_window) (Realization signature) Unit Unit where
  unitName := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.floor_window.__information_unit
  realizationName :=
    `Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.RationalWindow.family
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
    owner := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.RationalWindow
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.RationalWindow
