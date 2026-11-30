import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.TailBounds

/-! The lower and upper rational estimates at the original tail index. -/

noncomputable section

namespace Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.TailBounds

open _root_.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def estimate (role : Bool) (_ : Unit) (N : ℕ) : ℝ :=
  match role with
  | false => lower (2 * (N : ℝ) + 1)
  | true => upper (2 * (N : ℝ) + 1)

private def actual : Realization signature :=
  realize signature estimate (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (_hN : 1 ≤ N),
    R.readout false () N < halfTail N ∧ halfTail N < R.readout true () N

/-- Replace the selected estimate with the opposite endpoint. -/
private def rejected (role : Bool) : Realization signature :=
  realize signature (fun j p N => if j = role then estimate (!role) p N else estimate j p N)
    (fun e => nomatch e)

private theorem rejected_law (role : Bool) : ¬ arena.Law (rejected role) := by
  intro law
  have bounds := halfTail_bounds 1 (by decide)
  have changed := law 1 (by decide)
  cases role
  · exact (not_lt_of_ge bounds.2.le) changed.1
  · exact (not_lt_of_ge bounds.1.le) changed.2

def family : Registration arena (type_of% @halfTail_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨halfTail_bounds, rejected false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected role, ?_, rfl, rejected_law role⟩
      intro j different
      funext p N
      cases role <;> cases j <;> first | exact (different rfl).elim | rfl
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), (1 : ℕ), (2 : ℕ), ?_⟩
    cases role <;> norm_num [actual, realize, estimate, lower, upper]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@halfTail_bounds) (Realization signature) Unit Unit where
  unitName := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.halfTail_bounds.__information_unit
  realizationName :=
    `Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.TailBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature estimate (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.TailBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.TailBounds
