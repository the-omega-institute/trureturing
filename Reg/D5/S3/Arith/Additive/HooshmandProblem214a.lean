import D5.S3.Arith.Additive.HooshmandProblem214a
import Mathlib.Algebra.Group.ULift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The right translate tested in the infinite run's finite-prefix gap. -/

namespace Reg.D5.S3.Arith.Additive.HooshmandProblem214a

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Additive.HooshmandProblem214b (Greedy Covers FiniteRSFA)
open LeanInformationAudit Set
open scoped Pointwise

set_option autoImplicit false

universe u

private abbrev Parameters := Σ G : Type u, Σ _ : Group G, Set G

private abbrev signature : Signature where
  Params := Parameters.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _group, A⟩ g => (A⁻¹ * A) * {g}) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => univ) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law R := ∀ (G : Type u) [group : Group G] [Infinite G] (A : Set G),
    (∃ (N : ℕ) (f : Fin (N + 1) → G), FiniteRSFA A N f) ∨
      ∃ f : ℕ → G, Function.Injective f ∧ Greedy A f ∧ ¬ Covers A f ∧
        ∀ n : ℕ, ∃ x : G, ∀ i ≤ n, x ∉ R.readout () ⟨G, group, A⟩ (f i)

private abbrev TestGroup := ULift.{u} (Multiplicative ℤ)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let _ : Infinite TestGroup.{u} :=
    Infinite.of_injective (fun z : ℤ => (⟨Multiplicative.ofAdd z⟩ : TestGroup.{u}))
      (fun _ _ h => congrArg (fun g : TestGroup.{u} => g.down.toAdd) h)
  rcases law TestGroup.{u} ∅ with ⟨N, f, _, cover, _⟩ | ⟨f, _, _, _, gaps⟩
  · obtain ⟨i, hi⟩ := cover 1
    simp at hi
  · obtain ⟨x, hx⟩ := gaps 0
    exact hx 0 (Nat.le_refl 0) (mem_univ x)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let g : TestGroup.{u} := ⟨Multiplicative.ofAdd 1⟩
  refine ⟨⟨TestGroup.{u}, inferInstance, {1}⟩, 1, g, ?_⟩
  change (({1} : Set TestGroup.{u})⁻¹ * {1}) * {1} ≠
    (({1} : Set TestGroup.{u})⁻¹ * {1}) * {g}
  simpa using (show (1 : TestGroup.{u}) ≠ g from fun h =>
    zero_ne_one (congrArg (fun k : TestGroup.{u} => k.down.toAdd) h))

def family : Registration arena.{u}
    (type_of% @_root_.D5.S3.Arith.Additive.HooshmandProblem214a.result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Arith.Additive.HooshmandProblem214a.result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, u+1, u, 0, u, 0, 0}
    (@_root_.D5.S3.Arith.Additive.HooshmandProblem214a.result.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandProblem214a.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandProblem214a.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, _group, A⟩ g => (A⁻¹ * A) * {g})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandProblem214a
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "arg",
        "arg", "body", "arg", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.HooshmandProblem214a
