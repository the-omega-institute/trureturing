import D5.S3.Arith.Additive.HooshmandProblem214b
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Tactic.NormNum

/-! The readouts evaluate the finite run and the translated square difference. -/

namespace Reg.D5.S3.Arith.Additive.HooshmandProblem214b

open _root_.D5.S3.Arith.Additive.HooshmandProblem214b
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Pointwise

set_option autoImplicit false

private abbrev Parameters := Σ G : Type, Fin 2 → G

private abbrev signature : Signature where
  Params := Parameters
  State _ := Fin 2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p i => p.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∃ (G : Type), Exists (fun [_group : Group G] =>
    Infinite G ∧ Countable G ∧
      ∃ A : Set G, A.Nonempty ∧
        (∃ f : Fin 2 → G, FiniteRSFA A 1 (R.readout () ⟨G, f⟩)) ∧
        (∃ f : ℕ → G, InfiniteMaximalRSFA A f))

private theorem choices_ne {G : Type} [Group G] {A : Set G} (hA : A.Nonempty)
    {f : Fin 2 → G} (hf : FiniteRSFA A 1 f) : f 0 ≠ f 1 := by
  intro heq
  obtain ⟨a, ha⟩ := hA
  apply hf.1 (show (0 : Fin 2) < 1 by decide)
  rw [← heq]
  exact Set.mem_mul.mpr ⟨1,
    Set.mem_mul.mpr ⟨a⁻¹, Set.mem_inv.mpr (by simpa using ha), a, ha, inv_mul_cancel a⟩,
    f 0, Set.mem_singleton _, one_mul _⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨G, group, _, _, A, hA, ⟨f, hf⟩, _⟩
  let _ := group
  exact choices_ne hA hf rfl

def family : Registration arena (type_of% result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    obtain ⟨G, group, _, _, A, hA, ⟨f, hf⟩, _⟩ := result
    let _ := group
    exact ⟨⟨G, f⟩, (0 : Fin 2), (1 : Fin 2), choices_ne hA hf⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 1, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandProblem214b.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandProblem214b.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandProblem214b
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "arg", "arg", "body",
        "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace SquareDifference

private abbrev squareSignature : Signature where
  Params := ℚ
  State _ := ℚ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def squareActual : Realization squareSignature :=
  realize squareSignature (fun _ d t => (t + d) ^ 2 - t ^ 2) (fun e => nomatch e)

private def squareRejected : Realization squareSignature :=
  realize squareSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def squareArena : Arena where
  signature := squareSignature
  Law R := ∀ d e : ℚ, (∃ t : ℚ, R.readout () d t = e) ↔ d ≠ 0 ∨ e = 0

private theorem squareRejectedLaw : ¬ squareArena.Law squareRejected := by
  intro h
  obtain ⟨t, ht⟩ := (h 1 1).mpr (Or.inl (by norm_num))
  change (0 : ℚ) = 1 at ht
  exact zero_ne_one ht

private theorem squareValuesDiffer :
    ((0 : ℚ) + 1) ^ 2 - 0 ^ 2 ≠ (1 + 1) ^ 2 - 1 ^ 2 := by
  have h0 : ((0 : ℚ) + 1) ^ 2 - 0 ^ 2 = 1 := by ring
  have h1 : ((1 : ℚ) + 1) ^ 2 - 1 ^ 2 = 3 := by ring
  rw [h0, h1]
  norm_num

def family : Registration squareArena (type_of% @exists_add_sq_sub_sq_eq_iff) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨exists_add_sq_sub_sq_eq_iff, squareRejected, squareRejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨squareRejected, ?_, rfl, squareRejectedLaw⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := fun _ => ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), squareValuesDiffer⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@exists_add_sq_sub_sq_eq_iff) (Realization squareSignature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandProblem214b.exists_add_sq_sub_sq_eq_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandProblem214b.SquareDifference.family
  realizationSource := none
  generated := false
  arena := .source ⟨squareArena⟩
  objectArena := .source ⟨squareArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source squareArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ d t => (t + d) ^ 2 - t ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandProblem214b
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareDifference

end Reg.D5.S3.Arith.Additive.HooshmandProblem214b
