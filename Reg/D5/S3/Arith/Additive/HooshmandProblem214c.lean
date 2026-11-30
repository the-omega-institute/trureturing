import D5.S3.Arith.Additive.HooshmandProblem214c
import Mathlib.Algebra.Group.ULift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The finite-run function and the pointwise difference set are the two source readouts. -/

namespace Reg.D5.S3.Arith.Additive.HooshmandProblem214c

open _root_.D5.S3.Arith.Additive.HooshmandProblem214b
open _root_.D5.S3.Arith.Additive.HooshmandProblem214c
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Pointwise

set_option autoImplicit false

namespace DifferenceSet

universe u

private abbrev Parameters := Σ H : Type u, AddCommGroup H

private abbrev signature : Signature where
  Params := Parameters.{u}
  State p := Set (p.1 × ℤ)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set (p.1 × ℤ)
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A => let _ : AddCommGroup p.1 := p.2
    A - A) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {H : Type u} [group : AddCommGroup H] [Countable H]
    (D : Set (H × ℤ)), 0 ∈ D → (∀ d ∈ D, -d ∈ D) →
    (∀ d : H × ℤ, d.2 ≠ 0 → d ∈ D) →
    ∃ A : Set (H × ℤ), A.Nonempty ∧ R.readout () ⟨H, group⟩ A = D

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let H := ULift.{u} ℤ
  let _ : AddCommGroup H := inferInstanceAs (AddCommGroup (ULift.{u} ℤ))
  let _ : Countable H := (show Function.Injective (fun x : H => x.down) from
    fun _ _ h => ULift.ext h).countable
  obtain ⟨_, _, hA⟩ := law (H := H) Set.univ (Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
  change (∅ : Set (H × ℤ)) = Set.univ at hA
  have hz : (0 : H × ℤ) ∈ (∅ : Set (H × ℤ)) := hA.symm ▸ Set.mem_univ _
  exact Set.notMem_empty _ hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let H := ULift.{u} ℤ
  let _ : AddCommGroup H := inferInstanceAs (AddCommGroup (ULift.{u} ℤ))
  let z : H × ℤ := (0, 1)
  refine ⟨⟨H, inferInstance⟩, {0}, Set.univ, ?_⟩
  change ({0} : Set (H × ℤ)) - {0} ≠ Set.univ - Set.univ
  intro h
  have hz : z ∈ (Set.univ : Set (H × ℤ)) - Set.univ :=
    Set.mem_sub.mpr ⟨z, Set.mem_univ _, 0, Set.mem_univ _, sub_zero _⟩
  rw [← h] at hz
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp hz
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, sub_self] at hxy
  exact zero_ne_one (congrArg Prod.snd hxy)

def family : Registration arena.{u} (type_of% @exists_nonempty_sub_self_eq.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_nonempty_sub_self_eq, rejected, rejected_law⟩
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
    (@exists_nonempty_sub_self_eq.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandProblem214c.exists_nonempty_sub_self_eq.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandProblem214c.DifferenceSet.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => let _ : AddCommGroup p.1 := p.2
    A - A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandProblem214c
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DifferenceSet

namespace FiniteRun

private abbrev Parameters := Σ G : Type, Σ N : ℕ, Fin (N + 1) → G

private abbrev signature : Signature where
  Params := Parameters
  State p := Fin (p.2.1 + 1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p i => p.2.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ b : Bool,
    ∃ (G : Type) (_ : CommGroup G) (_ : Countable G) (_ : Infinite G) (A : Set G),
      A.Nonempty ∧
      (∀ N : ℕ, (∃ f : Fin (N + 1) → G, FiniteRSFA A N (R.readout () ⟨G, N, f⟩)) ↔ 1 ≤ N) ∧
      ((∃ f : ℕ → G, Greedy A f ∧
        ∀ n : ℕ, ∃ x : G, ∀ i ≤ n, x ∉ (A⁻¹ * A) * {f i}) ↔ b = true) ∧
      (b = true → ∃ f : ℕ → G, InfiniteMaximalRSFA A f)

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
  intro law
  obtain ⟨G, group, _, _, A, hA, hFinite, _, _⟩ := law false
  let _ := group
  obtain ⟨f, hf⟩ := (hFinite 1).mpr le_rfl
  exact choices_ne hA hf rfl

def family : Registration arena (type_of% @_root_.D5.S3.Arith.Additive.HooshmandProblem214c.result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Arith.Additive.HooshmandProblem214c.result, rejected, rejected_law⟩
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
    obtain ⟨G, group, _, _, A, hA, hFinite, _, _⟩ :=
      _root_.D5.S3.Arith.Additive.HooshmandProblem214c.result false
    let _ := group
    obtain ⟨f, hf⟩ := (hFinite 1).mpr le_rfl
    exact ⟨⟨G, 1, f⟩, (0 : Fin 2), (1 : Fin 2), choices_ne hA hf⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 1, 0, 0, 0, 0, 0}
    (@_root_.D5.S3.Arith.Additive.HooshmandProblem214c.result)
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandProblem214c.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandProblem214c.FiniteRun.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => p.2.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandProblem214c
    definition := none
    coordinates := #[1, 6, 7]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "fn", "arg", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteRun

end Reg.D5.S3.Arith.Additive.HooshmandProblem214c
