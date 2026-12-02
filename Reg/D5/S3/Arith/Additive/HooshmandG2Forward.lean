import D5.S3.Arith.Additive.HooshmandG2Forward
import Mathlib.Algebra.Group.ULift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The left iterate at the lower index of the nonstabilization hypothesis. -/

namespace Reg.D5.S3.Arith.Additive.HooshmandG2Forward

open _root_.D5.S3.Arith.Additive.HooshmandG1Refutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Cardinal
open scoped Pointwise

set_option autoImplicit false

universe u

private abbrev Parameters := Σ G : Type u, Σ _ : Group G, Set G

private abbrev signature : Signature where
  Params := Parameters.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p n => @iter p.1 p.2.1 p.2.2 n) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law R := ∀ (G : Type u) [group : Group G] [Countable G] [Infinite G] (A : Set G),
    A.Nonempty →
    positiveUnion A = univ →
    (∀ n : ℕ, R.readout () ⟨G, group, A⟩ n ≠ iter A (n + 1)) →
    cardinalSpectrum A = {ℵ₀} ∧ upperRight A = ℵ₀ ∧ lowerRight A = ℵ₀

private theorem iter_univ {G : Type u} [Group G] (n : ℕ) : iter (univ : Set G) n = univ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (iter univ n)⁻¹ * iter univ n = univ
    rw [ih]
    exact eq_univ_of_forall fun x => Set.mem_mul.mpr
      ⟨1, Set.mem_inv.mpr (Set.mem_univ _), x, Set.mem_univ _, one_mul x⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let G := ULift.{u} (Multiplicative ℤ)
  let _ : Group G := inferInstanceAs (Group (ULift.{u} (Multiplicative ℤ)))
  have hUnion : positiveUnion (univ : Set G) = univ := by
    refine eq_univ_of_forall fun x => ⟨1, Nat.one_pos, ?_⟩
    rw [iter_univ]
    exact Set.mem_univ x
  have hNoEq (n : ℕ) : (∅ : Set G) ≠ iter univ (n + 1) := by
    rw [iter_univ]
    exact Ne.symm univ_nonempty.ne_empty
  let _ : Countable G := (show Function.Injective (fun g : G => g.down.toAdd) from fun _ _ h => ULift.ext h).countable
  let _ : Infinite G := Infinite.of_injective (fun z : ℤ => (⟨Multiplicative.ofAdd z⟩ : G))
    (fun _ _ h => congrArg (fun g : G => g.down.toAdd) h)
  have hSpectrum := (law G univ univ_nonempty hUnion hNoEq).1
  have hMax : rightSubfactor (univ : Set G) ({1} : Set G) := by
    refine ⟨(direct_iff_no_collision _ _).mpr ?_, fun C hC hDirect x hx => ?_⟩
    · intro b hb c hc _
      exact (Set.mem_singleton_iff.mp hb).trans (Set.mem_singleton_iff.mp hc).symm
    · have hDif : x * 1⁻¹ ∈ leftDiff (univ : Set G) := by
        change x * 1⁻¹ ∈ iter (univ : Set G) 1
        rw [iter_univ]
        exact Set.mem_univ _
      exact Set.mem_singleton_iff.mpr
        ((direct_iff_no_collision _ _).mp hDirect x hx 1 (hC (Set.mem_singleton 1)) hDif)
  have hOne : (1 : Cardinal.{u}) ∈ cardinalSpectrum (univ : Set G) :=
    ⟨{1}, hMax, Cardinal.mk_singleton _⟩
  rw [hSpectrum, Set.mem_singleton_iff] at hOne
  exact Cardinal.one_lt_aleph0.ne hOne

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let G := ULift.{u} (Multiplicative ℤ)
  let _ : Group G := inferInstanceAs (Group (ULift.{u} (Multiplicative ℤ)))
  let x : G := ⟨Multiplicative.ofAdd 1⟩
  refine ⟨⟨G, inferInstance, {x}⟩, 0, 1, ?_⟩
  change ({x} : Set G) ≠ ({x} : Set G)⁻¹ * {x}
  intro equality
  have hOne : (1 : G) ∈ ({x} : Set G)⁻¹ * {x} :=
    Set.mem_mul.mpr ⟨x⁻¹, Set.inv_mem_inv.mpr (Set.mem_singleton x), x,
      Set.mem_singleton x, inv_mul_cancel x⟩
  rw [← equality, Set.mem_singleton_iff] at hOne
  have hInt : (0 : ℤ) = 1 := congrArg (fun g : G => g.down.toAdd) hOne
  exact zero_ne_one hInt

def family : Registration arena.{u} (type_of% @_root_.D5.S3.Arith.Additive.HooshmandG2Forward.result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Arith.Additive.HooshmandG2Forward.result, rejected, rejected_law⟩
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
    Contract.Registration.{_, _, _, 0, 0, 0, u+1, 0, 0, u, 0, 0}
    (@_root_.D5.S3.Arith.Additive.HooshmandG2Forward.result.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandG2Forward.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandG2Forward.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => @iter p.1 p.2.1 p.2.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandG2Forward
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.HooshmandG2Forward
