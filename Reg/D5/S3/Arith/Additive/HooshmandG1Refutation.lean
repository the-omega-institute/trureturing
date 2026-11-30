import D5.S3.Arith.Additive.HooshmandG1Refutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Group.ULift

/-! The left difference set is the readout in the direct-product collision criterion. -/

namespace Reg.D5.S3.Arith.Additive.HooshmandG1Refutation

open _root_.D5.S3.Arith.Additive.HooshmandG1Refutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set
open scoped Pointwise

set_option autoImplicit false

universe u

private abbrev signature : Signature where
  Params := Σ G : Type u, Group G
  State p := Set p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A => @leftDiff p.1 p.2 A) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {G : Type u} [g : Group G] (A B : Set G),
    direct A B ↔ ∀ b ∈ B, ∀ c ∈ B, b * c⁻¹ ∈ R.readout () ⟨G, g⟩ A → b = c

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let G := Multiplicative (ULift.{u} ℤ)
  have hd : direct (Set.univ : Set G) Set.univ := (h _ _).mpr (by
    intro b hb c hc hmem
    exact (Set.notMem_empty _ hmem).elim)
  let x : G := Multiplicative.ofAdd ⟨1⟩
  have he := (direct_iff_no_collision _ _).mp hd x (mem_univ _) 1 (mem_univ _)
    (by simp [leftDiff])
  have he' := congrArg (fun y : G => y.toAdd.down) he
  norm_num [x] at he'

def family : Registration arena.{u} (type_of% @direct_iff_no_collision.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@direct_iff_no_collision, rejected, rejected_law⟩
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
    let G := Multiplicative (ULift.{u} ℤ)
    refine ⟨⟨G, inferInstance⟩, ∅, {1}, ?_⟩
    change leftDiff (∅ : Set G) ≠ leftDiff ({1} : Set G)
    simp [leftDiff]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@direct_iff_no_collision.{u}) (Realization signature.{u}) (Type (u+1)) Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandG1Refutation.direct_iff_no_collision.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandG1Refutation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => @leftDiff p.1 p.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandG1Refutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.HooshmandG1Refutation
