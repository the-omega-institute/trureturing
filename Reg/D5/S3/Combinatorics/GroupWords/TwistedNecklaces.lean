import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.GroupWords.TwistedNecklaces
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.Int.Defs

/-! The observation is the raw increment list at a twisted vertex representative. -/

namespace Reg.D5.S3.Combinatorics.GroupWords.TwistedNecklaces

open _root_.D5.S3.Combinatorics.GroupWords.TwistedNecklaces
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
universe u

private abbrev Parameters := Σ G : Type u, Σ _ : Group G, Σ _ : Set G, ℕ

private abbrev signature : Signature where
  Params := Parameters.{u}
  State := fun ⟨_, _, K, m⟩ => Vertex K m
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => List p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe : ∀ (_ : Unit) (p : Parameters.{u}), signature.State p → List p.1
  | _, ⟨_, group, _, _⟩, v => @increments _ group _ _ v

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {G : Type u} [group : Group G] {K : Set G}
    (closed : ConjClosed K) (m : ℕ),
    ∃! e : TwistedClasses closed m ≃ CyclicClasses K m, ∀ v : Vertex K m,
      ∃ a : Word K m, a.val = r.readout () ⟨G, group, K, m⟩ v ∧ e (Quot.mk _ v) = ⟦a⟧

private abbrev witnessGroup := ULift.{u} (Multiplicative ℤ)

private def vertex (h : witnessGroup.{u}) : Vertex (Set.univ : Set witnessGroup.{u}) 0 :=
  ⟨1, [], rfl, h, Set.mem_univ _⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, maps, _⟩ := h (G := witnessGroup.{u}) (K := Set.univ)
    (fun _ _ _ => Set.mem_univ _) 0
  obtain ⟨a, ha, _⟩ := maps (vertex 1)
  change a.val = [] at ha
  have positive := a.property.1
  simp [ha] at positive

def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let h : witnessGroup.{u} := ⟨Multiplicative.ofAdd 1⟩
    refine ⟨⟨witnessGroup.{u}, inferInstance, Set.univ, 0⟩, vertex 1, vertex h, ?_⟩
    change [((1 : witnessGroup.{u})⁻¹ * (1 * 1))] ≠ [((1 : witnessGroup.{u})⁻¹ * (h * 1))]
    simp only [inv_one, one_mul, mul_one]
    intro eq
    have downstairs := congrArg (fun x : witnessGroup.{u} => x.down.toAdd) (List.cons.inj eq).1
    change (0 : ℤ) = 1 at downstairs
    exact (by decide : (0 : ℤ) ≠ 1) downstairs

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.TwistedNecklaces.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.TwistedNecklaces.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.TwistedNecklaces
    definition := none
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.GroupWords.TwistedNecklaces
