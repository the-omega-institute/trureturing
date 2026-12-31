import D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationClosedQueries
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the fixed versus adaptive recovery equivalence. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationClosedQueries

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationClosedQueries
open _root_.D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
  (PassiveProtocol runPassiveProtocol)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w z

private abbrev sig := signature (Type u) Finset Finset

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ S => S) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} {X : Type v} {A : Type w} {Y : Type z} [Fintype I]
    (f : X → I → A) (g : X → Y) (k : ℕ) (S : Finset I),
    (∀ x (σ : Equiv.Perm I), ∃ x', f x' = f x ∘ σ ∧ g x' = g x) →
    S.card = min k (Fintype.card I) →
    ((∃ P : PassiveProtocol I (fun _ => A),
      (∀ x, (runPassiveProtocol (fun i x => f x i) P x).length ≤ k) ∧
      ∀ x y, runPassiveProtocol (fun i a => f a i) P x =
        runPassiveProtocol (fun i a => f a i) P y → g x = g y) ↔
      ∀ x y, (∀ i ∈ R.readout () I S, f x i = f y i) → g x = g y)

private theorem bad : ¬ arena.{u, v, w, z}.Law erased.{u} := by
  intro law
  let I := ULift.{u} Unit
  let X := ULift.{v} Bool
  let A := ULift.{w} Bool
  let Y := ULift.{z} Bool
  let i : I := ⟨()⟩
  let f (x : X) (_ : I) : A := ⟨x.down⟩
  let g (x : X) : Y := ⟨x.down⟩
  let S : Finset I := {i}
  have closed (x : X) (σ : Equiv.Perm I) :
      ∃ x', f x' = f x ∘ σ ∧ g x' = g x := ⟨x, rfl, rfl⟩
  have card : S.card = min 1 (Fintype.card I) := by simp [S, I]
  have fixed := (law f g 1 S closed card).mp
    ((adaptive_iff_fixed f g 1 S closed card).mpr (by
      intro x y h
      exact congrArg (fun a : A => (⟨a.down⟩ : Y)) (h i (by simp [S]))))
  have conflict := fixed (⟨false⟩ : X) (⟨true⟩ : X) (by intro j hj; exact False.elim (Finset.notMem_empty j hj))
  exact Bool.noConfusion (congrArg ULift.down conflict)

def source : Registration arena.{u, v, w, z} (type_of% @adaptive_iff_fixed.{u, v, w, z}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adaptive_iff_fixed.{u, v, w, z}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    let I := ULift.{u} Unit
    let i : I := ⟨()⟩
    refine ⟨I, ∅, {i}, ?_⟩
    change (∅ : Finset I) ≠ {i}
    exact fun h => Finset.notMem_empty i (h.symm ▸ Finset.mem_singleton_self i)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adaptive_iff_fixed.{u, v, w, z}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``adaptive_iff_fixed "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w, z}⟩
  objectArena := .source ⟨arena.{u, v, w, z}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v, w, z} ⟨source.{u, v, w, z}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationClosedQueries
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "body", "domain", "body", "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationClosedQueries
