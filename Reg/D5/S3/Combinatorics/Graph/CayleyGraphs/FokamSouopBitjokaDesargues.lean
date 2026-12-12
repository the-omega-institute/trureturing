import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
import Mathlib.Algebra.Group.ULift

/-! The source-bound observation is the Cayley graph of the connection set. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

private abbrev Params := Σ A : Type u, AddCommGroup A

abbrev signature.{v} : Signature where
  Params := Params.{v}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := SimpleGraph p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual.{v} : Realization signature.{v} :=
  realize signature.{v} (fun _ p S => @addCayley p.1 (S : Set p.1) p.2.toAdd) (fun e => nomatch e)

noncomputable def rejected.{v} : Realization signature.{v} := by
  classical
  exact realize signature.{v} (fun _ p _ =>
    if h : Nonempty ((Pair ⊕ Pair) ↪ p.1) then desargues.map (Classical.choice h : (Pair ⊕ Pair) ↪ p.1) else ⊥)
    (fun e => nomatch e)

abbrev arena.{v} : Arena where
  signature := signature.{v}
  Law R := ∀ (A : Type v) [g : AddCommGroup A] [Finite A], Nat.card A = 30 →
    ∀ S : Finset A, 0 ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 6 →
      IsEmpty (desargues ↪g R.readout () ⟨A, g⟩ S)

private theorem rejected_law.{v} : ¬ arena.{v}.Law rejected.{v} := by
  classical
  let A := ULift.{v} (ZMod 30)
  let lift : ZMod 30 ≃+ A := AddEquiv.ulift.symm
  let steps : Finset (ZMod 30) := {1, 29, 2, 28, 3, 27}
  let S := steps.map lift.toEquiv.toEmbedding
  have hA : Nat.card A = 30 := by simp [A, Nat.card_eq_fintype_card, ZMod.card]
  have hS : S.card = 6 := (Finset.card_map _).trans (by decide +kernel)
  have hzero : 0 ∉ S := by
    have h : (0 : ZMod 30) ∉ steps := by decide
    simpa [S, lift] using h
  have hsteps : ∀ s ∈ steps, -s ∈ steps := by decide +kernel
  have hneg : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    change -(lift t) ∈ steps.map lift.toEquiv.toEmbedding
    rw [← map_neg]
    exact Finset.mem_map_of_mem _ (hsteps t ht)
  have hEmb : Nonempty ((Pair ⊕ Pair) ↪ A) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_sum, Fintype.card_ulift, ZMod.card]
    have hp : Fintype.card Pair = 10 := by decide +kernel
    omega
  intro h
  have hempty := h A hA S hzero hneg hS
  change IsEmpty (desargues ↪g (if h' : Nonempty ((Pair ⊕ Pair) ↪ A) then
    desargues.map (Classical.choice h' : (Pair ⊕ Pair) ↪ A) else ⊥)) at hempty
  rw [dite_eq_left hEmb] at hempty
  exact hempty.false (Embedding.map (Classical.choice hEmb) desargues)

private theorem actual_dependence.{v} : ObservationalDependence signature.{v} actual.{v} := by
  let A := ULift.{v} (ZMod 30)
  intro _
  refine ⟨⟨A, inferInstance⟩, ∅, {1}, ?_⟩
  change addCayley ((∅ : Finset A) : Set A) ≠ addCayley (({1} : Finset A) : Set A)
  intro h
  have hn : (0 : A) ≠ 1 := by decide
  have ha : (addCayley (({1} : Finset A) : Set A)).Adj 0 1 :=
    (addCayley_adj' _ _ _).mpr ⟨hn, 1, by simp, Or.inl (zero_add _)⟩
  rw [← h] at ha
  simp at ha

noncomputable def family.{v} : Registration arena.{v} (type_of% (@result.{v})) where
  actual := actual.{v}
  bridge := Iff.rfl
  variation := ⟨result, rejected.{v}, rejected_law.{v}⟩
  sensitivity := ⟨fun i => ⟨rejected.{v}, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law.{v}⟩, fun e => nomatch e⟩
  dependence := actual_dependence.{v}

noncomputable def registration.{v} :
    Contract.Registration.{_, _, _, 0, 0, 0, v + 1, v, 0, v, 0, 0}
      (@result.{v}) (Realization signature.{v}) Type Unit where
  unitName := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues.result__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v}⟩
  objectArena := .source ⟨arena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v} ⟨family.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{v}
    (fun _ p S => @addCayley p.1 (S : Set p.1) p.2.toAdd) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
