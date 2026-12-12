import Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive

/-! The source-bound observation is the Cayley graph of the connection set. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues (Pair desargues)
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open FokamSouopBitjokaDesargues (signature actual rejected)

universe u

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ (A : Type u) [g : AddCommGroup A] [Finite A], Nat.card A = 30 →
    ∀ S : Finset A, 0 ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 5 →
      IsEmpty (desargues ↪g R.readout () ⟨A, g⟩ S)

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  classical
  let A := ULift.{u} (ZMod 30)
  let lift : ZMod 30 ≃+ A := AddEquiv.ulift.symm
  let steps : Finset (ZMod 30) := {1, 29, 2, 28, 15}
  let S := steps.map lift.toEquiv.toEmbedding
  have hA : Nat.card A = 30 := by simp [A, Nat.card_eq_fintype_card, ZMod.card]
  have hS : S.card = 5 := (Finset.card_map _).trans (by decide +kernel)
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

noncomputable def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨result, rejected.{u}, rejected_law.{u}⟩
  sensitivity := ⟨fun i => ⟨rejected.{u}, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law.{u}⟩, fun e => nomatch e⟩
  dependence := FokamSouopBitjokaDesargues.family.{u}.dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
      (@result.{u}) (Realization signature.{u}) Type Unit where
  unitName := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive.result__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p S => @addCayley p.1 (S : Set p.1) p.2.toAdd) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive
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

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive
