import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph

universe u v

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ d => 2 * d) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ) (hd : 3 ≤ d),
    letI : NeZero d := ⟨by omega⟩
    (completeGraph (Fin d)).maxDegree = d - 1 ∧
    (∀ {A : Type u} [AddCommGroup A] [Finite A] (S : Finset A),
      0 ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = d →
      ∀ {V : Type v} [Fintype V] {G : SimpleGraph V}, G.Connected →
        (G ↪g addCayley (S : Set A)) → (completeGraph (Fin d) ↪g G) →
        Fintype.card V ≤ 2 * d) ∧
    (∃ S : Finset (ZMod d × ZMod 2),
      0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = d ∧
      (addCayley (S : Set (ZMod d × ZMod 2))).Connected ∧
      (addCayley (S : Set (ZMod d × ZMod 2))).IsRegularOfDegree d ∧
      Nonempty (completeGraph (Fin d) ↪g addCayley (S : Set (ZMod d × ZMod 2))) ∧
      Fintype.card (ZMod d × ZMod 2) = R.readout () () d)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, hcard⟩ := (h 3 (by decide)).2.2
  change Fintype.card (ZMod 3 × ZMod 2) = 0 at hcard
  simp [Fintype.card_prod, ZMod.card] at hcard

def sourceRegistration : Registration arena.{u, v} (type_of% (@result.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result.{u, v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u, v}.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 3, 4, by decide⟩

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u, v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => 2 * d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree
