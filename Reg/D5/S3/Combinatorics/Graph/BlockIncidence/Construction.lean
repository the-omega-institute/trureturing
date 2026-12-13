import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.BlockIncidence.Construction
import Reg.Support.DependentFamily

/-! The incidence existence theorem observes the order of the graph's carrier. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph

namespace Reg.D5.S3.Combinatorics.Graph.BlockIncidence.Construction

open _root_.D5.S3.Combinatorics.Graph.BlockIncidence (exists_blockIncidence)

universe u

private abbrev signature : Signature where
  Params := Unit
  State _ := Type u
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ V => Nat.card V) (fun e => nomatch e)

private def constantTwo : Realization signature.{u} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
    G.Connected → 2 ≤ r.readout () () V →
      Nonempty (_root_.D5.S3.Combinatorics.Graph.BlockIncidence G)

private theorem constantTwo_fails : ¬ arena.{u}.Law constantTwo.{u} := by
  intro h
  let V := ULift.{u} Unit
  let G : SimpleGraph V := ⊤
  let x : V := ⟨()⟩
  obtain ⟨D⟩ := h (V := V) (G := G) SimpleGraph.connected_top le_rfl
  have hcut : ¬ (G.induce ({x}ᶜ : Set V)).Connected := by
    intro hconn
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    have hmem : v ∈ ({x} : Set V) := by simpa using Subsingleton.elim v x
    exact hv hmem
  obtain ⟨i, _, _, _, _⟩ := (D.cut_iff x).mp hcut
  have hbound : Nat.card (D.bag i) ≤ Nat.card V :=
    Nat.card_le_card_of_injective (Subtype.val : D.bag i → V) Subtype.val_injective
  have hsize : Nat.card V = 1 := Nat.card_unique
  have hblock := (D.block i).card
  omega

noncomputable def sourceRecord :
    Registration arena.{u} (type_of% (@exists_blockIncidence.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_blockIncidence.{u}, constantTwo, constantTwo_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constantTwo, ?_, rfl, constantTwo_fails⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro _
    refine ⟨(), ULift.{u} Unit, ULift.{u} Bool, ?_⟩
    change Nat.card (ULift.{u} Unit) ≠ Nat.card (ULift.{u} Bool)
    exact Nat.card_unique.trans_ne Finite.one_lt_card.ne

noncomputable def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_blockIncidence.{u})
    (type_of% (realize signature.{u} (fun _ _ V => Nat.card V) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.BlockIncidence.exists_blockIncidence.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.BlockIncidence.Construction.sourceRecord
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRecord.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ V => Nat.card V) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BlockIncidence.Construction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]
}

end Reg.D5.S3.Combinatorics.Graph.BlockIncidence.Construction
