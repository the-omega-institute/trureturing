import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4
import Reg.Support.DependentFamily

/-! Read out the indexed D property of a graph on each vertex type. -/

namespace Reg.D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4

open _root_.D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

abbrev signature : Signature where
  Params := Type
  State V := SimpleGraph V
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law r := ∃ V : Type, Finite V ∧ ∃ G : SimpleGraph V,
    Maximal (fun H ↦ H.CliqueFree 3) G ∧ r.readout false V G 3 ∧ ¬ r.readout true V G 4

private def intervention (i : Bool) : Realization signature :=
  realize signature (fun j _ G ↦ if j = i then fun _ ↦ i = true else HasD G)
    (fun a ↦ nomatch a)

private theorem intervention_fails (i : Bool) : ¬ arena.Law (intervention i) := by
  rintro ⟨V, _, G, _, h3, h4⟩
  cases i
  · change (if false = false then fun _ : ℕ ↦ false = true else HasD G) 3 at h3
    simp at h3
  · apply h4
    change (if true = true then fun _ : ℕ ↦ true = true else HasD G) 4
    simp

private theorem emptyGraph_not_hasD3 (V : Type) (v : V) :
    ¬ HasD (⊥ : SimpleGraph V) 3 := by
  intro h
  obtain ⟨w, hw⟩ := h 1 (by decide) (by decide) (fun _ ↦ v)
  let : IsEmpty {i : Fin (3 * 1) // (⊥ : SimpleGraph V).Adj w ((fun _ ↦ v) i)} :=
    ⟨fun i ↦ i.property⟩
  rw [Nat.card_of_isEmpty] at hw
  omega

def evidence : Registration arena (type_of% (@luczak_polcyn_reiher_conjecture_5_3)) where
  actual := realize signature (fun _ _ G ↦ HasD G) (fun a ↦ nomatch a)
  bridge := Iff.rfl
  variation := ⟨luczak_polcyn_reiher_conjecture_5_3, intervention false, intervention_fails false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention i, ?_, rfl, intervention_fails i⟩
      intro j h
      funext V G
      change HasD G = (if j = i then fun _ : ℕ ↦ i = true else HasD G)
      rw [ite_eq_right h]
    · intro a
      exact nomatch a
  dependence := by
    intro i
    obtain ⟨V, _, G, _, h3, hNot4⟩ := luczak_polcyn_reiher_conjecture_5_3
    have hNonempty : Nonempty V := by
      by_contra h
      let : IsEmpty V := not_nonempty_iff.mp h
      have h4 : HasD G 4 := by
        intro m hm _ x
        exact isEmptyElim (x ⟨0, by omega⟩)
      exact hNot4 h4
    obtain ⟨v⟩ := hNonempty
    refine ⟨V, G, ⊥, ?_⟩
    intro h
    have hEq : HasD G 3 = HasD (⊥ : SimpleGraph V) 3 := congrFun h 3
    exact emptyGraph_not_hasD3 V v (hEq ▸ h3)

set_option linter.style.longLine false in
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@luczak_polcyn_reiher_conjecture_5_3) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G ↦ HasD G) (fun a ↦ nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["arg", "body", "arg", "arg", "body", "arg", "fn", "arg", "fn"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["arg", "body", "arg", "arg", "body", "arg", "arg", "arg", "fn"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4
