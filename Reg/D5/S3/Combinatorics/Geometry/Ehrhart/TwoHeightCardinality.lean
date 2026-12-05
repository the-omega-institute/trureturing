import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality

universe u v w

abbrev signature : Signature where
  Params := Σ G : Type u, G → ℕ
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p z => p.2 z) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {G : Type u} [Fintype G] [AddCommGroup G] {I : Type v} [Fintype I]
    {A : I → Type w} [∀ i, AddGroup (A i)] (p : ∀ i, G →+ A i)
    (height : G → ℕ) (k : ℕ), 0 < k → height 0 = 0 →
    (∀ z ≠ 0, height z = k ∨ height z = 2*k) →
    (∀ z, height z + height (-z) = Nat.card {i : I // p i z ≠ 0}) →
    2 ≤ (univ.filter fun z => height z = 2*k).card →
    Fintype.card G ≤ 14 * ((univ.filter fun z => R.readout () ⟨G, height⟩ z = 2*k).card + 1)

private theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  classical
  intro h
  let G := ULift.{u} (ZMod 16)
  let I := ULift.{v} (Fin 4)
  let A (_ : I) := ULift.{w} (ZMod 16)
  let p (i : I) : G →+ A i :=
    (AddEquiv.ulift.symm : ZMod 16 ≃+ ULift.{w} (ZMod 16)).toAddMonoidHom.comp
      AddEquiv.ulift.toAddMonoidHom
  let height (z : G) : ℕ := if z = 0 then 0 else 2
  have hG : Fintype.card G = 16 := by simp [G]
  have hI : Fintype.card I = 4 := by simp [I]
  have hp (i : I) (z : G) : p i z = 0 ↔ z = 0 := by
    simp [p]
  have hsupport (z : G) : height z + height (-z) = Nat.card {i : I // p i z ≠ 0} := by
    have hc := Nat.card_eq_fintype_card (α := {i : I // p i z ≠ 0})
    rw [Fintype.card_subtype] at hc
    rw [hc]
    by_cases hz : z = 0
    · simp [hz, height]
    · have hn : ∀ i, p i z ≠ 0 := fun i hzero => hz ((hp i z).mp hzero)
      simp [hz, height, hI, hn]
  have hb : 2 ≤ (univ.filter fun z => height z = 2*1).card := by
    have hc : (univ.filter fun z : G => z ≠ 0).card = 15 := by
      rw [filter_ne']
      simp [hG]
    simpa [height] using (show 2 ≤ (univ.filter fun z : G => z ≠ 0).card by omega)
  have bound := h p height 1 (by decide) (by simp [height])
    (fun z hz => Or.inr (by simp [height, hz])) hsupport hb
  change Fintype.card G ≤ 14 * ((univ.filter fun _ : G => (0 : ℕ) = 2*1).card + 1) at bound
  simp [hG] at bound

def family : Registration arena.{u,v,w} (type_of% (@card_le_fourteen_of_two_heights)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_le_fourteen_of_two_heights, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other different
      exact (different (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    exact ⟨⟨ULift.{u} Bool, fun z => if z.down then 1 else 0⟩, ⟨false⟩, ⟨true⟩, by change (0 : ℕ) ≠ 1; decide⟩


def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_le_fourteen_of_two_heights) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality.card_le_fourteen_of_two_heights.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p z => p.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality
    definition := none
    coordinates := #[0,8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "fn", "arg",
        "body", "fn", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality
