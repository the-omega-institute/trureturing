import D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source audits for matching incidences and the true-support parity hypothesis. -/

open _root_.D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching

universe u e b
noncomputable section

namespace Incidence

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ X : Type u, Σ E : Type e, Σ B : Type b, Σ _ : Fintype B,
    Σ _ : E → X, Σ _ : E → X, B → Finset X

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,e,b} (fun P => P.2.1) (fun _ => ℕ)

private def actual : Realization sig.{u,e,b} :=
  realize sig (fun _ ⟨X,_,B,FB,l,r,blocks⟩ j => @incidence X B FB blocks (l j) (r j))
    (fun i => nomatch i)

private def rejected : Realization sig.{u,e,b} :=
  realize sig (fun _ _ _ => 1) (fun i => nomatch i)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,e,b}
  Law R := ∀ {X : Type u} {E : Type e} {B : Type b} [Fintype E] [FB : Fintype B]
    (G : SimpleGraph X) (l r : E → X), EdgePacking G l r → ∀ blocks : B → Finset X,
    (∀ misses : B → Finset X,
      (∀ b, (G.induce (blocks b : Set X)).IsVertexCover
        {x | x.val ∈ misses b}) →
      ∑ j, R.readout () ⟨X,E,B,FB,l,r,blocks⟩ j ≤ ∑ b, (misses b).card) ∧
    ((∀ b ⦃x y⦄, x ∈ blocks b → y ∈ blocks b → G.Adj x y →
        ∃ j, x = l j ∧ y = r j ∨ y = l j ∧ x = r j) →
      ∃ misses : B → Finset X,
        (∀ b, misses b ⊆ blocks b ∧ (G.induce (blocks b : Set X)).IsVertexCover
          {x | x.val ∈ misses b}) ∧
        ∑ b, (misses b).card = ∑ j, incidence blocks (l j) (r j))

private abbrev Row := ULift.{u} (Fin 2)
private abbrev Edge := ULift.{e} Unit
private abbrev Block := ULift.{b} Unit
private def l : Edge.{e} → Row.{u} := fun _ => ⟨0⟩
private def r : Edge.{e} → Row.{u} := fun _ => ⟨1⟩

private theorem bad : ¬ arena.{u,e,b}.Law rejected.{u,e,b} := by
  intro H
  have packed : EdgePacking (⊤ : SimpleGraph Row.{u}) l.{u,e} r.{u,e} := by
    refine ⟨fun _ => ?_,fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    · change (⊤ : SimpleGraph Row.{u}).Adj ⟨0⟩ ⟨1⟩
      simp
    · intro _ _
      change (⟨0⟩ : Row.{u}) ≠ ⟨1⟩
      decide
  have result := (H (⊤ : SimpleGraph Row.{u}) l.{u,e} r.{u,e} packed
    (fun _ : Block.{b} => ∅)).1 (fun _ => ∅) fun _ => by simp
  change (∑ _ : Edge.{e}, (1 : ℕ)) ≤ ∑ _ : Block.{b}, (∅ : Finset Row.{u}).card at result
  simp at result

def source : Registration arena.{u,e,b} (type_of% @incidence_bound.{u,e,b}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@incidence_bound,rejected,bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro role
    let E := ULift.{e} (Fin 2)
    let B := ULift.{b} Unit
    let U := ULift.{u} (Fin 2)
    let f : E → U := fun j => ⟨j.down⟩
    let g : E → U := fun _ => ⟨0⟩
    let blk : B → Finset U := fun _ => {⟨0⟩}
    refine ⟨⟨U,E,B,inferInstance,f,g,blk⟩,⟨0⟩,⟨1⟩,?_⟩
    change incidence blk ⟨0⟩ ⟨0⟩ ≠ incidence blk ⟨1⟩ ⟨0⟩
    have hl : incidence blk ⟨0⟩ ⟨0⟩ = 1 := by
      classical
      simp [incidence,blk]
    have hr : incidence blk ⟨1⟩ ⟨0⟩ = 0 := by
      classical
      have hn : (⟨1⟩ : U) ≠ ⟨0⟩ := by decide
      simp [incidence,blk,hn]
    rw [hl,hr]
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@incidence_bound.{u,e,b}) (Realization sig.{u,e,b}) Unit Unit where
  unitName := .str ``incidence_bound "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,e,b}⟩
  objectArena := .source ⟨arena.{u,e,b}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,e,b} ⟨source.{u,e,b}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨X,_,B,FB,l,r,blocks⟩ j =>
    @incidence X B FB blocks (l j) (r j)) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching
    definition := none
    coordinates := #[0,1,2,6,7,9]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "fn","arg","body","body","fn","arg","arg","body"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Incidence

namespace Parity

set_option linter.checkUnivs false in
private abbrev Params := Σ X : Type u, Σ C : Type e, Σ _ : Fintype X, C → X → Bool

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,e} (fun P => P.2.1) (fun _ => ℕ)

private def actual : Realization sig.{u,e} :=
  realize sig (fun _ ⟨_,_,FX,truth⟩ j => letI := FX
    (Finset.univ.filter fun x => truth j x = true).card) (fun i => nomatch i)

private def rejected : Realization sig.{u,e} :=
  realize sig (fun _ _ _ => 0) (fun i => nomatch i)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,e}
  Law R := ∀ {X : Type u} {C : Type e} [FX : Fintype X] (sw : C → X → X)
    (inv : ∀ c, Function.Involutive (sw c)) (truth : C → X → Bool),
      (∃ c, Even (R.readout () ⟨X,C,FX,truth⟩ c) ∧
        (∀ x, truth c x = true → sw c x ≠ x) ∧ ∃ x, truth c x ≠ truth c (sw c x)) →
      ∃ (c : C) (l : Fin 2 → X), EdgePacking (involutionGraph sw inv truth) l (sw c ∘ l) ∧
        ∀ i, truth c (l i) = true ∧ truth c (sw c (l i)) = false

private abbrev Row := ULift.{u} Bool
private abbrev Column := ULift.{e} Unit
private def sw (_ : Column.{e}) (x : Row.{u}) : Row.{u} := ⟨!x.down⟩
private def truth (_ : Column.{e}) (x : Row.{u}) : Bool := x.down

private theorem bad : ¬ arena.{u,e}.Law rejected.{u,e} := by
  intro H
  have inv : ∀ c, Function.Involutive (sw.{u,e} c) := by
    rintro c ⟨x⟩
    cases x <;> rfl
  have free : ∀ c x, sw.{u,e} c x ≠ x := by
    rintro c ⟨x⟩
    cases x
    · change (⟨true⟩ : Row.{u}) ≠ ⟨false⟩
      decide
    · change (⟨false⟩ : Row.{u}) ≠ ⟨true⟩
      decide
  obtain ⟨c,l,h,_⟩ := H sw.{u,e} inv truth.{u,e}
    ⟨⟨()⟩, ⟨0,rfl⟩, fun x _ => free ⟨()⟩ x, ⟨false⟩, by decide⟩
  have hl : Function.Surjective l := by
    have hb := (Fintype.bijective_iff_injective_and_card l).2 ⟨h.2.1,by simp [Row]⟩
    exact hb.2
  obtain ⟨k,hk⟩ := hl (sw c (l 0))
  exact h.2.2.2 k 0 hk

def source : Registration arena.{u,e} (type_of% @exists_two_conflicts.{u,e}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_two_conflicts,rejected,bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro role
    let X := ULift.{u} Unit
    let C := ULift.{e} Bool
    let t : C → X → Bool := fun c _ => c.down
    refine ⟨⟨X,C,inferInstance,t⟩,⟨false⟩,⟨true⟩,?_⟩
    change (Finset.univ.filter fun _ : X => false = true).card ≠
      (Finset.univ.filter fun _ : X => true = true).card
    simp

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_two_conflicts.{u,e}) (Realization sig.{u,e}) Unit Unit where
  unitName := .str ``exists_two_conflicts "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,e}⟩
  objectArena := .source ⟨arena.{u,e}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,e} ⟨source.{u,e}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_,_,FX,truth⟩ j => letI := FX
    (Finset.univ.filter fun x => truth j x = true).card) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching
    definition := none
    coordinates := #[0,1,5]
    readouts := #[{
      path := #["body","body","body","body","body","body","domain","arg","body","fn","arg","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Parity

end
end Reg.D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching
