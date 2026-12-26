import D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Source audits of the multiplicity coefficient in the affine-fit bounds. -/

open _root_.D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign

universe u i k
noncomputable section

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ n => n) (fun j => nomatch j)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun j => nomatch j)

private abbrev Row := ULift.{u} (Fin 3)
private abbrev Block := ULift.{i} Empty
private abbrev Coeff := ULift.{k} ℚ

private def blocks : Block.{i} → Finset Row.{u} := fun i => nomatch i.down

private theorem no_blocks (s : Finset Row.{u}) : incidence blocks.{u,i} s = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i _ => nomatch i.down)

private theorem no_failures (x y : Row.{u} → Coeff.{k}) :
    (failures blocks.{u,i} x y).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i _ => nomatch i.down)

namespace Lower

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {X : Type u} {I : Type i} {K : Type k} [Fintype X] [Fintype I] [Field K]
    (x y : X → K) (blocks : I → Finset X) (multiplicity : ℕ),
    (∀ i ∈ failures blocks x y, (blocks i).card ≤ 4) →
    (∀ s : Finset X, s.card = 3 → ¬Fits x y (s : Set X) → multiplicity ≤ incidence blocks s) →
    ¬Fits x y Set.univ →
    R.readout () () multiplicity * (Fintype.card X - 2) ≤ 2 * (failures blocks x y).card

private theorem bad : ¬ arena.{u,i,k}.Law rejected := by
  intro H
  let x : Row.{u} → Coeff.{k} := fun _ => 0
  let y : Row.{u} → Coeff.{k} := fun j => if j.down = 0 then 0 else 1
  have hf : ¬Fits x y Set.univ := by
    rintro ⟨a,b,h⟩
    have h0 := h ⟨0⟩ trivial
    have h1 := h ⟨1⟩ trivial
    have hb : (0 : Coeff.{k}) = b := by simpa [x,y] using h0
    have hc : (1 : Coeff.{k}) = b := by simpa [x,y] using h1
    exact zero_ne_one (hb.trans hc.symm)
  have out := H x y blocks.{u,i} 0 (fun j => nomatch j.down) (fun _ _ _ => Nat.zero_le _) hf
  change 1 * (Fintype.card Row.{u} - 2) ≤ 2 * (failures blocks.{u,i} x y).card at out
  simp [Row,no_failures] at out

def source : Registration arena.{u,i,k} (type_of% @failure_bound.{u,i,k}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@failure_bound,rejected,bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(),0,1,Nat.zero_ne_one⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@failure_bound.{u,i,k}) (Realization sig) Unit Unit where
  unitName := .str ``failure_bound "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,i,k}⟩
  objectArena := .source ⟨arena.{u,i,k}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,i,k} ⟨source.{u,i,k}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun j => nomatch j))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body",
        "fn","arg","fn","arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower

namespace Attainment

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {X : Type u} {I : Type i} {K : Type k} [Fintype X] [Fintype I] [Field K]
    (a b : X), a ≠ b → ∀ (blocks : I → Finset X) (multiplicity : ℕ),
    (∀ i, a ∈ blocks i → b ∈ blocks i → (blocks i).card = 4) →
    (∀ s : Finset X, s.card = 3 → a ∈ s → b ∈ s → incidence blocks s = multiplicity) →
    ∃ x y : X → K, x a = x b ∧ y a ≠ y b ∧ ¬Fits x y Set.univ ∧
      (∀ i, i ∈ failures blocks x y ↔ a ∈ blocks i ∧ b ∈ blocks i) ∧
      2 * (failures blocks x y).card = R.readout () () multiplicity * (Fintype.card X - 2)

private theorem bad : ¬ arena.{u,i,k}.Law rejected := by
  intro H
  have hab : (⟨0⟩ : Row.{u}) ≠ ⟨1⟩ := by decide
  obtain ⟨x,y,_,_,_,_,hout⟩ := H (K := Coeff.{k}) ⟨0⟩ ⟨1⟩ hab blocks.{u,i} 0
    (fun j => nomatch j.down) (fun s _ _ _ => no_blocks s)
  change 2 * (failures blocks.{u,i} x y).card = 1 * (Fintype.card Row.{u} - 2) at hout
  simp [Row,no_failures] at hout

def source : Registration arena.{u,i,k} (type_of% @failure_attainment.{u,i,k}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@failure_attainment,rejected,bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(),0,1,Nat.zero_ne_one⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@failure_attainment.{u,i,k}) (Realization sig) Unit Unit where
  unitName := .str ``failure_attainment "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,i,k}⟩
  objectArena := .source ⟨arena.{u,i,k}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,i,k} ⟨source.{u,i,k}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun j => nomatch j))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body",
        "arg","body","arg","body","arg","arg","arg","arg","arg","fn","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attainment

end
end Reg.D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign
