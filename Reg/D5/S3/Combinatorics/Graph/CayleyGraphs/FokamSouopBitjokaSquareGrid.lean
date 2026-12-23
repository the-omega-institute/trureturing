import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid
import Mathlib.Algebra.Group.ULift

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid (hostOrder result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph

universe u

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ r => hostOrder r) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ r => hostOrder r + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℕ), 3 ≤ r →
    (∃ S : Set (ZMod (r * (r + 2))),
      0 ∉ S ∧ (∀ x ∈ S, -x ∈ S) ∧
      Nonempty ((pathGraph r).boxProd (pathGraph r) ↪g addCayley S) ∧
      Nat.card (ZMod (r * (r + 2))) = r * (r + 2)) ∧
    (∀ (A : Type u) [AddCommGroup A] [Finite A] (S : Set A),
      0 ∉ S → (∀ x ∈ S, -x ∈ S) →
      Nonempty ((pathGraph r).boxProd (pathGraph r) ↪g addCayley S) →
      R.readout () () r ≤ Nat.card A)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let r := 3
  have hr : 3 ≤ r := by decide
  obtain ⟨S, hZero, hNeg, ⟨f⟩, hCard⟩ := (result.{u} r hr).1
  let : NeZero (r * (r + 2)) := ⟨by positivity⟩
  let e : ULift.{u} (ZMod (r * (r + 2))) ≃+ ZMod (r * (r + 2)) := AddEquiv.ulift
  let T : Set (ULift.{u} (ZMod (r * (r + 2)))) := e ⁻¹' S
  have hZeroT : 0 ∉ T := by simpa [T, Set.mem_preimage] using hZero
  have hNegT : ∀ x ∈ T, -x ∈ T := by
    intro x hx
    change e (-x) ∈ S
    exact e.map_neg x ▸ hNeg (e x) hx
  let ef : (pathGraph r).boxProd (pathGraph r) ↪g addCayley T :=
    ⟨⟨fun x => e.symm (f x), e.symm.injective.comp f.injective⟩, by
      intro a b
      change (addCayley T).Adj (e.symm (f a)) (e.symm (f b)) ↔ _
      rw [CayleySquare.cayley_adj_iff T hZeroT hNegT]
      change e (e.symm (f b) - e.symm (f a)) ∈ S ↔ _
      rw [e.map_sub, e.apply_symm_apply, e.apply_symm_apply,
        ← CayleySquare.cayley_adj_iff S hZero hNeg]
      exact f.map_adj_iff⟩
  have hImpossible := (h r hr).2 _ T hZeroT hNegT ⟨ef⟩
  rw [Nat.card_congr e.toEquiv, hCard] at hImpossible
  exact (by decide : ¬ 16 ≤ 15) hImpossible

def source_registration : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual
    rejected rejected_law
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 3, 4, by decide⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result.{u}) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => hostOrder r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid
