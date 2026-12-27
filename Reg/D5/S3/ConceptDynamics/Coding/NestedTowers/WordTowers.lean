import D5.S3.ConceptDynamics.Coding.NestedTowers.WordTowers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the number of periodic 64-bit word towers of a period. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.WordTowers

open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.WordTowers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Set

noncomputable section

private abbrev periodSignature := signature Unit (fun _ => ℕ) (fun _ => ℕ∞)

private def periodActual : Realization periodSignature :=
  realize periodSignature
    (fun _ _ n => {w : ℤ → BitVec 64 | IsWordTower w ∧ ∀ k, w (k + n) = w k}.encard)
    (fun e => nomatch e)

private def periodErased : Realization periodSignature :=
  realize periodSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev periodArena : Arena where
  signature := periodSignature
  Law R := Function.Bijective wordTile ∧
    (∀ w : ℤ → BitVec 64,
      IsWordTower w ↔ IsTower (7 : Fin 8) (allEq true) fun k => wordTile (w k)) ∧
    (∀ w : ℤ → BitVec 64, IsWordTower w → ∀ k : ℤ,
      (w k).getLsbD 63 = decide (w (k - 2) = 0xFFFFFFFFFFFFFFFF#64)) ∧
    {w | IsWordTower w ∧ ∀ k, w k &&& 0x33FF33FFFFFFFFFF#64 = 0x33FF33FFFFFFFFFF#64} =
      {(fun _ => 0xFFFFFFFFFFFFFFFF#64 : ℤ → BitVec 64), fun _ => 0x7FFFFFFFFFFFFFFF#64} ∧
    (∀ L : ℕ, 1 ≤ L → {v : Fin L → BitVec 64 |
      ∃ w, IsWordTower w ∧ ∃ k : ℤ, ∀ i : Fin L, v i = w (k + (i : ℕ))}.ncard = 2 ^ (56 * L + 8)) ∧
    ∀ n : ℕ, 1 ≤ n → R.readout () () n = (2 ^ (56 * n) + 1 : ℕ)

private theorem periodErased_rejected : ¬ periodArena.Law periodErased := by
  intro h
  have h0 : (0 : ℕ∞) = ((2 ^ (56 * 1) + 1 : ℕ) : ℕ∞) := h.2.2.2.2.2 1 le_rfl
  exact (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)) h0.symm

private theorem periodDependence : ObservationalDependence periodSignature periodActual := by
  rintro ⟨⟩
  refine ⟨(), 1, 2, fun h => ?_⟩
  have h3 := (word_towers.2.2.2.2.2 1 le_rfl).symm.trans (h.trans (word_towers.2.2.2.2.2 2
    (by decide)))
  norm_num at h3

def periodSource : Registration periodArena (type_of% @word_towers) where
  actual := periodActual
  bridge := Iff.rfl
  variation := ⟨@word_towers, periodErased, periodErased_rejected⟩
  sensitivity := sensitivity periodArena.Law periodActual periodErased periodErased_rejected
  dependence := periodDependence

def periodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_towers) (Realization periodSignature) Unit Unit where
  unitName := .str ``word_towers "audit"
  realizationName := ``periodSource
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena⟩
  objectArena := .source ⟨periodArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodArena ⟨periodSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize periodSignature
    (fun _ _ n => {w : ℤ → BitVec 64 | IsWordTower w ∧ ∀ k, w (k + n) = w k}.encard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.WordTowers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.WordTowers
