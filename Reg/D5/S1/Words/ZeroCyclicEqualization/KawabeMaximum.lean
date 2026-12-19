import D5.S1.Words.ZeroCyclicEqualization.KawabeMaximum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Kawabe.CyclicGapOrder
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Words.ZeroCyclicEqualization.KawabeMaximum

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := WithTop ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ => worstCaseCost) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (_hn : 0 < n),
    R.readout () () n = (((((n : ℤ) - 2) ^ 2 / 4).toNat : ℕ) : WithTop ℕ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h4 := h (n := 4) (by decide)
  change (0 : WithTop ℕ) = 1 at h4
  exact zero_ne_one h4

noncomputable def family : Registration arena (type_of% (@worstCase_zeroCyclicCost)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@worstCase_zeroCyclicCost, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), 1, 4, ?_⟩
    change worstCaseCost 1 ≠ worstCaseCost 4
    rw [worstCase_zeroCyclicCost (n := 1) (by decide),
      worstCase_zeroCyclicCost (n := 4) (by decide)]
    change (0 : WithTop ℕ) ≠ 1
    exact zero_ne_one

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@worstCase_zeroCyclicCost) (type_of% actual) Unit Unit := {
  unitName := `Kawabe.CyclicGapOrder.worstCase_zeroCyclicCost.__information_unit,
  realizationName := `Reg.D5.S1.Words.ZeroCyclicEqualization.KawabeMaximum.family,
  realizationSource := none, generated := false,
  arena := .source ⟨arena⟩, objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous, localNames := false,
  realization := .source arena ⟨family⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature actual.readout actual.anchor),
  variation := .absent, sensitivity := .absent, partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S1.Words.ZeroCyclicEqualization.KawabeMaximum, definition := none,
    coordinates := #[],
    readouts := #[{
      path := #["body", "body", "fn", "arg"],
      stateBinder := 0, functionOperand := false, stateOperand := none,
      booleanPredicate := false }] },
  continuation := .unknown, familyRecord := none, options := #[] }

end Reg.D5.S1.Words.ZeroCyclicEqualization.KawabeMaximum
