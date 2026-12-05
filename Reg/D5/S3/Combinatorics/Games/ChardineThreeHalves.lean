import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Games.ChardineThreeHalves

open _root_.D5.S3.Combinatorics.Games.ChardineThreeHalves
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Games.ChardineThreeHalves

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ → ℤ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ u N => W u N) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ u N, Walk u N → 2 * R.readout () u N ≤ 3 * D u N

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h (fun _ => 0) 0 (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  change 2 * 1 ≤ 3 * D (fun _ => 0) 0 at h0
  have hD : D (fun _ => 0) 0 = 0 := rfl
  omega

private theorem dependence : ObservationalDependence signature actual := by
  classical
  let u : ℕ → ℤ := fun i => if i = 0 then 0 else (i : ℤ) - 2
  intro i
  refine ⟨u, 0, 4, ?_⟩
  change W u 0 ≠ W u 4
  have h0 : W u 0 = 0 := rfl
  have h4 : 0 < W u 4 := by
    change 0 < (Finset.filter (fun t => u (t + 1) = u t + 1 ∧ ∃ s < t, Wit u s t)
      (Finset.range 4)).card
    apply Finset.card_pos.mpr
    refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_, 0, by decide, ?_⟩⟩
    · norm_num [u]
    · refine ⟨by norm_num [u], ?_⟩
      have he : Finset.Ico 0 3 = {0, 1, 2} := by decide
      rw [he]
      norm_num [u, Finset.sum_insert]
  omega

def sourceRegistration : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Games.ChardineThreeHalves.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Games.ChardineThreeHalves.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ u N => W u N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.ChardineThreeHalves
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Games.ChardineThreeHalves
