import D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the sharp bound on momentum routing in a contraction tree. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n / 2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let capacity : ℕ → ℕ := R.readout () ()
    Tree.BalancedRouting ∧ Tree.BranchBound capacity ∧ Tree.AttainsEvenBound

private theorem erased_fails : ¬ arena.Law erased := by
  intro hlaw
  have zeroBound : Tree.BranchBound (fun _ => 0) := hlaw.2.1
  obtain ⟨s, t, inner, outer, outside, branch, conserved, balance, hout, hext, _hN, hflow⟩ :=
    wick_tree_routing.2.2 0 1 (by norm_num)
  have bound := (zeroBound branch conserved outside balance 1 hout.le (fun p hp => (hext p hp).le)).2
  simp only [hflow] at bound
  norm_num at bound

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 4, 6, ?_⟩
  change (4 : ℕ) / 2 ≠ 6 / 2
  decide

def source : Registration arena (type_of% @wick_tree_routing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wick_tree_routing, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wick_tree_routing) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting.wick_tree_routing.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting
