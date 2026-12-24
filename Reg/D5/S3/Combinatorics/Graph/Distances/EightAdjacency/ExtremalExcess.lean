import D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Reg.Support.SingleDependentReadout

/-! The bounds and the limit observe the extremal excess as a function of the budget. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess

open LeanInformationAudit Filter
open scoped Topology
open _root_.D5.S3.Combinatorics.Graph.Distances.EightAdjacency
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => E8 s) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def largeReadout : Realization signature :=
  realize signature (fun _ _ _ => 10^12) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 402, 500000, ?_⟩
  change E8 402 ≠ E8 500000
  have upper := E8_upper (s := 402) (by decide)
  have lower := E8_lower 1 (by decide) (s := 500000) (by decide)
  norm_num at upper lower
  exact ne_of_lt (by linarith)

def limitArena : Arena where
  signature := signature
  Law R := Tendsto (fun s : ℕ => R.readout () () s / (s : ℝ)^3) atTop (𝓝 (1 / 120 : ℝ))

def upperArena : Arena where
  signature := signature
  Law R := ∀ {s : ℕ}, 402 ≤ s →
    R.readout () () s ≤ (s : ℝ)^3 / 120 + (7 / 2) * (s : ℝ)^2 + 7 * s + 8

def lowerArena : Arena where
  signature := signature
  Law R := ∀ d : ℕ, d ≠ 0 → ∀ {s : ℕ}, 67 * (5^d + 1) ≤ s →
    (1 / 120 - 1 / (40 * ((5 : ℝ)^d + 1))) * (s : ℝ)^3 -
      (2010 * ((5 : ℝ)^d + 1) / 40) * (s : ℝ)^2 ≤ R.readout () () s

private theorem limit_rejected : ¬ limitArena.Law zeroReadout := by
  intro h
  change Tendsto (fun s : ℕ => (0 : ℝ) / (s : ℝ)^3) atTop (𝓝 (1 / 120 : ℝ)) at h
  simp only [zero_div] at h
  have he : (0 : ℝ) = 1 / 120 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at he

private theorem upper_rejected : ¬ upperArena.Law largeReadout := by
  intro h
  have h' := h (s := 402) (by decide)
  change (10 : ℝ)^12 ≤ (402 : ℝ)^3 / 120 + (7 / 2) * (402 : ℝ)^2 + 7 * 402 + 8 at h'
  norm_num at h'

private theorem lower_rejected : ¬ lowerArena.Law zeroReadout := by
  intro h
  have h' := h 1 (by decide) (s := 500000) (by decide)
  change (1 / 120 - 1 / (40 * ((5 : ℝ)^1 + 1))) * (500000 : ℝ)^3 -
    (2010 * ((5 : ℝ)^1 + 1) / 40) * (500000 : ℝ)^2 ≤ 0 at h'
  norm_num at h'

def limitFamily : Registration limitArena (type_of% @tendsto_E8_div_cube) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_E8_div_cube, zeroReadout, limit_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    limitArena.Law actual zeroReadout limit_rejected
  dependence := dependence

def limitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@tendsto_E8_div_cube) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.EightAdjacency.tendsto_E8_div_cube.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => E8 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def upperFamily : Registration upperArena (type_of% @E8_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@E8_upper, largeReadout, upper_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    upperArena.Law actual largeReadout upper_rejected
  dependence := dependence

def upperRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@E8_upper) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.EightAdjacency.E8_upper.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess.upperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upperArena⟩
  objectArena := .source ⟨upperArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source upperArena ⟨upperFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => E8 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowerFamily : Registration lowerArena (type_of% @E8_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@E8_lower, zeroReadout, lower_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowerArena.Law actual zeroReadout lower_rejected
  dependence := dependence

def lowerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@E8_lower) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.EightAdjacency.E8_lower.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess.lowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena⟩
  objectArena := .source ⟨lowerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source lowerArena ⟨lowerFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => E8 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ExtremalExcess
