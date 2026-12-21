import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.ExtremalExcess
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Reg.Support.SingleDependentReadout

/-! The observed extremal excess depends on the natural budget. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.SixAdjacency.ExtremalExcess

open LeanInformationAudit Filter
open scoped Topology
open _root_.D5.S3.Combinatorics.Graph.Distances.SixAdjacency
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => E6 s) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := Tendsto (fun s : ℕ => R.readout () () s / (s : ℝ) ^ 2) atTop (𝓝 (1 / 12 : ℝ))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  change Tendsto (fun s : ℕ => (0 : ℝ) / (s : ℝ) ^ 2) atTop (𝓝 (1 / 12 : ℝ)) at h
  simp only [zero_div] at h
  have hz : (0 : ℝ) = 1 / 12 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at hz

def family : Registration arena (type_of% @tendsto_E6_div_sq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_E6_div_sq, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zero_rejected
  dependence := by
    intro _
    refine ⟨(), (9 : ℕ), (200 : ℕ), ?_⟩
    change E6 9 ≠ E6 200
    have upper := E6_upper (s := 9) (by decide)
    have lower := E6_lower 1 (s := 200) (by decide)
    norm_num at upper lower
    exact ne_of_lt (by linarith)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@tendsto_E6_div_sq) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.SixAdjacency.tendsto_E6_div_sq.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Distances.SixAdjacency.ExtremalExcess.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => E6 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.SixAdjacency.ExtremalExcess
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

end
end Reg.D5.S3.Combinatorics.Graph.Distances.SixAdjacency.ExtremalExcess
