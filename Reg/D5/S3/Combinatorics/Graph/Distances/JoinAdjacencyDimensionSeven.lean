import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven

open LeanInformationAudit Filter
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.Seven
open scoped Topology

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ s => sSup (RealExcessValues s) / (s : ℝ)^2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (R.readout () ()) atTop (𝓝 (1 / 20 : ℝ))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (1 / 20 : ℝ)) at h
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hzero h
  norm_num at heq

def family : Registration arena (type_of% @tendsto_source_excess_ratio) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_source_excess_ratio, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zero_rejected
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : ℕ), (2000 : ℕ), ?_⟩
    change sSup (RealExcessValues 0) / ((0 : ℕ) : ℝ)^2 ≠
      sSup (RealExcessValues 2000) / ((2000 : ℕ) : ℝ)^2
    have h := (source_excess_ratio_bounds (s := 2000) 1 (by decide)).1
    have hz : sSup (RealExcessValues 0) / ((0 : ℕ) : ℝ)^2 = 0 := by simp
    have hpos : (0 : ℝ) < (1 - (1 / 5 : ℝ)^1) / 20 - (512 + 38 * ((1 : ℕ) : ℝ)) / (20 * ((2000 : ℕ) : ℝ)) := by
      norm_num
    exact ne_of_lt (calc
      sSup (RealExcessValues 0) / ((0 : ℕ) : ℝ)^2 = 0 := hz
      _ < sSup (RealExcessValues 2000) / ((2000 : ℕ) : ℝ)^2 := hpos.trans_le h)

def registration : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@tendsto_source_excess_ratio) (Realization signature) Type Unit where
  unitName := Lean.Name.str ``tendsto_source_excess_ratio "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ s => sSup (RealExcessValues s) / (s : ℝ)^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end
end Reg.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven
