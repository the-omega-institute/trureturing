import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Compositions.HeinzA323111
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Compositions.HeinzA323111

open _root_.D5.S3.Combinatorics.Compositions.HeinzA323111 (count result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter Topology

noncomputable section

abbrev signature : Signature.{0,0,0,0,0} :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => 8 * (count n : ℝ) / ((n : ℝ) * 2 ^ n))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev sourceArena : Arena.{0,0,0,0,0} where
  signature := signature
  Law r := Tendsto (r.readout () ()) atTop (𝓝 (1 : ℝ))

theorem rejected_law : ¬ sourceArena.Law rejected := by
  intro h
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) at h
  exact zero_ne_one (tendsto_nhds_unique hzero h)

def evidence : Registration sourceArena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    sourceArena.Law actual rejected rejected_law
  dependence := by
    intro i
    cases i
    have h : ∃ n : ℕ, actual.readout () () n ≠ actual.readout () () 0 := by
      by_contra! h
      have h0 : actual.readout () () 0 = 0 := by simp [actual, realize]
      have hfun : actual.readout () () = fun _ => (0 : ℝ) := funext fun n => (h n).trans h0
      have ht : sourceArena.Law actual := result
      change Tendsto (actual.readout () ()) atTop (𝓝 1) at ht
      rw [hfun] at ht
      exact rejected_law ht
    obtain ⟨n, hn⟩ := h
    exact ⟨(), n, 0, hn⟩

def result_registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
      (@_root_.D5.S3.Combinatorics.Compositions.HeinzA323111.result)
      (type_of% (realize.{0,0,0,0,0} signature
        (fun _ _ n => 8 * (count n : ℝ) / ((n : ℝ) * 2 ^ n))
        (fun e => nomatch e))) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Compositions.HeinzA323111.unit
  realizationName := `Reg.D5.S3.Combinatorics.Compositions.HeinzA323111.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨sourceArena⟩
  objectArena := .source ⟨sourceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sourceArena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize.{0,0,0,0,0} signature
    (fun _ _ n => 8 * (count n : ℝ) / ((n : ℝ) * 2 ^ n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.HeinzA323111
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

end

end Reg.D5.S3.Combinatorics.Compositions.HeinzA323111
