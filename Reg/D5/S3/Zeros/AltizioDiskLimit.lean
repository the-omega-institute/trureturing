import D5.S3.Zeros.AltizioDiskLimit
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open _root_.D5.S3.Zeros.AltizioDiskLimit (claim result score region)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Zeros.AltizioDiskLimit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℂ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => score n) (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∃ m : ℕ → ℝ, (∀ n : ℕ, 0 < n → IsLeast (R.readout () () n '' region) (m n)) ∧
    Tendsto m atTop (𝓝 (2 * Real.pi))

private theorem source_bridge : claim ↔ arena.Law actual := Iff.rfl

private theorem bad_fails : ¬ arena.Law bad := by
  change ¬ ∃ m : ℕ → ℝ, (∀ n : ℕ, 0 < n → IsLeast ((fun _ : ℂ => (0 : ℝ)) '' region) (m n)) ∧
    Tendsto m atTop (𝓝 (2 * Real.pi))
  rintro ⟨m,hm,ht⟩
  have he : m =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨z,_,hz⟩ := (hm n hn).1
    exact hz.symm
  have h : 2 * Real.pi = 0 := tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
  exact (ne_of_gt (by positivity : 0 < 2 * Real.pi)) h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change score 1 ≠ score 2
  intro h
  have hx := congrFun h (1 : ℂ)
  norm_num [score, Finset.sum_range_succ] at hx

def evidence : Registration arena claim where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp result, bad, bad_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual bad bad_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization signature) Unit Unit where
  unitName := `D5.S3.Zeros.AltizioDiskLimit.result.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => score n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.AltizioDiskLimit
    definition := some {
      owner := `D5.S3.Zeros.AltizioDiskLimit
      name := ``claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      -- Select the score function at length n inside the image.
      path := #["arg", "body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Zeros.AltizioDiskLimit
