import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.AnalyticClosure.OeisA229049ExactConstant

namespace Reg.D5.S3.AnalyticClosure.OeisA229049ExactConstant

open _root_.D5.S3.AnalyticClosure.OeisA229049ExactConstant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter
open scoped Topology

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => a n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    (∃! d : ℝ, 1 < d ∧ growthPolynomial d = 0) ∧
    (∃! r : ℝ, 0 < r ∧ constantPolynomial r = 0) ∧
    ∀ d r : ℝ, 1 < d → growthPolynomial d = 0 → 0 < r → constantPolynomial r = 0 →
      Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ) * (R.readout () () n : ℝ) / d ^ n)
        atTop (𝓝 (r / Real.pi ^ (5 / 2 : ℝ)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨d, hd, _⟩ := h.1
  obtain ⟨r, hr, _⟩ := h.2.1
  have hlimit := h.2.2 d r hd.1 hd.2 hr.1 hr.2
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (r / Real.pi ^ (5 / 2 : ℝ))) := by
    simpa [rejected, realize] using hlimit
  exact (div_pos hr.1 (Real.rpow_pos_of_pos Real.pi_pos _)).ne'
    (tendsto_nhds_unique hz tendsto_const_nhds)

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change a 0 ≠ a 1
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.AnalyticClosure.OeisA229049ExactConstant.result.__information_unit
  realizationName := `Reg.D5.S3.AnalyticClosure.OeisA229049ExactConstant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.AnalyticClosure.OeisA229049ExactConstant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.AnalyticClosure.OeisA229049ExactConstant
