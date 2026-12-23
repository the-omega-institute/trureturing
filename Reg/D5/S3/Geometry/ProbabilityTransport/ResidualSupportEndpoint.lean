import D5.S3.Geometry.ProbabilityTransport.ResidualSupportEndpoint
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The endpoint atom is compared with the budget of the signed errors. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ResidualSupportEndpoint

open _root_.CostTransport.ResidualSupportEndpoint
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀
      (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l q r s ρ : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hq : q ∈ Icc l r) (_hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w)
      (_hHigh : Q (Ici r) = 0) (_hSupport : ∀ᵐ w ∂Q, w ≤ s)
      (_hTail : ∀ x < s, 0 < Q (Ioi x)) (_hρ : 0 < ρ),
      (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
        IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
      s ≤ l ∨ (s ≤ q ∧ O.readout () () ρ ≤ (∫ w in {s}, g w / w ∂Q))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := Measure.dirac 2
  have hq : (2 : ℝ) ∈ Icc 1 3 := by norm_num
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by norm_num [Q, ae_dirac_eq]
  have hSign : ∀ᵐ w ∂Q, w ∈ Ioo 1 3 → (0 : ℝ) ≤ 4 :=
    Filter.Eventually.of_forall (fun _ _ => by norm_num)
  have hHigh : Q (Ici 3) = 0 := by
    norm_num [Q, Measure.dirac_apply', measurableSet_Ici]
  have hSupport : ∀ᵐ w ∂Q, w ≤ 2 := by norm_num [Q, ae_dirac_eq]
  have hTail (x : ℝ) (hx : x < 2) : 0 < Q (Ioi x) := by
    simp [Q, Measure.dirac_apply', measurableSet_Ioi, hx]
  have budgetLaw := law Q (fun _ => 4) (integrable_const _) (c := 1) (l := 1)
    (q := 2) (r := 3) (s := 2) (ρ := 3) zero_lt_one le_rfl hQ hq hSign hHigh
    hSupport hTail (by norm_num)
  have hAtom : (∫ w in {(2 : ℝ)}, (4 : ℝ) / w ∂Q) = 2 := by
    rw [Measure.restrict_eq_self_of_ae_mem (by simp [Q, ae_dirac_eq])]
    norm_num [Q, integral_dirac]
  have hzero : rejected.readout () () (3 : ℝ) = 0 := rfl
  have hStable := budgetLaw.mpr (Or.inr ⟨le_rfl, by rw [hzero, hAtom]; norm_num⟩)
  have hBound := ((stable_iff_endpoint_atom Q (fun _ => 4) (integrable_const _)
    zero_lt_one le_rfl hQ hq hSign hHigh
    hSupport hTail (show (0 : ℝ) < 3 by norm_num)).mp hStable)
  rw [hAtom] at hBound
  norm_num at hBound

def family : Registration arena (type_of% @stable_iff_endpoint_atom) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_iff_endpoint_atom, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_iff_endpoint_atom) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.ResidualSupportEndpoint.stable_iff_endpoint_atom.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ResidualSupportEndpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ResidualSupportEndpoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ResidualSupportEndpoint
