import D5.S3.Geometry.Lorentz.TransverseMediatorBudget
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.TransverseMediatorBudget
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.TransverseMediatorBudget

noncomputable section

private abbrev Parameters := Σ n : ℕ, Fin n → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters
    (fun p => Fin p.1 → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p coupling => budget p.1 p.2 coupling) (fun e => nomatch e)

private def altered : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def budgetLaw (R : Realization signature) : Prop :=
  ∀ (n : ℕ) (wave : ℝ) (margin coupling : Fin n → ℝ) (_hmargin : ∀ j, 0 < margin j),
    ((∀ (a : ℝ) (b : Fin n → ℝ), 0 ≤ directed n wave margin coupling a b) ↔
      R.readout () ⟨n, margin⟩ coupling ≤ wave) ∧
      ∀ (massSquared : Fin n → ℝ) (efficiency : ℝ),
        (∀ j, 0 < massSquared j) → 0 ≤ efficiency →
        (∀ j, margin j ≤ efficiency * massSquared j) →
        budget n margin coupling ≤ wave →
        budget n massSquared coupling ≤ efficiency * wave

private abbrev arena : Arena := ⟨signature, budgetLaw⟩

private theorem altered_fails : ¬ arena.Law altered := by
  intro law
  have nonnegative (a : ℝ) (b : Fin 1 → ℝ) :
      0 ≤ directed 1 0 (fun _ => 1) (fun _ => 0) a b := by
    unfold directed
    simp only [zero_mul, mul_zero, sub_zero, one_mul, zero_add]
    exact Finset.sum_nonneg fun j _ => sq_nonneg (b j)
  have comparison := (law 1 0 (fun _ => 1) (fun _ => 0) (fun _ => zero_lt_one)).1.mp nonnegative
  change (1 : ℝ) ≤ 0 at comparison
  exact (not_le_of_gt zero_lt_one) comparison

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, fun _ => 1⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change budget 1 (fun _ => 1) (fun _ => 0) ≠ budget 1 (fun _ => 1) (fun _ => 1)
  norm_num [budget]

def source : Registration arena (type_of% sharp_cone_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_cone_budget, altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    sharp_cone_budget (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TransverseMediatorBudget.sharp_cone_budget.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TransverseMediatorBudget.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p coupling => budget p.1 p.2 coupling)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TransverseMediatorBudget
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.TransverseMediatorBudget
