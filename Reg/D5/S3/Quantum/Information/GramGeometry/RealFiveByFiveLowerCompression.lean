import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLowerCompression
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open Matrix LeanInformationAudit
open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLowerCompression
  (det_lt_neg_sq_of_coupled_caps)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLowerCompression

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p C => (!![p.1, C; C, p.2] : Matrix (Fin 2) (Fin 2) ℝ).det)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (a b TJ D M B X U gap C : ℝ)
    (_ : 0 ≤ D) (_ : 0 < B) (_ : 0 ≤ X)
    (_ : 0 ≤ a * b) (_ : a * b + B * D ≤ M)
    (_ : TJ ^ 2 ≤ D * X)
    (_ : 0 ≤ U) (_ : M * (B + X) ≤ B * U ^ 2)
    (_ : 0 < gap) (_ : U + gap < |C - TJ|),
    let d := r.readout () ⟨a, b⟩ C
    d < -gap ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 0 0 0 0 0 1 0 0 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [rejected, realize] at hz

private theorem state_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, 0⟩, 0, 1, ?_⟩
  norm_num [actual, realize, Matrix.det_fin_two_of]

private def source : Registration arena (type_of% @det_lt_neg_sq_of_coupled_caps) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_lt_neg_sq_of_coupled_caps, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := state_dependence

/-- The conclusion let reads the determinant. The diagonal is a parameter and C is the state. -/
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@det_lt_neg_sq_of_coupled_caps) (Realization signature) Unit Unit where
  unitName := .str ``det_lt_neg_sq_of_coupled_caps "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p C => (!![p.1, C; C, p.2] : Matrix (Fin 2) (Fin 2) ℝ).det)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLowerCompression
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLowerCompression
