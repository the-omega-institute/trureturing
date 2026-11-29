import D5.S3.Zeros.Repulsion.CauchyGramBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Zeros.Repulsion.CauchyGramBound

open _root_.D5.S3.Zeros.Repulsion.CauchyGramBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

private structure Inputs where
  n : ℕ
  x : Fin n → ℝ
  c : Fin n → ℂ
  a : ℝ
  b : ℝ

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Inputs (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p K => 2 * K * ∑ j, ‖p.c j‖ ^ 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x : Fin n → ℝ) (_hx : Function.Injective x)
    (K : ℝ) (_hK : 0 ≤ K)
    (_hrow : ∀ i, 3 * (∑ j, ((x i - x j)⁻¹) ^ 2) ≤ K ^ 2)
    (c : Fin n → ℂ) (a b : ℝ),
    |(∫ t in a..b, ‖∑ j, c j * Complex.exp ((x j : ℂ) * t * Complex.I)‖ ^ 2) -
      (b - a) * ∑ j, ‖c j‖ ^ 2| ≤ R.readout () ⟨n, x, c, a, b⟩ K

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 1 (fun _ => 0) (fun i j _ => Subsingleton.elim i j)
    0 le_rfl (by simp) (fun _ => 0) 0 0
  norm_num [rejected, realize] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, (fun _ => 0), (fun _ => 1), 0, 0⟩, 0, 1, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @exponential_gram_distortion_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exponential_gram_distortion_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exponential_gram_distortion_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Zeros.Repulsion.CauchyGramBound.exponential_gram_distortion_le.__information_unit
  realizationName := `Reg.D5.S3.Zeros.Repulsion.CauchyGramBound.family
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
    (fun _ p K => 2 * K * ∑ j, ‖p.c j‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Repulsion.CauchyGramBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Zeros.Repulsion.CauchyGramBound
