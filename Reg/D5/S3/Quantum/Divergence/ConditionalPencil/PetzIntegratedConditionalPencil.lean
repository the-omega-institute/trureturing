import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzIntegratedConditionalPencil

/-! Source-bound audits for the filled conditional pencil. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation
open _root_.PetzFilledConditionalResolvent
open _root_.PetzFilledPencilTail
open _root_.PetzIntegratedConditionalPencil
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzIntegratedConditionalPencil

namespace EntropyLoss

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x - y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {a : Type u} {e : Type v} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (_ : R.PosSemidef)
    (_ : ∀ w, X *ᵥ w = 0 → R *ᵥ w = 0) {t : ℝ} (_ : 0 < t) (_ : t < 1),
    let G := R - X
    let Xt := X + (t : ℂ) • G
    let Y := filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ (1 : Matrix e e ℂ)
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    let q := squareIntegrand hX.isHermitian Y G Z t
    IntegrableOn q (Ioi 0) ∧
    L.readout () () (Xt * (CFC.log Xt - CFC.log X)).trace.re
      (partialTraceRight Xt *
        (CFC.log (partialTraceRight Xt) - CFC.log (partialTraceRight X))).trace.re / t ^ 2 =
      ∫ v in Ioi (0 : ℝ), q v

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let a := ULift.{u} Unit
  let e := ULift.{v} Unit
  let X : Matrix (a × e) (a × e) ℂ := 0
  have hX : X.PosSemidef := Matrix.PosSemidef.zero
  have hSupport (w : a × e → ℂ) : X *ᵥ w = 0 → X *ᵥ w = 0 := id
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hi := (h hX hX hSupport ht ht1).2
  have hj := (partialTraceRight_loss_div_sq_eq_integral hX hX hSupport ht ht1).2
  have he := hi.trans hj.symm
  change (1 : ℝ) / (1 / 2) ^ 2 =
    (((X + ((1 / 2 : ℝ) : ℂ) • (X - X)) *
      (CFC.log (X + ((1 / 2 : ℝ) : ℂ) • (X - X)) - CFC.log X)).trace.re -
      (partialTraceRight (X + ((1 / 2 : ℝ) : ℂ) • (X - X)) *
        (CFC.log (partialTraceRight (X + ((1 / 2 : ℝ) : ℂ) • (X - X))) -
          CFC.log (partialTraceRight X))).trace.re) / (1 / 2) ^ 2 at he
  simp [X] at he

def sourceRegistration : Registration arena.{u,v} (type_of% @partialTraceRight_loss_div_sq_eq_integral.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partialTraceRight_loss_div_sq_eq_integral.{u,v},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he := congrFun h 0
    change (0 : ℝ) - 0 = 1 - 0 at he
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@partialTraceRight_loss_div_sq_eq_integral.{u,v}) (Realization signature) Unit Unit where
  unitName := `PetzIntegratedConditionalPencil.partialTraceRight_loss_div_sq_eq_integral.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzIntegratedConditionalPencil.EntropyLoss.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x - y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzIntegratedConditionalPencil
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EntropyLoss

end Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzIntegratedConditionalPencil
