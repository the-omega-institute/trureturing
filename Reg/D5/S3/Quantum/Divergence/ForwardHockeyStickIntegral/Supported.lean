import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported

/-! Source-bound audits of the reference logarithm and the signed loss. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral
open _root_.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
open _root_.D5.S3.Quantum.Divergence.SupportAwareRelativeEntropy
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open _root_.D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity (helstromGapDensity)
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (density_posSemidef)
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported

abbrev logSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def logActual : Realization logSignature :=
  realize logSignature (fun _ _ => Real.log) (fun e => nomatch e)

private def negativeOne : Realization logSignature :=
  realize logSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev pairArena : Arena where
  signature := logSignature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (_ : ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0),
    let E := forwardProfile hA.isHermitian hB.isHermitian
    IntegrableOn (fun s => (E s - rtrace (A - s • B)) / s) (Ioo 0 1) ∧
    IntegrableOn (fun s => E s / s) (Ioi 1) ∧
    (A * (CFC.log A - cfc (L.readout () ()) B)).trace.re =
      (∫ s in Ioo (0 : ℝ) 1, (E s - rtrace (A - s • B)) / s) +
      (∫ s in Ioi (1 : ℝ), E s / s) + rtrace (A - B)

private theorem pairRejected : ¬ pairArena.{u}.Law negativeOne := by
  intro h
  let n := ULift.{u} Unit
  have hp : (1 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.one
  have hs (x : n → ℂ) : (1 : Matrix n n ℂ) *ᵥ x = 0 → (1 : Matrix n n ℂ) *ᵥ x = 0 := id
  have he := (integral_forwardProfile_eq_umegaki_of_support hp hp hs).2.2.trans
    (@h n _ _ 1 1 hp hp hs).2.2.symm
  change ((1 : Matrix n n ℂ) * (CFC.log 1 - cfc Real.log 1)).trace.re =
    ((1 : Matrix n n ℂ) * (CFC.log 1 - cfc (fun _ : ℝ => (-1 : ℝ)) 1)).trace.re at he
  simp [CFC.log, cfc_apply_one, Matrix.trace_one, n] at he

def pairFamily : Registration pairArena.{u}
    (type_of% @integral_forwardProfile_eq_umegaki_of_support.{u}) where
  actual := logActual
  bridge := Iff.rfl
  variation := ⟨@integral_forwardProfile_eq_umegaki_of_support, negativeOne, pairRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    pairArena.Law logActual negativeOne pairRejected
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    change Real.log 1 ≠ Real.log 2
    rw [Real.log_one]
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne

abbrev lossSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

def lossActual : Realization lossSignature :=
  realize lossSignature (fun _ _ x y => x - y) (fun e => nomatch e)

private def oneLoss : Realization lossSignature :=
  realize lossSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private theorem lossDependence : ObservationalDependence lossSignature lossActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrFun h 0
  change (0 : ℝ) - 0 = 1 - 0 at he
  norm_num at he

abbrev positiveArena : Arena where
  signature := lossSignature
  Law L := ∀ {n : Type u} {k : Type v} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (_ : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (_ : ∀ X, (T X).trace = X.trace) {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (_ : ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0)
    (_ : ∀ x, T B *ᵥ x = 0 → T A *ᵥ x = 0),
    IntegrableOn (helstromGapDensity T A B) (Ioi 0) ∧
    L.readout () () (A * (CFC.log A - CFC.log B)).trace.re
      (T A * (CFC.log (T A) - CFC.log (T B))).trace.re =
      ∫ s in Ioi (0 : ℝ), helstromGapDensity T A B s

private theorem positiveRejected : ¬ positiveArena.{u,v}.Law oneLoss := by
  intro h
  let n := ULift.{u} Unit
  let k := ULift.{v} Unit
  let e : k ≃ n := Equiv.ulift.trans Equiv.ulift.symm
  let T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ :=
    (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toLinearMap
  have hpos (X : Matrix n n ℂ) (hX : X.PosSemidef) : (T X).PosSemidef :=
    hX.submatrix e
  have htr (X : Matrix n n ℂ) : (T X).trace = X.trace :=
    _root_.D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction.trace_reindex e.symm X
  have hz : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have he := (@h n k _ _ _ _ T hpos htr 0 0 hz hz (fun _ => id) (fun _ => id)).2
  have hh := (relativeEntropyLoss_eq_integral_helstromGapDensity_of_support
    T hpos htr hz hz (fun _ => id) (fun _ => id)).2
  have hc := he.trans hh.symm
  change (1 : ℝ) = (0 * (CFC.log 0 - CFC.log 0) : Matrix n n ℂ).trace.re -
    (T 0 * (CFC.log (T 0) - CFC.log (T 0))).trace.re at hc
  simp at hc

def positiveFamily : Registration positiveArena.{u,v}
    (type_of% @relativeEntropyLoss_eq_integral_helstromGapDensity_of_support.{u,v}) where
  actual := lossActual
  bridge := Iff.rfl
  variation :=
    ⟨@relativeEntropyLoss_eq_integral_helstromGapDensity_of_support, oneLoss, positiveRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    positiveArena.Law lossActual oneLoss positiveRejected
  dependence := lossDependence

abbrev channelArena : Arena where
  signature := lossSignature
  Law L := ∀ {n : Type u} {k : Type v} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) (ρ σ : DensityState n) (_ : SupportContained ρ σ),
    let E := forwardProfile (density_posSemidef ρ).isHermitian (density_posSemidef σ).isHermitian
    let F := forwardProfile (density_posSemidef (Φ.mapState ρ)).isHermitian
      (density_posSemidef (Φ.mapState σ)).isHermitian
    IntegrableOn (fun s => (E s - F s) / s) (Ioi 0) ∧
    L.readout () () (finiteTraceLogRelativeEntropy ρ σ)
      (finiteTraceLogRelativeEntropy (Φ.mapState ρ) (Φ.mapState σ)) =
      ∫ s in Ioi (0 : ℝ), (E s - F s) / s

private theorem channelRejected : ¬ channelArena.{u,v}.Law oneLoss := by
  intro h
  let n := ULift.{u} Unit
  let k := ULift.{v} Unit
  let K : Unit → Matrix k n ℂ := fun _ => fun _ _ => 1
  obtain ⟨Φ, _⟩ :=
    _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.finite_kraus_quantum_channel K (by
      rw [Finset.univ_unique, Finset.sum_singleton]
      ext i j
      have hij : i = j := Subsingleton.elim _ _
      subst j
      rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
      rw [Matrix.one_apply_eq]
      change star (1 : ℂ) * 1 = 1
      simp)
  let ρ : DensityState n := ⟨1, zero_le_one, by
    change Matrix.trace (1 : Matrix n n ℂ) = 1
    simp [Matrix.trace_one, n]⟩
  have hs := supportContained_refl ρ
  have he := (@h n k _ _ _ _ Φ ρ ρ hs).2
  have hh := (integral_forwardProfile_loss_channel Φ ρ ρ hs).2
  have hc := he.trans hh.symm
  change (1 : ℝ) = finiteTraceLogRelativeEntropy ρ ρ -
    finiteTraceLogRelativeEntropy (Φ.mapState ρ) (Φ.mapState ρ) at hc
  simp at hc

def channelFamily : Registration channelArena.{u,v}
    (type_of% @integral_forwardProfile_loss_channel.{u,v}) where
  actual := lossActual
  bridge := Iff.rfl
  variation := ⟨@integral_forwardProfile_loss_channel, oneLoss, channelRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    channelArena.Law lossActual oneLoss channelRejected
  dependence := lossDependence

set_option linter.style.longLine false in
def pairAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integral_forwardProfile_eq_umegaki_of_support.{u}) (Realization logSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported.integral_forwardProfile_eq_umegaki_of_support.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize logSignature (fun _ _ => Real.log) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def positiveAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@relativeEntropyLoss_eq_integral_helstromGapDensity_of_support.{u,v}) (Realization lossSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported.relativeEntropyLoss_eq_integral_helstromGapDensity_of_support.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported.positiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨positiveArena⟩
  objectArena := .source ⟨positiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source positiveArena ⟨positiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lossSignature (fun _ _ x y => x - y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "fn", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def channelAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integral_forwardProfile_loss_channel.{u,v}) (Realization lossSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported.integral_forwardProfile_loss_channel.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported.channelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨channelArena⟩
  objectArena := .source ⟨channelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source channelArena ⟨channelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lossSignature (fun _ _ x y => x - y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
