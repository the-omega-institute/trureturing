import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => State) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ C => (C * C).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model :=
    (IsGreatest {q : ℝ | ∃ C : State, C.PosSemidef ∧ Flat C ∧ model.readout () () C = q} 21) ∧
      ∃ G : Matrix (Fin 4) (Fin 3 × Fin 3) ℝ,
        let C := Gᵀ * G
        C.PosSemidef ∧ Flat C ∧ (C * C).trace = 21 ∧ C.rank = 4 ∧
          G * Gᵀ = diagonal ![3,2,2,2]

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  obtain ⟨C, _, _, hq⟩ := h.1.1
  change (0 : ℝ) = 21 at hq
  norm_num at hq

private theorem identity_flat : Flat (1 : State) := by
  intro u v
  rw [Matrix.one_mulVec]
  simp only [dotProduct, productVector, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem identity_purity : ((1 : State) * 1).trace = 9 := by
  norm_num [Matrix.trace_one, Fintype.card_prod]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨C, hC, hflat, hq⟩ := sharp_flat_purity.1.1
  have uniform : (1 : State).PosSemidef ∧ Flat (1 : State) :=
    ⟨Matrix.PosSemidef.one, identity_flat⟩
  have endpoint : C.PosSemidef ∧ Flat C := ⟨hC, hflat⟩
  have distinct :
      ∃ A B : State, (A.PosSemidef ∧ Flat A) ∧ (B.PosSemidef ∧ Flat B) ∧
        (A * A).trace ≠ (B * B).trace := by
    refine ⟨1, C, uniform, endpoint, ?_⟩
    change (C * C).trace = 21 at hq
    rw [identity_purity, hq]
    norm_num
  obtain ⟨A, B, _, _, h⟩ := distinct
  exact ⟨(), A, B, h⟩

def source : Registration arena (type_of% @sharp_flat_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_flat_purity, rejected, rejects_zero⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_flat_purity) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity.sharp_flat_purity.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ C => (C * C).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
