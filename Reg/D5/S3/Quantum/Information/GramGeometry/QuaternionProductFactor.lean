import D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Quaternion

namespace Reg.D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor
open _root_.Reg.Support

noncomputable section

namespace Norm

private abbrev Params := Σ m _n : Fin 5, Fin m.val → ℝ

private abbrev signature : Signature :=
  SingleDependentReadout.signature Params
    (fun p => Fin p.2.1.val → ℝ) (fun _ => Fin 4 → ℝ)

private def readout (p : Params) (v : Fin p.2.1.val → ℝ) : Fin 4 → ℝ :=
  factor (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.1.isLt) *ᵥ productVector p.2.2 v

private def actual : Realization signature :=
  realize signature (fun _ => readout) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (m n : Fin 5) (u : Fin m.val → ℝ) (v : Fin n.val → ℝ),
    let w := model.readout () ⟨m,n,u⟩ v
    w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v)

private def oneCoordinate : Fin (1 : Fin 5).val → ℝ := fun _ => 1

private theorem norm_one : oneCoordinate ⬝ᵥ oneCoordinate = 1 := by
  norm_num [oneCoordinate, dotProduct, Fin.sum_univ_one]

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  have hn := h 1 1 oneCoordinate oneCoordinate
  change (0 : Fin 4 → ℝ) ⬝ᵥ 0 = _ at hn
  rw [zero_dotProduct, norm_one, mul_one] at hn
  exact zero_ne_one hn

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, 1, oneCoordinate⟩, 0, oneCoordinate, ?_⟩
  intro h
  change readout ⟨1, 1, oneCoordinate⟩ 0 =
    readout ⟨1, 1, oneCoordinate⟩ oneCoordinate at h
  have ha := factor_norm 1 1 oneCoordinate 0
  change (readout ⟨1, 1, oneCoordinate⟩ 0) ⬝ᵥ readout ⟨1, 1, oneCoordinate⟩ 0 = _ at ha
  have hb := factor_norm 1 1 oneCoordinate oneCoordinate
  change (readout ⟨1, 1, oneCoordinate⟩ oneCoordinate) ⬝ᵥ
    readout ⟨1, 1, oneCoordinate⟩ oneCoordinate = _ at hb
  rw [h, norm_one] at ha
  rw [norm_one, one_mul] at hb
  rw [hb, zero_dotProduct, one_mul] at ha
  exact one_ne_zero ha

def source : Registration arena (type_of% @factor_norm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@factor_norm, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@factor_norm) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor.factor_norm.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor.Norm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => readout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Norm

namespace RightSlice

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => Fin 4)
    (fun _ => Matrix (Fin 4) (Fin 4) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ => rightSlice) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ j : Fin 4, let A := model.readout () () j
    A * Aᵀ = 1

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0
  change (0 : Matrix (Fin 4) (Fin 4) ℝ) * 0ᵀ = 1 at h0
  simp at h0

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  change rightSlice 0 = rightSlice 1 at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [rightSlice, factor, QuaternionAlgebra.equivTuple_symm_apply,
    Pi.single_apply, Quaternion.re_mul] at h00

def source : Registration arena (type_of% @rightSlice_coisometry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rightSlice_coisometry, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rightSlice_coisometry) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor.rightSlice_coisometry.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor.RightSlice.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => rightSlice) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightSlice
end
end Reg.D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor
