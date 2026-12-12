import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance
  (SignedDisplacement covariance_projection_trace_le)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance

noncomputable section

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (X : Matrix ι ι ℝ) (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (_hW : Module.finrank ℝ W = 2) (b c : EuclideanSpace ℝ ι) (_hbW : b ∈ W) (_hcW : c ∈ W)
    (_hd0 : ∀ j, 0 ≤ d j) (_hd1 : ∀ j, d j ≤ 1) (_hb : ‖b‖ ≤ 1) (_hc : ‖c‖ ≤ 1),
    let D := (diagonal d).toEuclideanLin
    let u : ℝ := ∑ j, (1 - d j ^ 2)
    let S := (1 / 2 : ℝ) • (X + Xᵀ)
    let K := (1 / 2 : ℝ) • (X - Xᵀ)
    let C := Kᵀ * K + S * S + vecMulVec b.ofLp b.ofLp + vecMulVec c.ofLp c.ofLp
    let P : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
    u ≤ 1 →
    (∀ x : W, ‖x‖ = 1 → SignedDisplacement (D x) (X.toEuclideanLin x) b ⟪c, (x : EuclideanSpace ℝ ι)⟫_ℝ) →
    (∀ x : W, ‖x‖ = 1 → SignedDisplacement (D x) (Xᵀ.toEuclideanLin x) c ⟪b, (x : EuclideanSpace ℝ ι)⟫_ℝ) →
    R.readout () () (P * C).trace (2 + Real.sqrt u + u)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  classical
  let ι := ULift.{u} (Fin 2)
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := ⊤
  have hW : Module.finrank ℝ W = 2 := by
    simp [W, finrank_euclideanSpace, ι]
  have hzero (x : W) (hx : ‖x‖ = 1) : SignedDisplacement
      ((diagonal (fun _ : ι => (1 : ℝ))).toEuclideanLin x) 0 0 0 := by
    intro t _ht
    have hx' : ‖(x : EuclideanSpace ℝ ι)‖ = 1 := hx
    simpa [Matrix.diagonal_one, hx'] using (le_add_of_nonneg_right (sq_nonneg t) :
      (1 : ℝ) ≤ 1 + t ^ 2)
  exact h (ι := ι) (fun _ => 1) 0 W hW 0 0 (zero_mem W) (zero_mem W)
    (fun _ => zero_le_one) (fun _ => le_rfl) (by simp) (by simp) (by norm_num)
    (by simpa using hzero) (by simpa using hzero)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

private abbrev statement : Prop := type_of% @covariance_projection_trace_le.{u}

def source : Registration arena.{u} statement.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@covariance_projection_trace_le.{u}, rejected, rejected_law.{u}⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law.{u}
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covariance_projection_trace_le.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance.covariance_projection_trace_le.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance
