import LeanInformationAuditInterface.Contract.Registration
import D5.S3.HilbertOperators.DeletedRowReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Reg.Support.SingleDependentReadout

/-! Registration of the absolute real determinant of the residual derivative. -/

namespace Reg.D5.S3.HilbertOperators.DeletedRowReadout

open _root_.D5.S3.HilbertOperators.DeletedRowReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter ContinuousLinearMap InnerProductSpace
open scoped Topology

noncomputable section
universe u

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ →L[ℝ] ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ D => |LinearMap.det D.toLinearMap|) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law W := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z : ℂ} {A R : ℂ → E →L[ℂ] E} {u : ℂ → E} {v e : E}
    {a : ℂ → ℝ} {p : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ}
    (_hA : ∀ᶠ x in 𝓝 z, (A x).toLinearMap.IsSymmetric)
    (_hu : ∀ᶠ x in 𝓝 z, ‖u x‖ = 1) (_he : inner ℂ e v = 0)
    (_hAu : ∀ᶠ x in 𝓝 z, A x (u x) = (a x : ℂ) • u x)
    (_hAv : ∀ᶠ x in 𝓝 z, A x v = p x • e)
    (_hR : ∀ᶠ x in 𝓝 z, Function.LeftInverse (R x) (A x + rankOne ℂ (u x) (u x)))
    (_huz : u z = v) (_hne : e ≠ 0) (_hcu : ContinuousAt u z) (_hcR : ContinuousAt R z)
    (_hp : HasFDerivAt p D z)
    (_hRright : Function.RightInverse (R z) (A z + rankOne ℂ (u z) (u z)))
    (_hpos : ∀ w ≠ 0, 0 < (inner ℂ ((A z + rankOne ℂ (u z) (u z)) w) w).re),
    let G := (inner ℂ e (R z e)).re
    0 < G ∧ inner ℂ e (R z e) = (G : ℂ) ∧
      HasFDerivAt (fun x => inner ℂ e (u x)) (-G • D) z ∧
      |LinearMap.det (fderiv ℝ (fun x => inner ℂ e (u x)) z).toLinearMap| =
        G ^ 2 * W.readout () () D

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I := ULift.{u} (Fin 2)
  let first : I := ⟨0⟩
  let second : I := ⟨1⟩
  let E := EuclideanSpace ℂ I
  let v : E := EuclideanSpace.single first 1
  let e : E := EuclideanSpace.single second 1
  let P := rankOne ℂ v v
  let A : E →L[ℂ] E := 1 - P
  let R : E →L[ℂ] E := 1
  have hindices : first ≠ second := by decide
  have hv : ‖v‖ = 1 := by
    change ‖PiLp.single (β := fun _ : I => ℂ) 2 first 1‖ = 1
    rw [PiLp.norm_single, norm_one]
  have he : inner ℂ e v = 0 := by
    change inner ℂ (EuclideanSpace.single second 1) (EuclideanSpace.single first 1) = 0
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single, hindices.symm]
  have hne : e ≠ 0 := by
    intro hzero
    have h := congrArg (fun x : E => x second) hzero
    simp [e, EuclideanSpace.single] at h
  have hP : P.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (rankOne ℂ v v x) y = inner ℂ x (rankOne ℂ v v y)
    rw [rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm, mul_comm]
  have hId : (1 : E →L[ℂ] E).toLinearMap.IsSymmetric := fun _ _ => rfl
  have hA : A.toLinearMap.IsSymmetric := hId.sub hP
  have hAv : A v = 0 := by
    have hvv : inner ℂ v v = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
    change v - rankOne ℂ v v v = 0
    simp only [rankOne_apply, hvv, one_smul, sub_self]
  have hB : A + P = 1 := sub_add_cancel _ _
  have hpos : ∀ w ≠ 0, 0 < (inner ℂ ((A + P) w) w).re := by
    intro w hw
    rw [hB]
    change 0 < (inner ℂ w w).re
    have h := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) w] at h
    exact h
  have hleft : Function.LeftInverse R (A + P : E →L[ℂ] E) := by rw [hB]; intro x; rfl
  have hright : Function.RightInverse R (A + P : E →L[ℂ] E) := by rw [hB]; intro x; rfl
  obtain ⟨hG, _, hf, hb⟩ := h (E := E) (z := 0) (A := fun _ => A) (R := fun _ => R)
    (u := fun _ => v) (v := v) (e := e) (a := fun _ => 0) (p := fun _ => 0) (D := 0)
    (Eventually.of_forall fun _ => hA) (Eventually.of_forall fun _ => hv) he
    (Eventually.of_forall fun _ => by simpa using hAv)
    (Eventually.of_forall fun _ => by simpa using hAv)
    (Eventually.of_forall fun _ => hleft) rfl hne continuousAt_const continuousAt_const
    (hasFDerivAt_const _ _) hright hpos
  have hzero : fderiv ℝ (fun _ : ℂ => inner ℂ e v) 0 = 0 :=
    by simpa only [smul_zero] using hf.fderiv
  have heq : (0 : ℝ) = (inner ℂ e (R e)).re ^ 2 := by
    simpa [hzero, LinearMap.det_zero, Complex.finrank_real_complex, rejected, realize] using hb
  exact (ne_of_gt (sq_pos_of_pos hG)) heq.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change |LinearMap.det (0 : ℂ →ₗ[ℝ] ℂ)| ≠ |LinearMap.det (1 : ℂ →ₗ[ℝ] ℂ)|
  simp

def source_registration :
    Registration arena (type_of% @hasFDerivAt_readout_with_positive_det_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasFDerivAt_readout_with_positive_det_factor, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hasFDerivAt_readout_with_positive_det_factor) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.HilbertOperators.DeletedRowReadout.unit
  realizationName := `Reg.D5.S3.HilbertOperators.DeletedRowReadout.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.DeletedRowReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.HilbertOperators.DeletedRowReadout
