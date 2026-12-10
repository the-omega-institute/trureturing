import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.TwoAxisFiniteRotation

/-! Exact finite-list observations and fixed-output moving-axis observations. -/

noncomputable section

open scoped InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.TwoAxisFiniteRotation

namespace Reg.D5.S3.Geometry.TwoAxisFiniteRotation

private def firstAxis : Space := WithLp.toLp 2 ![1, 0, 0]
private def secondAxis : Space := WithLp.toLp 2 ![0, 1, 0]

private theorem firstAxis_norm : ‖firstAxis‖ = 1 := by
  norm_num [firstAxis, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

private theorem axes_gram :
    ⟪firstAxis, secondAxis⟫_ℝ ^ 2 < ‖firstAxis‖ ^ 2 * ‖secondAxis‖ ^ 2 := by
  norm_num [firstAxis, secondAxis, PiLp.inner_apply, Fin.sum_univ_succ,
    RCLike.inner_apply, EuclideanSpace.norm_eq]

private def halfturn : Orthogonal := (ℝ ∙ secondAxis).reflection

private theorem halfturn_firstAxis : halfturn firstAxis = -firstAxis := by
  apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  norm_num [firstAxis, secondAxis, PiLp.inner_apply, Fin.sum_univ_succ,
    RCLike.inner_apply]

private theorem halfturn_ne_one : halfturn ≠ 1 := by
  intro heq
  have h := congrArg (fun R : Orthogonal => R firstAxis) heq
  change halfturn firstAxis = firstAxis at h
  rw [halfturn_firstAxis] at h
  have hc := congrArg (fun v : Space => v 0) h
  change (-1 : ℝ) = 1 at hc
  norm_num at hc

private theorem halfturn_determinant : determinant halfturn = 1 := by
  have h0 : secondAxis ≠ 0 := by
    intro h
    have hg := axes_gram
    simp [h] at hg
  have hline := finrank_span_singleton h0 (K := ℝ)
  have hd := (ℝ ∙ secondAxis).finrank_add_finrank_orthogonal
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  have hortho : Module.finrank ℝ (ℝ ∙ secondAxis)ᗮ = 2 := by omega
  change determinant (ℝ ∙ secondAxis).reflection = 1
  rw [determinant, Submodule.det_reflection, hortho]
  norm_num

namespace Words

abbrev signature : Signature where
  Params := Σ _ : Space, Σ _ : Space, Orthogonal
  State _ := List Orthogonal
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Orthogonal
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ l => l.prod) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ (a b : Space),
    ⟪a, b⟫_ℝ ^ 2 < ‖a‖ ^ 2 * ‖b‖ ^ 2 →
    ∀ (R : Orthogonal), determinant R = 1 →
      ∃ l : List Orthogonal, IsAxisWord a b l ∧ O.readout () ⟨a, b, R⟩ l = R

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨l, hl⟩ := h firstAxis secondAxis axes_gram halfturn halfturn_determinant
  exact halfturn_ne_one hl.2.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨firstAxis, secondAxis, 1⟩, [], [halfturn], ?_⟩
  change ([] : List Orthogonal).prod ≠ [halfturn].prod
  simpa using Ne.symm halfturn_ne_one

def family : Registration arena (type_of% (@two_axis_finite_word)) where
  actual := realize signature (fun _ _ l => l.prod) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨two_axis_finite_word, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_axis_finite_word) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Words.__information_unit
  realizationName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Words.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ l => l.prod) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.TwoAxisFiniteRotation
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Words

namespace Transport

universe u

abbrev Parameters :=
  Σ Y : Type u, Σ _ : (Space × Space) → Y, Σ _ : Space × Space, Σ _ : Space, Space

namespace Parameters
abbrev Y (q : Parameters.{u}) := q.1
abbrev F (q : Parameters.{u}) := q.2.1
abbrev p (q : Parameters.{u}) := q.2.2.1
abbrev a (q : Parameters.{u}) := q.2.2.2.1
abbrev b (q : Parameters.{u}) := q.2.2.2.2
end Parameters

abbrev signature : Signature where
  Params := Parameters.{u}
  State _ := Orthogonal
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.Y
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p R => p.F (rotatePair R p.p)) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => p.F (0, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law O := ∀ {Y : Type u} (F : (Space × Space) → Y) (p : Space × Space)
    (a b : Space),
    ⟪a, b⟫_ℝ ^ 2 < ‖a‖ ^ 2 * ‖b‖ ^ 2 →
    (∀ (Q : Orthogonal), determinant Q = 1 → ∀ (T : Orthogonal),
      (T ∈ axisCircle (Q a) ∨ T ∈ axisCircle (Q b)) →
      F (rotatePair T (rotatePair Q p)) = F (rotatePair Q p)) →
    ∀ (R : Orthogonal), determinant R = 1 →
      O.readout () ⟨Y, F, p, a, b⟩ R = F p

private def normParameters : Parameters.{u} :=
  ⟨ULift.{u} ℝ, fun p => ⟨‖p.1‖⟩, (firstAxis, 0), firstAxis, secondAxis⟩

private theorem norm_local :
    ∀ (Q : Orthogonal), determinant Q = 1 → ∀ (T : Orthogonal),
      (T ∈ axisCircle (Q normParameters.{u}.a) ∨
        T ∈ axisCircle (Q normParameters.{u}.b)) →
      normParameters.{u}.F (rotatePair T (rotatePair Q normParameters.{u}.p)) =
        normParameters.{u}.F (rotatePair Q normParameters.{u}.p) := by
  intro Q hQ T hT
  change (ULift.up ‖T (Q firstAxis)‖ : ULift.{u} ℝ) = ULift.up ‖Q firstAxis‖
  simp

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have heq := h (Y := normParameters.{u}.Y) normParameters.{u}.F normParameters.{u}.p
    normParameters.{u}.a normParameters.{u}.b axes_gram norm_local
    1 (by change LinearMap.det (1 : Space →ₗ[ℝ] Space) = 1; simp)
  have hnorm := congrArg ULift.down heq
  change ‖(0 : Space)‖ = ‖firstAxis‖ at hnorm
  exact (zero_ne_one : (0 : ℝ) ≠ 1)
    (by simpa only [norm_zero, firstAxis_norm] using hnorm)

private def coordinateParameters : Parameters.{u} :=
  ⟨ULift.{u} ℝ, fun p => ⟨p.1 0⟩, (firstAxis, 0), firstAxis, secondAxis⟩

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨coordinateParameters, 1, halfturn, ?_⟩
  intro heq
  have h := congrArg ULift.down heq
  change firstAxis 0 = (halfturn firstAxis) 0 at h
  rw [halfturn_firstAxis] at h
  change (1 : ℝ) = -1 at h
  norm_num at h

def family : Registration arena.{u} (type_of% (@moving_axis_invariance.{u})) where
  actual := realize signature.{u} (fun _ p R => p.F (rotatePair R p.p))
    (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@moving_axis_invariance.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@moving_axis_invariance.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Transport.__information_unit
  realizationName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Transport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p R => p.F (rotatePair R p.p))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.TwoAxisFiniteRotation
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transport

private theorem audit_one_determinant : determinant (1 : Orthogonal) = 1 := by
  change LinearMap.det (1 : Space →ₗ[ℝ] Space) = 1
  simp

namespace Determinant

abbrev signature : Signature where
  Params := Unit
  State _ := Orthogonal
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ P => determinant P) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ R P : Orthogonal, determinant (R * P) = determinant R * O.readout () () P

private def planeReflection : Orthogonal := (ℝ ∙ firstAxis)ᗮ.reflection

private theorem planeReflection_determinant : determinant planeReflection = -1 := by
  have haxis : firstAxis ≠ 0 := by
    intro h
    simpa [h] using firstAxis_norm
  rw [planeReflection, determinant, Submodule.det_reflection, (ℝ ∙ firstAxis).orthogonal_orthogonal,
    finrank_span_singleton haxis (K := ℝ)]
  norm_num

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hreflection := h 1 planeReflection
  change determinant (1 * planeReflection) = determinant 1 * 1 at hreflection
  rw [one_mul, planeReflection_determinant, audit_one_determinant, one_mul] at hreflection
  norm_num at hreflection

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, planeReflection, ?_⟩
  change determinant 1 ≠ determinant planeReflection
  rw [audit_one_determinant, planeReflection_determinant]
  norm_num

def family : Registration arena (type_of% (@determinant_mul)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨determinant_mul, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@determinant_mul) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Determinant.__information_unit
  realizationName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Determinant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => determinant P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.TwoAxisFiniteRotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Determinant

namespace Residual

abbrev signature : Signature where
  Params := Space
  State _ := Orthogonal
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Space
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ a P => P a) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -firstAxis) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {a : Space} {P R : Orthogonal}, determinant P = 1 → determinant R = 1 →
    O.readout () a P = R a → P⁻¹ * R ∈ axisCircle a

private theorem halfturn_moves_firstAxis : halfturn firstAxis ≠ firstAxis := by
  intro heq
  rw [halfturn_firstAxis] at heq
  have h := congrArg (fun v : Space => v 0) heq
  change (-1 : ℝ) = 1 at h
  norm_num at h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hfix := @h firstAxis 1 halfturn audit_one_determinant halfturn_determinant
    halfturn_firstAxis.symm
  have hmem : halfturn ∈ axisCircle firstAxis := by
    simpa only [inv_one, one_mul] using hfix
  exact halfturn_moves_firstAxis hmem.2

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨firstAxis, halfturn, 1, ?_⟩
  exact halfturn_moves_firstAxis

def family : Registration arena (type_of% (@residual_mem)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@residual_mem, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@residual_mem) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Residual.__information_unit
  realizationName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.Residual.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a P => P a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.TwoAxisFiniteRotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Residual

end Reg.D5.S3.Geometry.TwoAxisFiniteRotation
