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


private theorem secondAxis_norm : ‖secondAxis‖ = 1 := by
  norm_num [secondAxis, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

private theorem unit_axes_gram : ⟪firstAxis, secondAxis⟫_ℝ ^ 2 < 1 := by
  simpa only [firstAxis_norm, secondAxis_norm, one_pow, mul_one] using axes_gram

namespace OneBlock

abbrev signature : Signature where
  Params := Σ _ : Space, Space
  State _ := Orthogonal
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p R => ⟪p.1, R p.1⟫_ℝ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {a b : Space}, ‖a‖ = 1 → ‖b‖ = 1 →
    ⟪a, b⟫_ℝ ^ 2 < 1 → ∀ R : Orthogonal, determinant R = 1 →
    ((∃ T S U : Orthogonal, T ∈ axisCircle a ∧ S ∈ axisCircle b ∧ U ∈ axisCircle a ∧
      T * S * U = R) ↔ 2 * ⟪a, b⟫_ℝ ^ 2 - 1 ≤ O.readout () ⟨a, b⟩ R)

private theorem source_equivalence : (type_of% (@aba_iff)) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbound := (h firstAxis_norm secondAxis_norm unit_axes_gram halfturn
    halfturn_determinant).mp ⟨1, halfturn, 1, (axisCircle firstAxis).one_mem,
      ⟨halfturn_determinant, Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_span_singleton_self secondAxis)⟩,
      (axisCircle firstAxis).one_mem, by simp⟩
  change 2 * ⟪firstAxis, secondAxis⟫_ℝ ^ 2 - 1 ≤ -2 at hbound
  nlinarith [sq_nonneg ⟪firstAxis, secondAxis⟫_ℝ]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨firstAxis, secondAxis⟩, 1, halfturn, ?_⟩
  change ⟪firstAxis, (1 : Orthogonal) firstAxis⟫_ℝ ≠ ⟪firstAxis, halfturn firstAxis⟫_ℝ
  rw [halfturn_firstAxis, inner_neg_right]
  change ⟪firstAxis, firstAxis⟫_ℝ ≠ -⟪firstAxis, firstAxis⟫_ℝ
  rw [inner_self_eq_one_of_norm_eq_one firstAxis_norm]
  norm_num

def family : Registration arena (type_of% (@aba_iff)) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨aba_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@aba_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.OneBlock.__information_unit
  realizationName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.OneBlock.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p R => ⟪p.1, R p.1⟫_ℝ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.TwoAxisFiniteRotation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneBlock

namespace PaidWords

abbrev signature : Signature where
  Params := Σ _ : Space, Σ _ : Space, Orthogonal
  State _ := List (Bool × Orthogonal)
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Orthogonal
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ w => (w.map Prod.snd).prod) (fun e => nomatch e)

def rejectedAt (i : Bool) : Realization signature :=
  realize signature (fun j p w => if j = i then if i then p.2.2 else 1
    else (w.map Prod.snd).prod) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {a b : Space}, ‖a‖ = 1 → ‖b‖ = 1 →
    ⟪a, b⟫_ℝ ^ 2 < 1 → ∀ R : Orthogonal, determinant R = 1 →
    let n := ⌈Real.arccos ⟪a, R a⟫_ℝ / (2 * Real.arccos |⟪a, b⟫_ℝ|)⌉₊
    (∃ w : List (Bool × Orthogonal), IsLabeledAxisWord a b w ∧
      O.readout false ⟨a, b, R⟩ w = R ∧ w.countP Prod.fst = n ∧ w.length = 2 * n + 1) ∧
    ∀ w : List (Bool × Orthogonal), IsLabeledAxisWord a b w →
      O.readout true ⟨a, b, R⟩ w = R → n ≤ w.countP Prod.fst

private theorem source_equivalence : (type_of% (@second_axis_count)) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law (i : Bool) : ¬ arena.Law (rejectedAt i) := by
  intro h
  have htest := h firstAxis_norm secondAxis_norm unit_axes_gram halfturn halfturn_determinant
  cases i
  · obtain ⟨w, _, hw, _⟩ := htest.1
    exact halfturn_ne_one (by simpa [rejectedAt, realize] using hw.symm)
  · have hz := htest.2 [] (by simp [IsLabeledAxisWord]) (by simp [rejectedAt, realize])
    have hord : ⟪firstAxis, secondAxis⟫_ℝ = 0 := by
      norm_num [firstAxis, secondAxis, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
    have harg : 0 < Real.arccos ⟪firstAxis, halfturn firstAxis⟫_ℝ /
        (2 * Real.arccos |⟪firstAxis, secondAxis⟫_ℝ|) := by
      rw [halfturn_firstAxis, inner_neg_right, inner_self_eq_one_of_norm_eq_one firstAxis_norm,
        hord, abs_zero]
      exact div_pos (Real.arccos_pos.mpr (by norm_num))
        (mul_pos (by norm_num) (Real.arccos_pos.mpr (by norm_num)))
    exact (not_lt_of_ge (Nat.ceil_le.mp hz)) (by simpa using harg)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨firstAxis, secondAxis, 1⟩, [], [(true, halfturn)], ?_⟩
  change (1 : Orthogonal) ≠ halfturn * 1
  simpa using Ne.symm halfturn_ne_one

def family : Registration arena (type_of% (@second_axis_count)) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨second_axis_count, rejectedAt false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedAt i, ?_, rfl, rejected_law i⟩
      intro j hj
      funext p w
      change (w.map Prod.snd).prod = if j = i then (if i then p.2.2 else 1)
        else (w.map Prod.snd).prod
      rw [if_neg hj]
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@second_axis_count) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.PaidWords.__information_unit
  realizationName := `Reg.D5.S3.Geometry.TwoAxisFiniteRotation.PaidWords.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => (w.map Prod.snd).prod) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.TwoAxisFiniteRotation
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PaidWords

end Reg.D5.S3.Geometry.TwoAxisFiniteRotation
