import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPositiveTime
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The support count and the mean in positive-time product transfer. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPositiveTime

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit Set MeasureTheory
open scoped BigOperators

universe u v i j

noncomputable section

private theorem dirac_openPos {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Subsingleton X] (x : X) : (Measure.dirac x).IsOpenPosMeasure := by
  constructor
  intro s hs hn
  obtain ⟨y, hy⟩ := hn
  rw [← Subsingleton.elim x y] at hy
  simp [Measure.dirac_apply_of_mem hy]

private abbrev supportParams := Σ J : Type j, Fintype J

private abbrev supportSignature : Signature.{j + 1,0,0,0,0} where
  Params := supportParams.{j}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def supportActual : Realization supportSignature.{j} :=
  realize supportSignature.{j} (fun _ _ n => n + 1) (fun e => nomatch e)

private def supportRejected : Realization supportSignature.{j} :=
  realize supportSignature.{j} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev supportArena : Arena where
  signature := supportSignature.{j}
  Law R := ∀
    {X : Type u} {Y : Type v} {I : Type i} {J : Type j} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [BorelSpace (X × Y)] [Fintype I] [Fintype J]
    {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    {o : ℝ → X × Y},
    (closure (o '' Ioi 0) = univ) →
    ∀ {f : X → I → ℝ} {g : Y → J → ℝ},
    Continuous f → Continuous g →
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ (Fintype.card I + 1) * (R.readout () ⟨J, inferInstance⟩ (Fintype.card J)) ∧
      Function.Injective t ∧ (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∑ a, w a • coordinates f g (o (t a))) =
        coordinates (fun _ : Unit => ∫ x, f x ∂μ) (fun _ : Unit => ∫ y, g y ∂ν) ((), ())

private theorem support_rejected_fails : ¬ supportArena.{u,v,i,j}.Law supportRejected.{j} := by
  intro h
  let x : ULift.{u} Unit := ⟨()⟩
  let y : ULift.{v} Unit := ⟨()⟩
  let : MeasurableSpace (ULift.{u} Unit) := borel _
  let : BorelSpace (ULift.{u} Unit) := ⟨rfl⟩
  let : MeasurableSpace (ULift.{v} Unit) := borel _
  let : BorelSpace (ULift.{v} Unit) := ⟨rfl⟩
  let := dirac_openPos x
  let := dirac_openPos y
  let o : ℝ → ULift.{u} Unit × ULift.{v} Unit := fun _ => (x, y)
  have ho : closure (o '' Ioi 0) = univ := by
    apply eq_univ_of_forall
    intro z
    exact subset_closure ⟨1, by norm_num, Subsingleton.elim _ _⟩
  obtain ⟨k, _, _, hk, hb, _⟩ :=
    h (I := ULift.{i} Unit) (J := ULift.{j} Unit)
      (μ := Measure.dirac x) (ν := Measure.dirac y) (o := o) ho
      (f := fun _ _ => 0) (g := fun _ _ => 0) continuous_const continuous_const
  change k ≤ _ * 0 at hb
  simp at hb
  omega

def supportFamily : Registration supportArena.{u,v,i,j}
    (type_of% @product_barycenter_positive_time_law.{u,v,i,j}) where
  actual := supportActual.{j}
  bridge := Iff.rfl
  variation := ⟨@product_barycenter_positive_time_law.{u,v,i,j}, supportRejected.{j},
    support_rejected_fails.{u,v,i,j}⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨supportRejected.{j}, ?_, ?_, support_rejected_fails.{u,v,i,j}⟩
      · intro other h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨ULift.{j} Unit, inferInstance⟩, 1, 2, ?_⟩
    change (2 : ℕ) ≠ 3
    decide

def supportAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_barycenter_positive_time_law.{u,v,i,j}) (Realization supportSignature.{j}) Unit Unit where
  unitName := Lean.Name.str ``product_barycenter_positive_time_law "__information_unit"
  realizationName := ``supportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨supportArena.{u,v,i,j}⟩
  objectArena := .source ⟨supportArena.{u,v,i,j}⟩
  catalog := .anonymous
  localNames := false
  realization := .source supportArena.{u,v,i,j} ⟨supportFamily.{u,v,i,j}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature.{j} (fun _ _ n => n + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPositiveTime
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev meanSignature : Signature.{j + 1,j,0,j,0} where
  Params := Type j
  State J := J → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ J := J → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def meanActual : Realization meanSignature.{j} :=
  realize meanSignature (fun _ _ u => u) (fun e => nomatch e)

private def meanRejected : Realization meanSignature.{j} :=
  realize meanSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev meanArena : Arena where
  signature := meanSignature.{j}
  Law R := ∀
    {X : Type u} {A : Type v} {J : Type j} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]
    [Fintype A] [Fintype J] {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {f : X → J → ℝ}, Continuous f → (∫ x, f x ∂μ) = 0 →
    ∀ (z : A → X) (w : A → ℝ), (∀ a, 0 ≤ w a) → (∑ a, w a = 1) →
    ∀ (l : ℝ), 1 < l → ∀ (u : J → ℝ), (∑ a, w a • f (z a)) = l • u →
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ Measure.IsOpenPosMeasure ν ∧
      (∫ x, f x ∂ν) = R.readout () J u

private theorem mean_rejected_fails : ¬ meanArena.{u,v,j}.Law meanRejected.{j} := by
  intro h
  let x : ULift.{u} Unit := ⟨()⟩
  let : MeasurableSpace (ULift.{u} Unit) := borel _
  let : BorelSpace (ULift.{u} Unit) := ⟨rfl⟩
  let := dirac_openPos x
  let f : ULift.{u} Unit → ULift.{j} Unit → ℝ := fun _ => 0
  obtain ⟨ν, _, _, he⟩ := h (A := ULift.{v} Unit) (μ := Measure.dirac x)
    (f := f) continuous_const (by simp [f]) (fun _ => x) (fun _ => 1)
    (by norm_num) (by simp) 2 (by norm_num) 0 (by simp [f])
  have hbad := congrFun he (⟨()⟩ : ULift.{j} Unit)
  change (∫ _x : ULift.{u} Unit, (0 : ULift.{j} Unit → ℝ) ∂ν) ⟨()⟩ = 1 at hbad
  simp at hbad

def meanFamily : Registration meanArena.{u,v,j}
    (type_of% @exists_full_support_of_stretched_finite_law.{u,v,j}) where
  actual := meanActual.{j}
  bridge := Iff.rfl
  variation := ⟨@exists_full_support_of_stretched_finite_law.{u,v,j}, meanRejected.{j},
    mean_rejected_fails.{u,v,j}⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨meanRejected.{j}, ?_, ?_, mean_rejected_fails.{u,v,j}⟩
      · intro other h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨ULift.{j} Unit, fun _ => 0, fun _ => 1, ?_⟩
    intro he
    have h := congrFun he (⟨()⟩ : ULift.{j} Unit)
    change (0 : ℝ) = 1 at h
    norm_num at h

def meanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_full_support_of_stretched_finite_law.{u,v,j})
    (Realization meanSignature.{j}) Unit Unit where
  unitName := Lean.Name.str ``exists_full_support_of_stretched_finite_law "__information_unit"
  realizationName := ``meanFamily
  realizationSource := none
  generated := false
  arena := .source ⟨meanArena.{u,v,j}⟩
  objectArena := .source ⟨meanArena.{u,v,j}⟩
  catalog := .anonymous
  localNames := false
  realization := .source meanArena.{u,v,j} ⟨meanFamily.{u,v,j}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanSignature.{j} (fun _ _ u => u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPositiveTime
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "arg", "arg"]
      stateBinder := 22
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPositiveTime
