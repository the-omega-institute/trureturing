import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthTail
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Reg.Support.SingleDependentReadout

/-! Source registrations for the closed event and the permutation integral. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Topology.Measures.SphericalFourthTail

noncomputable section

namespace PairEventMeasurability

abbrev Parameters := Σ d : ℕ, Fin d

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun _ => ℝ) (fun p => Set (Fin p.1 → ℝ))

def actual : Realization signature :=
  realize signature (fun _ p t => {x | t ≤ (x p.2) ^ 2}) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (i : Fin d) (t : ℝ), MeasurableSet (R.readout () ⟨d, i⟩ t)

open Cardinal in
private theorem exists_nonBorel : ∃ s : Set ℝ, ¬ MeasurableSet s := by
  by_contra! hall
  have hgen : #(range (Iio : ℝ → Set ℝ)) ≤ 𝔠 :=
    mk_range_le.trans mk_real.le
  have hbound := MeasurableSpace.cardinal_measurableSet_le_continuum hgen
  rw [← borel_eq_generateFrom_Iio] at hbound
  have hinj : Function.Injective (fun s : Set ℝ => (⟨s, hall s⟩ : {s | MeasurableSet s})) :=
    fun _ _ h => congrArg Subtype.val h
  have hpower := (mk_le_of_injective hinj).trans hbound
  rw [mk_set, mk_real] at hpower
  exact (not_le_of_gt (cantor 𝔠)) hpower

def rejected : Realization signature :=
  realize signature (fun _ p _ => (fun x : Fin p.1 → ℝ => x p.2) ⁻¹' exists_nonBorel.choose)
    (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hbad := h (0 : Fin 1) 1
  change MeasurableSet ((fun x : Fin 1 → ℝ => x 0) ⁻¹' exists_nonBorel.choose) at hbad
  have hdiag : Measurable (fun z : ℝ => fun _ : Fin 1 => z) := by fun_prop
  exact exists_nonBorel.choose_spec (hdiag hbad)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  cases role
  intro h
  have hzero : (fun _ : Fin 1 => (0 : ℝ)) ∈ actual.readout () ⟨1, 0⟩ 0 :=
    by change (0 : ℝ) ≤ (0 : ℝ) ^ 2; norm_num
  rw [h] at hzero
  change (1 : ℝ) ≤ (0 : ℝ) ^ 2 at hzero
  norm_num at hzero

def family : Registration arena (type_of% @measurable_event) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@measurable_event, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@measurable_event) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.measurable_event "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairEventMeasurability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => {x | t ≤ (x p.2) ^ 2})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairEventMeasurability

namespace PairPermutationIntegral

abbrev Parameters := Σ d : ℕ, Σ _ : Measure (Fin d → ℝ), Equiv.Perm (Fin d)

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun p => (Fin p.1 → ℝ) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p f => ∫ x, f (fun i => x (p.2.2 i)) ∂p.2.1)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {μ : Measure (Fin d → ℝ)}, SphereLaw μ →
    ∀ (σ : Equiv.Perm (Fin d)) {f : (Fin d → ℝ) → ℝ}, Measurable f →
      R.readout () ⟨d, μ, σ⟩ f = ∫ x, f x ∂μ

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let y : Fin 1 → ℝ := fun _ => 1
  have hy : simplex y := ⟨fun _ => zero_le_one, by simp [y]⟩
  have hbad := h (orbit_root_count hy 1).1 (Equiv.refl _) (f := fun _ => 0) measurable_const
  change (1 : ℝ) = ∫ _ : Fin 1 → ℝ, (0 : ℝ) ∂orbit (rootProfile y) at hbad
  simpa using hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let x : Fin 1 → ℝ := fun _ => 0
  refine ⟨⟨1, Measure.dirac x, Equiv.refl _⟩, fun _ => 0, fun _ => 1, ?_⟩
  cases role
  change (∫ _ : Fin 1 → ℝ, (0 : ℝ) ∂Measure.dirac x) ≠
    ∫ _ : Fin 1 → ℝ, (1 : ℝ) ∂Measure.dirac x
  simp

def family : Registration arena (type_of% @integral_perm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_perm, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integral_perm) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.integral_perm "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairPermutationIntegral.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f => ∫ x, f (fun i => x (p.2.2 i)) ∂p.2.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairPermutationIntegral

end

end Reg.D5.S3.Topology.Measures.SphericalFourthTail
