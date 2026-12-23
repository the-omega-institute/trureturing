import D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audits of threshold fills and attainable moment intervals. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.JointCappedCompactDual
open _root_.CostTransport.JointCappedMeasureCutoff
open _root_.CostTransport.JointCappedTwoAtom
open _root_.CostTransport.JointCappedPlateauMoments
open LeanInformationAudit MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

noncomputable section

universe u

private theorem sample_mass : (↑(endpointMeasure 2 1) : Measure ℝ).real univ = 3 := by
  rw [mass_real, endpoint_mass (by norm_num) (by norm_num)]
  norm_num

namespace Fill

private abbrev FillSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization FillSignature :=
  realize FillSignature (fun _ _ x y => x < y) (fun e => nomatch e)

private def rejected : Realization FillSignature :=
  realize FillSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence FillSignature actual := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have h' : (0 : ℝ) < 1 ↔ (1 : ℝ) < 1 := Iff.of_eq (congrFun h 1)
  exact (lt_irrefl 1) (h'.mp zero_lt_one)

private theorem split_atom_needed (s : Set (ULift.{u} Unit)) (q : ℝ) {θ : ℝ≥0∞}
    (hθ : θ ≤ 1) (hs : s = univ ∨ (s = ∅ ∧ q ≠ 0)) :
    let C := Measure.dirac (ULift.up ())
    let R := C.restrict s + θ • C.restrict {x | (fun _ : ULift.{u} Unit => (0 : ℝ)) x = q}
    R.real univ ≠ 1 / 2 := by
  intro C R
  dsimp only [R]
  intro hm
  rcases hs with rfl | ⟨rfl, hq⟩
  · let P := C.restrict {x | (fun _ : ULift.{u} Unit => (0 : ℝ)) x = q}
    have : IsFiniteMeasure (θ • P) := Measure.smul_finite _
      (ne_top_of_le_ne_top (by simp) hθ)
    change (C.restrict univ + θ • P).real univ = 1 / 2 at hm
    rw [Measure.restrict_univ, measureReal_add_apply] at hm
    · have hC : C.real univ = 1 := by simp [C, Measure.real_def]
      linarith [measureReal_nonneg (μ := θ • P) (s := univ)]
  · simp [Ne.symm hq] at hm

end Fill

namespace UpperFill

open Fill

private abbrev arena : Arena where
  signature := FillSignature
  Law O := ∀ {X : Type u} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (_ : Measurable f)
    (_ : Integrable f C) {m : ℝ} (_ : 0 < m) (_ : m < C.real univ),
    ∃ q : ℝ, ∃ θ : ℝ≥0∞, θ ≤ 1 ∧
      let R := C.restrict {x | O.readout () () q (f x)} +
        θ • C.restrict {x | f x = q}
      R ≤ C ∧ R.real univ = m ∧
        ∀ N : Measure X, N ≤ C → N.real univ = m →
          (∫ x, f x ∂N) ≤ ∫ x, f x ∂R

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let C : Measure (ULift.{u} Unit) := Measure.dirac (ULift.up ())
  obtain ⟨q, θ, hθ, _, hm, _⟩ := law C (f := fun _ => 0)
    measurable_const (integrable_const 0) (m := 1 / 2) (by norm_num)
    (by norm_num [C, Measure.real_def])
  refine split_atom_needed _ q hθ ?_ hm
  change {x : ULift.{u} Unit | q ≤ 0} = univ ∨
    ({x : ULift.{u} Unit | q ≤ 0} = ∅ ∧ q ≠ 0)
  by_cases hq : q ≤ 0
  · left
    simp [hq]
  · right
    refine ⟨by simp [hq], ?_⟩
    rintro rfl
    exact hq le_rfl

def family : Registration arena.{u} (type_of% @exists_greatest_upper_fill.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_greatest_upper_fill.{u}, rejected, rejected_law.{u}⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law.{u}
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_greatest_upper_fill.{u}) (Realization FillSignature) Unit Unit where
  unitName := `CostTransport.JointCappedPlateauMoments.exists_greatest_upper_fill.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments.UpperFill.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FillSignature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "value", "fn", "arg", "arg", "arg", "body",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UpperFill


namespace LowerFill

open Fill

private abbrev arena : Arena where
  signature := FillSignature
  Law O := ∀ {X : Type u} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (_ : Measurable f)
    (_ : Integrable f C) {m : ℝ} (_ : 0 < m) (_ : m < C.real univ),
    ∃ q : ℝ, ∃ θ : ℝ≥0∞, θ ≤ 1 ∧
      let R := C.restrict {x | O.readout () () (f x) q} +
        θ • C.restrict {x | f x = q}
      R ≤ C ∧ R.real univ = m ∧
        ∀ N : Measure X, N ≤ C → N.real univ = m →
          (∫ x, f x ∂R) ≤ ∫ x, f x ∂N

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let C : Measure (ULift.{u} Unit) := Measure.dirac (ULift.up ())
  obtain ⟨q, θ, hθ, _, hm, _⟩ := law C (f := fun _ => 0)
    measurable_const (integrable_const 0) (m := 1 / 2) (by norm_num)
    (by norm_num [C, Measure.real_def])
  refine split_atom_needed _ q hθ ?_ hm
  change {x : ULift.{u} Unit | 0 ≤ q} = univ ∨
    ({x : ULift.{u} Unit | 0 ≤ q} = ∅ ∧ q ≠ 0)
  by_cases hq : 0 ≤ q
  · left
    simp [hq]
  · right
    refine ⟨by simp [hq], ?_⟩
    rintro rfl
    exact hq le_rfl

def family : Registration arena.{u} (type_of% @exists_least_lower_fill.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_least_lower_fill.{u}, rejected, rejected_law.{u}⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law.{u}
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_least_lower_fill.{u}) (Realization FillSignature) Unit Unit where
  unitName := `CostTransport.JointCappedPlateauMoments.exists_least_lower_fill.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments.LowerFill.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FillSignature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "value", "fn", "arg", "arg", "arg", "body",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowerFill

namespace IntervalReadout

private abbrev IntervalSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Set ℝ)

private def actual : Realization IntervalSignature :=
  realize IntervalSignature (fun _ _ lo hi => Icc lo hi) (fun e => nomatch e)

private def rejected : Realization IntervalSignature :=
  realize IntervalSignature (fun _ _ lo hi => Ioo lo hi) (fun e => nomatch e)

private theorem dependence : ObservationalDependence IntervalSignature actual := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have hz : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have heq : Icc (0 : ℝ) 1 = Icc 1 1 := congrFun h 1
  rw [heq] at hz
  norm_num at hz

end IntervalReadout

namespace AttainableInterval

open IntervalReadout

private abbrev arena : Arena where
  signature := IntervalSignature
  Law O := ∀ {X : Type u} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (_ : Measurable f)
    (_ : Integrable f C) {m : ℝ} (_ : 0 ≤ m) (_ : m ≤ C.real univ),
    ∃ lo hi : ℝ, lo ≤ hi ∧ AttainableIntegral C f m = O.readout () () lo hi

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let C : Measure (ULift.{u} Unit) := 0
  obtain ⟨lo, hi, _, heq⟩ := law C (f := fun _ => 0) measurable_const (integrable_const 0)
    (m := 0) le_rfl (by simp [C])
  change AttainableIntegral C (fun _ => 0) 0 = Ioo lo hi at heq
  have hzero : (0 : ℝ) ∈ AttainableIntegral C (fun _ => 0) 0 :=
    ⟨0, C.zero_le, by simp, by simp⟩
  rw [heq] at hzero
  have hmid : lo / 2 ∈ Ioo lo hi := ⟨by linarith [hzero.1], by linarith [hzero.1, hzero.2]⟩
  rw [← heq] at hmid
  obtain ⟨_, _, _, h⟩ := hmid
  simp only [integral_zero] at h
  linarith [hzero.1]

def family : Registration arena.{u} (type_of% @exists_attainable_integral_Icc.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_attainable_integral_Icc.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_attainable_integral_Icc.{u}) (Realization IntervalSignature) Unit Unit where
  unitName := `CostTransport.JointCappedPlateauMoments.exists_attainable_integral_Icc.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments.AttainableInterval.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize IntervalSignature (fun _ _ lo hi => Icc lo hi) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AttainableInterval

namespace CutoffIntersection

open IntervalReadout

private abbrev arena : Arena where
  signature := IntervalSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : 0 < B) (_ : 0 < τ)
    (_ : (C : Measure ℝ).real {x | τ < (F top - b * top) - (F x - b * x)} ≤ B)
    (_ : B ≤ (C : Measure ℝ).real {x | τ ≤ (F top - b * top) - (F x - b * x)}),
    let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
    let T := {x ∈ K | d x = 0}
    let Cs := (C : Measure ℝ).restrict {x | τ < d x}
    let Cp := (C : Measure ℝ).restrict {x | d x = τ}
    let r := B - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} v ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ momentDefect p n = 0 ∧
        readoutDifference F p n = v) ↔
        (O.readout () () (B * l) (B * u) ∩ Icc (s + lo) (s + hi)).Nonempty)

set_option maxHeartbeats 1000000 in
private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let K := Icc (0 : ℝ) 1
  let C := endpointMeasure 2 1
  let F := fun x : ℝ => 1 - 2 * |x - 1 / 2|
  let d := fun x : ℝ => F (1 / 2) - F x
  have hK : IsCompact K := isCompact_Icc
  have hF : Continuous F := continuous_const.sub
    (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const)))
  have htopK : (1 / 2 : ℝ) ∈ K := by norm_num [K]
  have htop : IsMaxOn (fun x : ℝ => F x - 0 * x) K (1 / 2) := by
    intro x _
    change F x - 0 * x ≤ F (1 / 2) - 0 * (1 / 2)
    norm_num [F]
  have hd : ∀ᵐ x ∂(C : Measure ℝ), d x = 1 := by
    have hs := endpoint_supported (K := ({0} ∪ {1} : Set ℝ)) (by simp) (by simp) 2 1
    filter_upwards [hs] with x hx
    simp only [mem_union, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [d, F]
  have hstrict : (C : Measure ℝ).real {x | 1 < d x} ≤ 1 := by
    have ha : ∀ᵐ x ∂(C : Measure ℝ), ¬ 1 < d x := hd.mono fun _ hx => by simp [hx]
    have hzero : (C : Measure ℝ) {x | 1 < d x} = 0 := by
      simpa only [not_not] using ae_iff.mp ha
    simp [Measure.real_def, hzero]
  have hclosed : 1 ≤ (C : Measure ℝ).real {x | 1 ≤ d x} := by
    have heq : (C : Measure ℝ).restrict {x | 1 ≤ d x} = (C : Measure ℝ) :=
      Measure.restrict_eq_self_of_ae_mem (hd.mono fun _ hx => by simp [hx])
    change 1 ≤ (C : Measure ℝ).real {x | 1 ≤ d x}
    rw [Measure.real_def, ← univ_inter {x | 1 ≤ d x},
      ← Measure.restrict_apply MeasurableSet.univ, heq, ← Measure.real_def]
    rw [show (C : Measure ℝ).real univ = 3 from sample_mass]
    norm_num
  obtain ⟨l, u, lo, hi, hl, hu, _, _, _, hiff⟩ :=
    law hK hF.continuousOn (endpoint_supported (K := K) (by norm_num [K]) (by norm_num [K]) 2 1)
      (B := 1) (b := 0) (τ := 1) htopK htop (by norm_num) (by norm_num)
      (by simpa only [zero_mul, sub_zero, d] using hstrict)
      (by simpa only [zero_mul, sub_zero, d] using hclosed)
  have hFtop : F (1 / 2) = 1 := by norm_num [F]
  have honly {x : ℝ} (hx : x ∈ {x ∈ K | d x = 0}) : x = 1 / 2 := by
    have hz : F (1 / 2) - F x = 0 := hx.2
    rw [hFtop] at hz
    have ha : |x - (1 / 2 : ℝ)| = 0 := by
      dsimp [F] at hz
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp ha)
  have hl' : l = 1 / 2 := honly (by simpa only [zero_mul, sub_zero, d] using hl.1)
  have hu' : u = 1 / 2 := honly (by simpa only [zero_mul, sub_zero, d] using hu.1)
  have hv : (1 : ℝ) * 1 + ∫ x, max (d x - 1) 0 ∂(C : Measure ℝ) = 1 := by
    have h : ∀ᵐ x ∂(C : Measure ℝ), max (d x - 1) 0 = 0 :=
      hd.mono fun _ hx => by rw [hx, sub_self, max_self]
    rw [integral_congr_ae h, integral_zero, add_zero, one_mul]
  obtain ⟨hf, _, _, hmoment, hvalue⟩ :=
    realizes_feasible_mean F (B := 1) (m := 1) (c₀ := 2) (c₁ := 1) (q := 1 / 2)
      (by norm_num) le_rfl (by norm_num [feasibleMeans])
  have hvalue' : readoutDifference F (atom 1 (1 / 2))
      (endpointMeasure (1 * (1 - 1 / 2)) (1 * (1 / 2))) = 1 := by
    have hF0 : F 0 = 0 := by norm_num [F, abs_of_nonpos]
    have hF1 : F 1 = 0 := by norm_num [F, abs_of_nonneg]
    rw [chordGap, hFtop, hF0, hF1] at hvalue
    norm_num at hvalue ⊢
    exact hvalue
  obtain ⟨z, hz, _⟩ := hiff.mp
    ⟨_, _, hf, hmoment, by simpa only [zero_mul, sub_zero, d] using hvalue'.trans hv.symm⟩
  change z ∈ Ioo (1 * l) (1 * u) at hz
  rw [hl', hu'] at hz
  exact (lt_irrefl _) (hz.1.trans hz.2)

def family : Registration arena (type_of% @positive_cutoff_moment_intersection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_cutoff_moment_intersection, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_cutoff_moment_intersection) (Realization IntervalSignature) Unit Unit where
  unitName := `CostTransport.JointCappedPlateauMoments.positive_cutoff_moment_intersection.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments.CutoffIntersection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize IntervalSignature (fun _ _ lo hi => Icc lo hi) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CutoffIntersection

namespace FixedMassIntersection

open IntervalReadout

private abbrev arena : Arena where
  signature := IntervalSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m b top τ : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : 0 ≤ m) (_ : m ≤ B) (_ : 0 ≤ τ) (_ : τ = 0 ∨ m = B)
    (_ : (C : Measure ℝ).real {x | τ < (F top - b * top) - (F x - b * x)} ≤ m)
    (_ : m ≤ (C : Measure ℝ).real {x | τ ≤ (F top - b * top) - (F x - b * x)}),
    let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
    let T := {x ∈ K | d x = 0}
    let Cs := (C : Measure ℝ).restrict {x | τ < d x}
    let Cp := (C : Measure ℝ).restrict {x | d x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} v ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ (p.mass : ℝ) = m ∧
        momentDefect p n = 0 ∧ readoutDifference F p n = v) ↔
        (O.readout () () (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let K : Set ℝ := {0}
  have htop : IsMaxOn (fun x : ℝ => (0 : ℝ) - 0 * x) K 0 := by
    intro x _
    simp
  obtain ⟨l, u, lo, hi, _, _, _, _, _, hiff⟩ :=
    law (C := 0) (B := 0) (m := 0) (b := 0) (τ := 0)
      isCompact_singleton continuousOn_const (by simp) (mem_singleton _) htop
      le_rfl le_rfl le_rfl (Or.inl rfl) (by simp) (by simp)
  have feasible : Feasible K 0 (2 * 0) 0 0 := by
    simp [Feasible, FiniteMeasure.toMeasure_zero]
  obtain ⟨x, hx, _⟩ := hiff.mp ⟨0, 0, feasible, by simp, by simp [momentDefect],
    by simp [readoutDifference, FiniteMeasure.toMeasure_zero]⟩
  change x ∈ Ioo (0 * l) (0 * u) at hx
  simp at hx

def family : Registration arena (type_of% @fixed_mass_moment_intersection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_mass_moment_intersection, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_mass_moment_intersection) (Realization IntervalSignature) Unit Unit where
  unitName := `CostTransport.JointCappedPlateauMoments.fixed_mass_moment_intersection.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments.FixedMassIntersection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize IntervalSignature (fun _ _ lo hi => Icc lo hi) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedMassIntersection

namespace FixedMassDefectInterval

open IntervalReadout

private abbrev arena : Arena where
  signature := IntervalSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m b top τ : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : m ≤ B) (_ : 0 ≤ τ) (_ : τ = 0 ∨ m = B)
    (_ : (C : Measure ℝ).real {x | τ < (F top - b * top) - (F x - b * x)} ≤ m)
    (_ : m ≤ (C : Measure ℝ).real {x | τ ≤ (F top - b * top) - (F x - b * x)}),
    let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
    let T := {x ∈ K | d x = 0}
    let Cs := (C : Measure ℝ).restrict {x | τ < d x}
    let Cp := (C : Measure ℝ).restrict {x | d x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} v ∧
      {z : ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ (p.mass : ℝ) = m ∧
        readoutDifference F p n - b * momentDefect p n = v ∧ momentDefect p n = z} =
        O.readout () () (m * l - (s + hi)) (m * u - (s + lo))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let K : Set ℝ := {0}
  have htop : IsMaxOn (fun x : ℝ => (0 : ℝ) - 0 * x) K 0 := by
    intro x _
    simp
  obtain ⟨l, u, lo, hi, _, _, hlohi, hfill, _, hdefect⟩ :=
    law (C := 0) (B := 0) (m := 0) (b := 0) (τ := 0)
      isCompact_singleton continuousOn_const (by simp) (mem_singleton _) htop
      le_rfl le_rfl (Or.inl rfl) (by simp) (by simp)
  have hfill' : AttainableIntegral (0 : Measure ℝ) (fun x => x) 0 = Icc lo hi := by
    simpa [FiniteMeasure.toMeasure_zero] using hfill
  have endpoint_zero (z : ℝ) (hz : z ∈ Icc lo hi) : z = 0 := by
    rw [← hfill'] at hz
    obtain ⟨N, hN, _, hz⟩ := hz
    have hN₀ : N = 0 := le_antisymm hN bot_le
    simpa [hN₀] using hz.symm
  have hlo := endpoint_zero lo ⟨le_rfl, hlohi⟩
  have hhi := endpoint_zero hi ⟨hlohi, le_rfl⟩
  have feasible : Feasible K 0 (2 * 0) 0 0 := by
    simp [Feasible, FiniteMeasure.toMeasure_zero]
  have hzero : (0 : ℝ) ∈ {z : ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K 0 (2 * 0) p n ∧
      (p.mass : ℝ) = 0 ∧
      readoutDifference (fun _ => 0) p n - 0 * momentDefect p n =
        0 * 0 + ∫ x, max (((0 : ℝ) - 0 * 0) - (0 - 0 * x) - 0) 0 ∂((0 : FiniteMeasure ℝ) : Measure ℝ) ∧
      momentDefect p n = z} :=
    ⟨0, 0, feasible, by simp, by simp [readoutDifference, FiniteMeasure.toMeasure_zero],
      by simp [momentDefect]⟩
  rw [hdefect] at hzero
  simp [rejected, realize, hlo, hhi, FiniteMeasure.toMeasure_zero] at hzero

def family : Registration arena (type_of% @fixed_mass_defect_interval) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_mass_defect_interval, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_mass_defect_interval) (Realization IntervalSignature) Unit Unit where
  unitName := `CostTransport.JointCappedPlateauMoments.fixed_mass_defect_interval.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments.FixedMassDefectInterval.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize IntervalSignature (fun _ _ lo hi => Icc lo hi) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedMassDefectInterval

end
end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments
