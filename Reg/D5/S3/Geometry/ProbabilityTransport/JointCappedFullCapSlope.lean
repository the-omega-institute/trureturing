import D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audits of the full-cap slope laws. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.JointCappedCompactDual
open _root_.CostTransport.JointCappedMeasureCutoff (supported_integrable)
open _root_.CostTransport.JointCappedTwoAtom
open _root_.CostTransport.JointCappedFullCapSlope
open LeanInformationAudit MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev RealReadout (P : Type) : Signature :=
  signature P (fun _ => ℝ) (fun _ => ℝ)

private def zeroReadout (P : Type) : Realization (RealReadout P) :=
  realize (RealReadout P) (fun _ _ _ => 0) (fun a => nomatch a)

private theorem sample_slope : sqrtSlope 3 1 = 1 := by
  unfold sqrtSlope
  rw [show ((3 : ℝ) + 1) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem sample_optimum : sqrtOptimum 3 1 = 1 := by
  unfold sqrtOptimum
  rw [show (1 : ℝ) * (3 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem sample_maximum : fixedSlopeMaximum Real.sqrt 3 1 5 1 = 1 := by
  simpa only [sample_slope, sample_optimum] using
    (sqrt_full_cap_optimum (A := 3) (E := 1) (B := 5)
      (by norm_num) (by norm_num) (by norm_num)).2.1

namespace FixedSlope

private abbrev Parameters := Σ _ : ℝ → ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ

private def actual : Realization (RealReadout Parameters) :=
  realize (RealReadout Parameters)
    (fun _ p b => fixedSlopeMaximum p.1 p.2.1 p.2.2.1 p.2.2.2 b) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RealReadout Parameters
  Law O := ∀ {F : ℝ → ℝ} (_ : ContinuousOn F (Icc 0 1))
    {A E B : ℝ} (_ : 0 < A) (_ : 0 < E) (_ : A + E ≤ B) (b : ℝ),
    IsGreatest (fixedSlopeValues F A E B b) (O.readout () ⟨F, A, E, B⟩ b)

private theorem rejected_law : ¬ arena.Law (zeroReadout Parameters) := by
  intro law
  have hbad : IsGreatest (fixedSlopeValues Real.sqrt 3 1 5 1) 0 :=
    law Real.continuous_sqrt.continuousOn (A := 3) (E := 1) (B := 5)
      (by norm_num) (by norm_num) (by norm_num) 1
  have h := full_cap_fixed_slope_max Real.continuous_sqrt.continuousOn
    (A := 3) (E := 1) (B := 5) (by norm_num) (by norm_num) (by norm_num) 1
  rw [sample_maximum] at h
  exact (by norm_num : (1 : ℝ) ≠ 0) (h.unique hbad)

private theorem dependence : ObservationalDependence (RealReadout Parameters) actual := by
  intro i
  refine ⟨⟨Real.sqrt, 3, 1, 5⟩, 0, 1, ?_⟩
  change fixedSlopeMaximum Real.sqrt 3 1 5 0 ≠ fixedSlopeMaximum Real.sqrt 3 1 5 1
  let p := atom 4 1
  let n := endpointMeasure 3 1
  have hp : Feasible (Icc 0 1) n (2 * 5) p n := by
    refine ⟨atom_supported (by norm_num) 4, le_rfl, NNReal.eq ?_, ?_⟩
    · dsimp only [p, n]
      rw [atom_mass (by norm_num), endpoint_mass (by norm_num) (by norm_num)]
      norm_num
    · dsimp only [p]
      rw [atom_mass (by norm_num)]
      norm_num
  have hn : (∫ t, Real.sqrt t ∂(n : Measure ℝ)) = 1 := by
    have hF : ContinuousOn Real.sqrt (Icc (0 : ℝ) 1) := Real.continuous_sqrt.continuousOn
    dsimp only [n]
    rw [endpointMeasure, FiniteMeasure.toMeasure_add,
      integral_add_measure
        (supported_integrable isCompact_Icc hF _ (atom_supported (by norm_num) 3))
        (supported_integrable isCompact_Icc hF _ (atom_supported (by norm_num) 1)),
      integral_atom _ (by norm_num), integral_atom _ (by norm_num)]
    norm_num
  have hpayoff : readoutDifference Real.sqrt p n - 0 * momentDefect p n = 3 := by
    rw [zero_mul, sub_zero, readoutDifference]
    dsimp only [p]
    rw [integral_atom _ (by norm_num), hn]
    norm_num
  have h := full_cap_fixed_slope_max Real.continuous_sqrt.continuousOn
    (A := 3) (E := 1) (B := 5) (by norm_num) (by norm_num) (by norm_num) 0
  have hlower : (3 : ℝ) ≤ fixedSlopeMaximum Real.sqrt 3 1 5 0 := h.2 ⟨p, n, hp, hpayoff⟩
  rw [sample_maximum]
  exact ne_of_gt (by linarith)

def family : Registration arena (type_of% @full_cap_fixed_slope_max) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@full_cap_fixed_slope_max, zeroReadout Parameters, rejected_law⟩
  sensitivity := sensitivity arena.Law actual (zeroReadout Parameters) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_cap_fixed_slope_max) (Realization (RealReadout Parameters)) Unit Unit where
  unitName := `CostTransport.JointCappedFullCapSlope.full_cap_fixed_slope_max.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope.FixedSlope.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout Parameters)
    (fun _ p b => fixedSlopeMaximum p.1 p.2.1 p.2.2.1 p.2.2.2 b) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedSlope

namespace Minimizer

private abbrev Parameters := Σ _ : ℝ → ℝ, ℝ

private def actual : Realization (RealReadout Parameters) :=
  realize (RealReadout Parameters) (fun _ p t => p.1 t - p.2 * t) (fun a => nomatch a)

private def rejected : Realization (RealReadout Parameters) :=
  realize (RealReadout Parameters) (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RealReadout Parameters
  Law O := ∀ {F : ℝ → ℝ} (_ : ContinuousOn F (Icc 0 1))
    (_ : ConcaveOn ℝ (Icc 0 1) F) {A E B b : ℝ}
    (_ : 0 < A) (_ : 0 < E) (_ : A + E ≤ B),
    let q := E / (A + E)
    IsMinOn (fixedSlopeMaximum F A E B) univ b ↔
      ∀ t ∈ Icc (0 : ℝ) 1, O.readout () ⟨F, b⟩ t ≤ F q - b * q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hConc : ConcaveOn ℝ (Icc 0 1) Real.sqrt :=
    Real.strictConcaveOn_sqrt.concaveOn.subset (fun _ ht => ht.1) (convex_Icc _ _)
  have hopt := sqrt_full_cap_optimum (A := 3) (E := 1) (B := 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hmin := (hopt.1 1).mpr sample_slope.symm
  have h := (law Real.continuous_sqrt.continuousOn hConc
    (A := 3) (E := 1) (B := 5) (b := 1) (by norm_num) (by norm_num) (by norm_num)).mp hmin
      0 (by norm_num)
  change (1 : ℝ) ≤ Real.sqrt (1 / (3 + 1)) - 1 * (1 / (3 + 1)) at h
  rw [show (1 : ℝ) / (3 + 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  norm_num at h

private theorem dependence : ObservationalDependence (RealReadout Parameters) actual := by
  intro i
  refine ⟨⟨Real.sqrt, 1⟩, 0, (1 / 4), ?_⟩
  change Real.sqrt 0 - 1 * 0 ≠ Real.sqrt (1 / 4) - 1 * (1 / 4)
  rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

def family : Registration arena (type_of% @full_cap_minimizer_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@full_cap_minimizer_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_cap_minimizer_iff) (Realization (RealReadout Parameters)) Unit Unit where
  unitName := `CostTransport.JointCappedFullCapSlope.full_cap_minimizer_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope.Minimizer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout Parameters)
    (fun _ p t => p.1 t - p.2 * t) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimizer

namespace Optimum

private def actual : Realization (RealReadout ℝ) :=
  realize (RealReadout ℝ) (fun _ A E => sqrtOptimum A E) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RealReadout ℝ
  Law O := ∀ {A E B : ℝ} (_ : 0 < A) (_ : 0 < E) (_ : A + E ≤ B),
    (∀ b : ℝ, IsMinOn (fixedSlopeMaximum Real.sqrt A E B) univ b ↔ b = sqrtSlope A E) ∧
      fixedSlopeMaximum Real.sqrt A E B (sqrtSlope A E) = O.readout () A E ∧
      IsGreatest (equalMomentValues Real.sqrt A E B) (sqrtOptimum A E)

private theorem rejected_law : ¬ arena.Law (zeroReadout ℝ) := by
  intro law
  have h := (law (A := 3) (E := 1) (B := 5) (by norm_num) (by norm_num) (by norm_num)).2.1
  change fixedSlopeMaximum Real.sqrt 3 1 5 (sqrtSlope 3 1) = 0 at h
  rw [sample_slope, sample_maximum] at h
  norm_num at h

private theorem dependence : ObservationalDependence (RealReadout ℝ) actual := by
  intro i
  refine ⟨3, 1, (1 / 5), ?_⟩
  change sqrtOptimum 3 1 ≠ sqrtOptimum 3 (1 / 5)
  rw [sample_optimum]
  unfold sqrtOptimum
  rw [show (1 / 5 : ℝ) * (3 + 1 / 5) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

def family : Registration arena (type_of% @sqrt_full_cap_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sqrt_full_cap_optimum, zeroReadout ℝ, rejected_law⟩
  sensitivity := sensitivity arena.Law actual (zeroReadout ℝ) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sqrt_full_cap_optimum) (Realization (RealReadout ℝ)) Unit Unit where
  unitName := `CostTransport.JointCappedFullCapSlope.sqrt_full_cap_optimum.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope.Optimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout ℝ) (fun _ A E => sqrtOptimum A E) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Optimum

namespace AttainingPair

private def actual : Realization (RealReadout Unit) :=
  realize (RealReadout Unit) (fun _ _ B => 2 * B) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RealReadout Unit
  Law O := ∀ {A E B : ℝ} (_ : 0 < A) (_ : 0 < E) (_ : A + E ≤ B),
    let q := E / (A + E)
    let p := atom (A + E) q
    let n := endpointMeasure A E
    Feasible (Icc 0 1) n (O.readout () () B) p n ∧
      (p.mass : ℝ) = A + E ∧ (n.mass : ℝ) = A + E ∧
      momentDefect p n = 0 ∧
      readoutDifference Real.sqrt p n = sqrtOptimum A E ∧
      readoutDifference Real.sqrt p n - sqrtSlope A E * momentDefect p n =
        fixedSlopeMaximum Real.sqrt A E B (sqrtSlope A E)

private theorem rejected_law : ¬ arena.Law (zeroReadout Unit) := by
  intro law
  have h := law (A := 3) (E := 1) (B := 5) (by norm_num) (by norm_num) (by norm_num)
  have hBudget := h.1.2.2.2
  change ((atom (3 + 1) (1 / (3 + 1))).mass : ℝ) ≤ 0 / 2 at hBudget
  rw [h.2.1] at hBudget
  norm_num at hBudget

private theorem dependence : ObservationalDependence (RealReadout Unit) actual := by
  intro i
  refine ⟨(), 4, 5, ?_⟩
  change (2 : ℝ) * 4 ≠ 2 * 5
  norm_num

def family : Registration arena (type_of% @sqrt_full_cap_attaining_pair) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sqrt_full_cap_attaining_pair, zeroReadout Unit, rejected_law⟩
  sensitivity := sensitivity arena.Law actual (zeroReadout Unit) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sqrt_full_cap_attaining_pair) (Realization (RealReadout Unit)) Unit Unit where
  unitName := `CostTransport.JointCappedFullCapSlope.sqrt_full_cap_attaining_pair.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope.AttainingPair.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout Unit) (fun _ _ B => 2 * B) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AttainingPair

namespace AttainedLimits

private def actual : Realization (RealReadout (ℝ → ℝ)) :=
  realize (RealReadout (ℝ → ℝ)) (fun _ b E => Real.sqrt E * b E) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RealReadout (ℝ → ℝ)
  Law O := ∀ {A : ℝ} (_ : 0 < A) (B b : ℝ → ℝ)
    (_ : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), A + E ≤ B E)
    (_ : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ),
      IsMinOn (fixedSlopeMaximum Real.sqrt A E (B E)) univ (b E)),
    Tendsto (fun E : ℝ => O.readout () b E) (𝓝[>] 0) (𝓝 (Real.sqrt A / 2)) ∧
    Tendsto (fun E : ℝ => fixedSlopeMaximum Real.sqrt A E (B E) (b E) / Real.sqrt E)
      (𝓝[>] 0) (𝓝 (Real.sqrt A))

private theorem rejected_law : ¬ arena.Law (zeroReadout (ℝ → ℝ)) := by
  intro law
  have hpos : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), 0 < E := eventually_mem_nhdsWithin
  have hlt : ∀ᶠ E : ℝ in 𝓝 (0 : ℝ), E < 2 := Iio_mem_nhds (by norm_num)
  have hB : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), 3 + E ≤ 5 :=
    (hlt.filter_mono nhdsWithin_le_nhds).mono (fun _ h => by linarith)
  have hb : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ),
      IsMinOn (fixedSlopeMaximum Real.sqrt 3 E 5) univ (sqrtSlope 3 E) := by
    filter_upwards [hpos, hB] with E hE hBE
    exact ((sqrt_full_cap_optimum (by norm_num) hE hBE).1 _).mpr rfl
  have hbad : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 3 / 2)) :=
    (law (A := 3) (by norm_num) (fun _ => 5) (sqrtSlope 3) hB hb).1
  have heq := tendsto_nhds_unique hbad tendsto_const_nhds
  exact (ne_of_gt (by positivity : 0 < Real.sqrt 3 / 2)) heq

private theorem dependence : ObservationalDependence (RealReadout (ℝ → ℝ)) actual := by
  intro i
  refine ⟨sqrtSlope 3, 1, 4, ?_⟩
  change Real.sqrt 1 * sqrtSlope 3 1 ≠ Real.sqrt 4 * sqrtSlope 3 4
  rw [Real.sqrt_one, sample_slope, one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  have hsq := Real.sq_sqrt (show 0 ≤ ((3 : ℝ) + 2 ^ 2) / 2 ^ 2 by norm_num)
  unfold sqrtSlope
  nlinarith

def family : Registration arena (type_of% @sqrt_full_cap_attained_limits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sqrt_full_cap_attained_limits, zeroReadout (ℝ → ℝ), rejected_law⟩
  sensitivity := sensitivity arena.Law actual (zeroReadout (ℝ → ℝ)) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sqrt_full_cap_attained_limits) (Realization (RealReadout (ℝ → ℝ))) Unit Unit where
  unitName := `CostTransport.JointCappedFullCapSlope.sqrt_full_cap_attained_limits.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope.AttainedLimits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout (ℝ → ℝ))
    (fun _ b E => Real.sqrt E * b E) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "fn", "arg", "body"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AttainedLimits

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope
