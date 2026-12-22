import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Batteries.Tactic.OpenPrivate

/-! Source-bound audits of the qualifying cutoff defect interval and envelope derivatives. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open _root_.CostTransport.JointCappedCompactDual
open _root_.CostTransport.JointCappedPlateauMoments (AttainableIntegral)
open _root_.CostTransport.JointCappedZeroMoments (contactSet gap)
open LeanInformationAudit MeasureTheory Set

set_option autoImplicit false

noncomputable section

open private certificate objective values from D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives

private abbrev sampleK : Set ℝ := {0}

private abbrev sampleF : ℝ → ℝ := fun _ => 0

private theorem sample_max : IsMaxOn (fun x => sampleF x - 0 * x) sampleK 0 := by
  intro x _
  simp [sampleF]

private theorem zero_plateau_endpoints {lo hi : ℝ}
    (h : AttainableIntegral (0 : Measure ℝ) id 0 = Icc lo hi) (hle : lo ≤ hi) :
    lo = 0 ∧ hi = 0 := by
  have eqZero : ∀ z ∈ AttainableIntegral (0 : Measure ℝ) id 0, z = 0 := by
    rintro z ⟨N, hN, _, hz⟩
    have hN' : N = 0 := le_antisymm hN (Measure.zero_le N)
    simpa [hN'] using hz.symm
  rw [h] at eqZero
  exact ⟨eqZero lo ⟨le_rfl, hle⟩, eqZero hi ⟨hle, le_rfl⟩⟩

namespace DefectInterval

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Set ℝ)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ lo => Icc lo) (fun e => nomatch e)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ lo => Ioo lo) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : 0 ≤ τ)
    (_ : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (_ : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x}),
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let T := contactSet K F b top
    let Cs := (C : Measure ℝ).restrict {x | τ < gap F b top x}
    let Cp := (C : Measure ℝ).restrict {x | gap F b top x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := certificate F C B b top τ
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp id r = Icc lo hi ∧ IsGreatest (values K F C B b) v ∧
      activeDefects K F C B b v =
        O.readout () () (m * l - (s + hi)) (m * u - (s + lo))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨l, u, lo, hi, _, _, hle, hplateau, _, hface⟩ :=
    law (K := sampleK) (F := sampleF) (C := 0) (B := 0) (b := 0) (top := 0) (τ := 0)
      isCompact_singleton continuousOn_const (by simp [FiniteMeasure.toMeasure_zero])
      (mem_singleton _) sample_max (by rfl) (by simp [FiniteMeasure.toMeasure_zero]) (Or.inl rfl)
  obtain ⟨rfl, rfl⟩ := zero_plateau_endpoints
    (by simpa [FiniteMeasure.toMeasure_zero] using hplateau) hle
  have hzero : (0 : ℝ) ∈ activeDefects sampleK sampleF 0 0 0 (certificate sampleF 0 0 0 0 0) := by
    refine ⟨0, 0, ?_, ?_, ?_⟩ <;>
      simp [Feasible, objective, certificate, readoutDifference, momentDefect,
        FiniteMeasure.toMeasure_zero]
  rw [hface] at hzero
  simp [rejected, realize, FiniteMeasure.toMeasure_zero] at hzero

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have heq : Icc (0 : ℝ) 1 = Icc 1 1 := congrFun h 1
  have hmem : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  rw [heq] at hmem
  norm_num at hmem

def family : Registration arena (type_of% @qualifying_cutoff_defect_interval) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@qualifying_cutoff_defect_interval, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@qualifying_cutoff_defect_interval) (Realization readoutSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.qualifying_cutoff_defect_interval.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives.DefectInterval.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ lo => Icc lo) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DefectInterval

namespace OneSidedDerivatives

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => ℝ → ℝ) (fun _ => ℝ → Set ℝ → ℝ → Prop)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ f => HasDerivWithinAt f) (fun e => nomatch e)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ f d s x => HasDerivWithinAt f (d + 1) s x)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {F : ℝ → ℝ} (_ : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ : ℝ}
    (_ : top ∈ K) (_ : IsMaxOn (fun x => F x - b * x) K top)
    (_ : 0 ≤ τ)
    (_ : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (_ : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x}),
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let T := contactSet K F b top
    let Cs := (C : Measure ℝ).restrict {x | τ < gap F b top x}
    let Cp := (C : Measure ℝ).restrict {x | gap F b top x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp id r = Icc lo hi ∧
      O.readout () () (envelope K F C B) (s + lo - m * u) (Iio b) b ∧
      HasDerivWithinAt (envelope K F C B) (s + hi - m * l) (Ioi b) b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hsupp : ∀ᵐ x ∂((0 : FiniteMeasure ℝ) : Measure ℝ), x ∈ sampleK := by
    simp [FiniteMeasure.toMeasure_zero]
  have hstrict : ((0 : FiniteMeasure ℝ) : Measure ℝ).real
      {x | 0 < gap sampleF 0 0 x} ≤ 0 := by simp [FiniteMeasure.toMeasure_zero]
  obtain ⟨l, u, lo, hi, _, _, hle, hplateau, hleft, _⟩ :=
    law (K := sampleK) (F := sampleF) (C := 0) (B := 0) (τ := 0)
      isCompact_singleton continuousOn_const hsupp (mem_singleton _) sample_max (by rfl) hstrict (Or.inl rfl)
  obtain ⟨rfl, _⟩ := zero_plateau_endpoints
    (by simpa [FiniteMeasure.toMeasure_zero] using hplateau) hle
  have hshifted : HasDerivWithinAt (envelope sampleK sampleF 0 0) 1 (Iio 0) 0 := by
    simpa [sampleK, sampleF, rejected, realize, FiniteMeasure.toMeasure_zero] using hleft
  obtain ⟨l, u, lo, hi, _, _, hle, hplateau, hleft, _⟩ :=
    qualifying_cutoff_derivatives (K := sampleK) (F := sampleF) (C := 0) (B := 0) (τ := 0)
      isCompact_singleton continuousOn_const hsupp (mem_singleton _) sample_max
      (by rfl) hstrict (Or.inl rfl)
  obtain ⟨rfl, _⟩ := zero_plateau_endpoints
    (by simpa [FiniteMeasure.toMeasure_zero] using hplateau) hle
  have hunshifted : HasDerivWithinAt (envelope sampleK sampleF 0 0) 0 (Iio 0) 0 := by
    simpa [sampleK, sampleF, FiniteMeasure.toMeasure_zero] using hleft
  have huniq := uniqueDiffWithinAt_Iio (0 : ℝ)
  exact one_ne_zero ((hshifted.derivWithin huniq).symm.trans (hunshifted.derivWithin huniq))

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro i
  refine ⟨(), (fun _ => 0), id, fun h => ?_⟩
  have hzero : HasDerivWithinAt (id : ℝ → ℝ) 0 univ 0 :=
    Eq.mp (congrFun (congrFun (congrFun h 0) univ) 0)
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt
  exact one_ne_zero ((hasDerivAt_id 0).unique (hasDerivWithinAt_univ.mp hzero))

def family : Registration arena (type_of% @qualifying_cutoff_derivatives) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@qualifying_cutoff_derivatives, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@qualifying_cutoff_derivatives) (Realization readoutSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.qualifying_cutoff_derivatives.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives.OneSidedDerivatives.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ f => HasDerivWithinAt f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "arg", "fn", "arg", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneSidedDerivatives

namespace EnvelopeCurvature

private abbrev curvatureSignature : Signature :=
  signature Unit (fun _ => Set ℝ) (fun _ => ℝ → (ℝ → ℝ) → Prop)

private def actual : Realization curvatureSignature :=
  realize curvatureSignature (fun _ _ I => StrongConvexOn I) (fun e => nomatch e)

private def rejected : Realization curvatureSignature :=
  realize curvatureSignature (fun _ _ I m H => StrongConvexOn I (m + 1) H) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := curvatureSignature
  Law O := ∀ {a z M B : ℝ} {F g : ℝ → ℝ}
    {C : FiniteMeasure ℝ} {I : Set ℝ} (_ : 0 ≤ B) (_ : 0 < M)
    (_ : ∀ t ∈ Icc a z, HasDerivAt F (g t) t)
    (_ : ∀ x ∈ Icc a z, ∀ y ∈ Icc a z, x ≤ y → g x - g y ≤ M * (y - x))
    (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ Icc a z) (_ : Convex ℝ I)
    (_ : ∀ b ∈ I, ∃ x ∈ Icc a z,
      IsMaxOn (fun t => F t - b * t) (Icc a z) x ∧ g x = b),
    O.readout () () I (min B (C.mass : ℝ) / M) (envelope (Icc a z) F C B)

private theorem zero_budget_envelope (K : Set ℝ) (F : ℝ → ℝ) (b : ℝ) :
    envelope K F 0 0 b = 0 := by
  have hvalues : values K F 0 0 b = {0} := by
    ext v
    constructor
    · rintro ⟨p, n, hpn, hv⟩
      have hp : (p.mass : ℝ) = 0 := by
        have h := hpn.2.2.2
        simp only [mul_zero, zero_div] at h
        exact le_antisymm h (by positivity)
      have hp' := (p.mass_zero_iff).mp (by exact_mod_cast hp)
      have hn' := (n.mass_zero_iff).mp (hpn.2.2.1.symm.trans
        ((p.mass_zero_iff).mpr hp'))
      simp [hp', hn', objective, readoutDifference, momentDefect, FiniteMeasure.toMeasure_zero] at hv
      exact mem_singleton_iff.mpr hv.symm
    · intro hv
      rw [mem_singleton_iff.mp hv]
      exact ⟨0, 0, by simp [Feasible, FiniteMeasure.toMeasure_zero],
        by simp [objective, readoutDifference, momentDefect, FiniteMeasure.toMeasure_zero]⟩
  rw [envelope, hvalues, csSup_singleton]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let F : ℝ → ℝ := fun t => -t ^ 2
  let g : ℝ → ℝ := fun t => -2 * t
  let K : Set ℝ := Icc (-1 : ℝ) 1
  have hF (t : ℝ) (_ht : t ∈ K) : HasDerivAt F (g t) t := by
    have h := (hasDerivAt_id t).pow 2
    change HasDerivAt (fun y : ℝ => y ^ 2) (2 * t ^ (2 - 1) * 1) t at h
    convert h.neg using 1
    simp [g]
  have hcurvature (x : ℝ) (_hx : x ∈ K) (y : ℝ) (_hy : y ∈ K) (_hxy : x ≤ y) :
      g x - g y ≤ 2 * (y - x) := by dsimp [g]; linarith
  have hcontact (b : ℝ) (hb : b ∈ Icc (-1 : ℝ) 1) :
      ∃ x ∈ K, IsMaxOn (fun t => F t - b * t) K x ∧ g x = b := by
    refine ⟨-(b / 2), ⟨by linarith [hb.2], by linarith [hb.1]⟩, ?_, ?_⟩
    · intro t _
      change -t ^ 2 - b * t ≤ -(-(b / 2)) ^ 2 - b * (-(b / 2))
      nlinarith [sq_nonneg (t + b / 2)]
    · dsimp [g]
      ring
  have h := law (a := -1) (z := 1) (M := 2) (B := 0) (C := 0) (I := K)
    le_rfl (by norm_num) hF hcurvature (by simp [FiniteMeasure.toMeasure_zero])
    (convex_Icc (-1 : ℝ) 1) hcontact
  have hm : min (0 : ℝ) ((0 : FiniteMeasure ℝ).mass : ℝ) / 2 + 1 = 1 := by
    simp [FiniteMeasure.zero_mass]
  change StrongConvexOn K (min (0 : ℝ) ((0 : FiniteMeasure ℝ).mass : ℝ) / 2 + 1)
    (envelope K F 0 0) at h
  rw [hm] at h
  have hpoint : (0 : ℝ) ≤ 1/2 := by norm_num
  have hweights : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hmid := h.2 (show (-1 : ℝ) ∈ K by norm_num [K]) (show (1 : ℝ) ∈ K by norm_num [K])
    hpoint hpoint hweights
  norm_num [zero_budget_envelope, smul_eq_mul, Real.norm_eq_abs] at hmid

private theorem dependence : ObservationalDependence curvatureSignature actual := by
  intro _
  refine ⟨(), (∅ : Set ℝ), Icc 0 1, fun h => ?_⟩
  have heq := congrFun (congrFun h 1) (fun _ : ℝ => (0 : ℝ))
  change StrongConvexOn (∅ : Set ℝ) 1 (fun _ => 0) =
    StrongConvexOn (Icc (0 : ℝ) 1) 1 (fun _ => 0) at heq
  have hzero : StrongConvexOn (∅ : Set ℝ) 1 (fun _ => 0) :=
    ⟨convex_empty, by simp⟩
  rw [heq] at hzero
  have hpoint : (0 : ℝ) ≤ 1/2 := by norm_num
  have hweights : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hmid := hzero.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hpoint hpoint hweights
  norm_num [smul_eq_mul, Real.norm_eq_abs] at hmid

def family : Registration arena (type_of% @envelope_strongConvexOn) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@envelope_strongConvexOn, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@envelope_strongConvexOn) (Realization curvatureSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.envelope_strongConvexOn.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives.EnvelopeCurvature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize curvatureSignature (fun _ _ I => StrongConvexOn I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EnvelopeCurvature

end
end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives
