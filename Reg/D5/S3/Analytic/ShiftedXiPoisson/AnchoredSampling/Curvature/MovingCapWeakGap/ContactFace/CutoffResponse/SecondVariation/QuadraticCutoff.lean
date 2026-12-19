import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the quadratic expansion of the signed cutoff volume. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit Real
open scoped ENNReal symmDiff Topology ContDiff
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open JointDirectionReduction
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactBranchDisagreementVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff


open Filter
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass
open MovingCapWeakGap.ContactCurve

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def quadraticCutoffArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C₀ := 32*k*(√a)^3/(3*G*√H)
    let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    let E₁₂ := k*α-3*γ/(2*k^4)
    let s := (k^2*α+γ/k^3)/(2*D)-k^2
    let At := C₀*(4*k-3*E₁₂/(H+D)+2*s*(D/(H+D))^2/k)
    let Aw := -2*C₀*(D/(H+D))^2/k
    let B₁ := 16*k*√a/(G*√H)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p, p.1^5, y.1, y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w - k| < T →
        (∃ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t, w) z = Q (t, w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) → W t < w →
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            ∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
      HasDerivAt W s 0 ∧ ∀ slope : ℝ,
        ∃ (B₀ : ℝ) (Wc : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (b : ℝ → ℝ),
        Wc 0 = k ∧ ContDiffAt ℝ 2 Wc 0 ∧ (∀ᶠ t in 𝓝[>] 0, W t = Wc t) ∧
        x (0,k) = (k,k) ∧ ContDiffAt ℝ 2 x (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) ∧
        (∀ᶠ t in 𝓝 0, (x (t,Wc t)).2 = (x (t,Wc t)).1) ∧
        b 0 = a ∧ ContDiffAt ℝ 2 b 0 ∧
        (let mass := fixedSignPolarMassOnRay rho k slope (√a+1) Wc x b
         ContDiffAt ℝ 2 mass 0 ∧ B₀ = iteratedDeriv 2 mass 0/2) ∧
        ∀ L ε : ℝ, 0 < L → 0 < ε → ∃ δ > 0, δ ≤ T ∧
          ∀ t : ℝ, 0 < t → t < δ →
          let w := k+slope*t
          W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            ∀ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m →
              E m/d^2 = b t ∧
              ∀ ell ∈ Icc (-L) L,
                let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
                let P := branchGate t (fun β => arcsin (t*β)) gate
                let N := branchGate t (fun β => π-arcsin (t*β)) gate
                |volume.real (P ∆ N)/(t*d^3)-(C₀+(At+slope*Aw)*t+(B₀+B₁*ell)*t^2)| ≤ ε*t^2

private theorem actual_cutoff_quadratic_expansion_zero_rejected : ¬ quadraticCutoffArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, δ, _, _, _, hδ, hOpt, _⟩ := law hRoot
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  have hw : |k-k| < δ := by simpa only [sub_self,abs_zero] using hδ
  obtain ⟨y, _, _, hShared⟩ := (hOpt t k ht htδ hw).1
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hZero (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      zeroReadout.readout () () (capAt rho (t,k),t^5,z.1,z.2) =
        sInf ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (capAt rho (t,k),t^5,w.1,w.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hU : u = y.1 := (hShared _ hu (hZero _)).1
  have hV : v = y.1 := (hShared _ hv (hZero _)).1
  have hEq := congrArg Prod.snd (hU.trans hV.symm)
  norm_num [u,v] at hEq

noncomputable def quadraticCutoffFamily :
    Registration quadraticCutoffArena (type_of% @actual_cutoff_quadratic_expansion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_cutoff_quadratic_expansion, zeroReadout, actual_cutoff_quadratic_expansion_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity quadraticCutoffArena.Law
    actual zeroReadout actual_cutoff_quadratic_expansion_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def quadraticCutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_cutoff_quadratic_expansion) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff.actual_cutoff_quadratic_expansion.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff.quadraticCutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quadraticCutoffArena⟩
  objectArena := .source ⟨quadraticCutoffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quadraticCutoffArena ⟨quadraticCutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private noncomputable def quadraticSeriesArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C₀ := 32*k*(√a)^3/(3*G*√H)
    let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    let E₁₂ := k*α-3*γ/(2*k^4)
    let s := (k^2*α+γ/k^3)/(2*D)-k^2
    let At := C₀*(4*k-3*E₁₂/(H+D)+2*s*(D/(H+D))^2/k)
    let Aw := -2*C₀*(D/(H+D))^2/k
    let B₁ := 16*k*√a/(G*√H)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p, p.1^5, y.1, y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w - k| < T →
        (∃ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t, w) z = Q (t, w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) → W t < w →
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            ∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
      HasDerivAt W s 0 ∧ ∀ slope : ℝ,
        ∃ (B₀ : ℝ) (Wc : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (b : ℝ → ℝ),
        Wc 0 = k ∧ ContDiffAt ℝ 2 Wc 0 ∧ (∀ᶠ t in 𝓝[>] 0, W t = Wc t) ∧
        x (0,k) = (k,k) ∧ ContDiffAt ℝ 2 x (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) ∧
        (∀ᶠ t in 𝓝 0, (x (t,Wc t)).2 = (x (t,Wc t)).1) ∧
        b 0 = a ∧ ContDiffAt ℝ 2 b 0 ∧
        (let mass := fixedSignPolarMassOnRay rho k slope (√a+1) Wc x b
         ContDiffAt ℝ 2 mass 0 ∧ B₀ = iteratedDeriv 2 mass 0/2) ∧
        (slope ≠ s → B₀ = NymanTaylor.reducedQuadraticCoefficient rho k s slope) ∧
        ∀ L ε : ℝ, 0 < L → 0 < ε → ∃ δ > 0, δ ≤ T ∧
          ∀ t : ℝ, 0 < t → t < δ →
          let w := k+slope*t
          W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            ∀ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m →
              E m/d^2 = b t ∧
              ∀ ell ∈ Icc (-L) L,
                let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
                let P := branchGate t (fun β => arcsin (t*β)) gate
                let N := branchGate t (fun β => π-arcsin (t*β)) gate
                |volume.real (P ∆ N)/(t*d^3)-(C₀+(At+slope*Aw)*t+(B₀+B₁*ell)*t^2)| ≤ ε*t^2

private theorem actual_cutoff_quadratic_expansion_with_series_zero_rejected : ¬ quadraticSeriesArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, δ, _, _, _, hδ, hOpt, _⟩ := law hRoot
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  have hw : |k-k| < δ := by simpa only [sub_self,abs_zero] using hδ
  obtain ⟨y, _, _, hShared⟩ := (hOpt t k ht htδ hw).1
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hZero (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      zeroReadout.readout () () (capAt rho (t,k),t^5,z.1,z.2) =
        sInf ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (capAt rho (t,k),t^5,w.1,w.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hU : u = y.1 := (hShared _ hu (hZero _)).1
  have hV : v = y.1 := (hShared _ hv (hZero _)).1
  have hEq := congrArg Prod.snd (hU.trans hV.symm)
  norm_num [u,v] at hEq

noncomputable def quadraticSeriesFamily :
    Registration quadraticSeriesArena (type_of% @actual_cutoff_quadratic_expansion_with_series) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_cutoff_quadratic_expansion_with_series, zeroReadout, actual_cutoff_quadratic_expansion_with_series_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity quadraticSeriesArena.Law
    actual zeroReadout actual_cutoff_quadratic_expansion_with_series_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def quadraticSeriesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_cutoff_quadratic_expansion_with_series) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff.actual_cutoff_quadratic_expansion_with_series.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff.quadraticSeriesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quadraticSeriesArena⟩
  objectArena := .source ⟨quadraticSeriesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quadraticSeriesArena ⟨quadraticSeriesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
