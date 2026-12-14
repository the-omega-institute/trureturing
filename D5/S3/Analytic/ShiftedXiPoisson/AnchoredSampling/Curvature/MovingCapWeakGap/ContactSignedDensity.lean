/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSignedDensity
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSignedDensity
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The exact joint density of scaled depths and signed angle in a Hessian sublevel. -/
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

open Set MeasureTheory
open scoped ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity

noncomputable section

private def arcGate (t : ℝ) (inverse : ℝ → ℝ) (gate event : Set ℝ) : Set ℝ :=
  {b | |t*b| < 1 ∧ inverse b ∈ gate ∧ b ∈ event}

private def angularWeight (t b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t / Real.sqrt (1-(t*b)^2))

private theorem arc_gate_measurable (t : ℝ) {inverse : ℝ → ℝ} (hInverse : Measurable inverse)
    {gate event : Set ℝ} (hGate : MeasurableSet gate) (hEvent : MeasurableSet event) :
    MeasurableSet (arcGate t inverse gate event) := by
  exact (measurableSet_lt (f := fun b : ℝ => |t*b|) (by fun_prop) measurable_const).inter
    ((hInverse hGate).inter hEvent)

-- Each inverse branch has its own restriction of the original sampling gate.
private theorem first_arc_gate (t : ℝ) (ht : 0 < t) {gate event : Set ℝ} :
    let inverse := fun b => Real.arcsin (t*b)
    inverse '' arcGate t inverse gate event =
      {θ | θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) ∧ θ ∈ gate ∧ Real.sin θ/t ∈ event} := by
  dsimp only
  ext θ
  constructor
  · rintro ⟨b,⟨hb,hg,he⟩,rfl⟩
    have hp := abs_lt.mp hb
    refine ⟨⟨Real.neg_pi_div_two_lt_arcsin.mpr hp.1, Real.arcsin_lt_pi_div_two.mpr hp.2⟩,hg,?_⟩
    rwa [Real.sin_arcsin hp.1.le hp.2.le, mul_div_cancel_left₀ b ht.ne']
  · rintro ⟨⟨hlo,hhi⟩,hg,he⟩
    change -(Real.pi/2) < θ at hlo
    change θ < Real.pi/2 at hhi
    have hs : t*(Real.sin θ/t) = Real.sin θ := by field_simp
    have hinv : Real.arcsin (t*(Real.sin θ/t)) = θ := by
      rw [hs, Real.arcsin_sin hlo.le hhi.le]
    have hGate : Real.arcsin (t*(Real.sin θ/t)) ∈ gate := by rwa [hinv]
    refine ⟨Real.sin θ/t,⟨?_, hGate,he⟩,hinv⟩
    rw [hs]
    exact abs_lt.mpr ⟨(Real.strictMonoOn_sin (by constructor <;> linarith) ⟨hlo.le,hhi.le⟩ hlo).trans_eq'
        (by rw [Real.sin_neg, Real.sin_pi_div_two]),
      (Real.strictMonoOn_sin ⟨hlo.le,hhi.le⟩ (by constructor <;> linarith) hhi).trans_eq Real.sin_pi_div_two⟩

private theorem second_arc_gate (t : ℝ) (ht : 0 < t) {gate event : Set ℝ} :
    let inverse := fun b => Real.arcsin (t*b)
    let reflected := fun θ : ℝ => Real.pi - θ
    inverse '' arcGate t (reflected ∘ inverse) gate event =
      reflected ⁻¹' {θ | θ ∈ Ioo (Real.pi/2) (3*Real.pi/2) ∧ θ ∈ gate ∧ Real.sin θ/t ∈ event} := by
  dsimp only
  rw [show arcGate t ((fun θ : ℝ => Real.pi-θ) ∘ fun b => Real.arcsin (t*b)) gate event =
      arcGate t (fun b => Real.arcsin (t*b)) ((fun θ : ℝ => Real.pi-θ) ⁻¹' gate) event from rfl]
  rw [first_arc_gate t ht]
  ext θ
  change ((-(Real.pi/2) < θ ∧ θ < Real.pi/2) ∧ Real.pi-θ ∈ gate ∧ Real.sin θ/t ∈ event) ↔
    ((Real.pi/2 < Real.pi-θ ∧ Real.pi-θ < 3*Real.pi/2) ∧
      Real.pi-θ ∈ gate ∧ Real.sin (Real.pi-θ)/t ∈ event)
  rw [Real.sin_pi_sub]
  exact and_congr_left' ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

private theorem angular_gate_volume (t : ℝ) (ht : 0 < t) {gate event : Set ℝ}
    (hGate : MeasurableSet gate) (hEvent : MeasurableSet event) :
    let inverse := fun b => Real.arcsin (t*b)
    let reflected := fun θ : ℝ => Real.pi-θ
    let law := (volume : Measure ℝ).withDensity (angularWeight t)
    (volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2))
        (gate ∩ (fun θ => Real.sin θ/t) ⁻¹' event) =
      law (arcGate t inverse gate event) + law (arcGate t (reflected ∘ inverse) gate event) := by
  intro inverse reflected law
  let arc1 := Ioc (-(Real.pi/2)) (Real.pi/2)
  let arc2 := Ioc (Real.pi/2) (3*Real.pi/2)
  let target := gate ∩ (fun θ => Real.sin θ/t) ⁻¹' event
  have hTarget : MeasurableSet target := hGate.inter ((Real.continuous_sin.div_const t).measurable hEvent)
  have hSplit : arc1 ∪ arc2 = Ioc (-(Real.pi/2)) (3*Real.pi/2) :=
    Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hDisjoint : Disjoint arc1 arc2 := Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy.1
  change (volume : Measure ℝ).restrict _ target = _
  rw [← hSplit, Measure.restrict_union hDisjoint measurableSet_Ioc, Measure.add_apply,
    show (volume : Measure ℝ).restrict arc1 = volume.restrict (Ioo (-(Real.pi/2)) (Real.pi/2))
      from (restrict_Ioo_eq_restrict_Ioc (μ := (volume : Measure ℝ))).symm,
    show (volume : Measure ℝ).restrict arc2 = volume.restrict (Ioo (Real.pi/2) (3*Real.pi/2))
      from (restrict_Ioo_eq_restrict_Ioc (μ := (volume : Measure ℝ))).symm,
    Measure.restrict_apply hTarget, Measure.restrict_apply hTarget]
  let plus := arcGate t inverse gate event
  let minus := arcGate t (reflected ∘ inverse) gate event
  have hPlus : MeasurableSet plus :=
    arc_gate_measurable t (by dsimp [inverse]; fun_prop) hGate hEvent
  have hMinus : MeasurableSet minus :=
    arc_gate_measurable t (by dsimp [reflected, inverse, Function.comp_def]; fun_prop) hGate hEvent
  have hVolPlus : volume (target ∩ Ioo (-(Real.pi/2)) (Real.pi/2)) = volume (inverse '' plus) := by
    rw [first_arc_gate t ht]
    congr 1
    ext θ
    change (θ ∈ target ∧ θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) ↔
      (θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) ∧ θ ∈ target)
    exact and_comm
  have hVolMinus : volume (target ∩ Ioo (Real.pi/2) (3*Real.pi/2)) = volume (inverse '' minus) := by
    rw [second_arc_gate t ht]
    rw [← inter_comm (Ioo (Real.pi/2) (3*Real.pi/2)) target]
    change volume (Ioo (Real.pi/2) (3*Real.pi/2) ∩ target) =
      volume (reflected ⁻¹' (Ioo (Real.pi/2) (3*Real.pi/2) ∩ target))
    exact ((volume : Measure ℝ).measurePreserving_sub_left Real.pi).measure_preimage
      (measurableSet_Ioo.inter hTarget).nullMeasurableSet |>.symm
  rw [hVolPlus, hVolMinus, arc_image_density t ht plus hPlus (fun _ hb => hb.1),
    arc_image_density t ht minus hMinus (fun _ hb => hb.1),
    withDensity_apply _ hPlus, withDensity_apply _ hMinus]
  rfl

private def restoredDepth (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 - t*(z.2+z.1), 1 - t*(z.2-z.1))

private def scaledDepthPair (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.2-z.1)/(2*t), (1-(z.1+z.2)/2)/t)

private def scaledSample (t : ℝ) (z : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (scaledDepthPair t z.1, Real.sin z.2/t)

/-- The scaled samples whose restored depth and selected inverse angle pass the gate. -/
def branchGate (t : ℝ) (inverse : ℝ → ℝ) (gate : Set ((ℝ × ℝ) × ℝ)) :
    Set ((ℝ × ℝ) × ℝ) :=
  {z | |t*z.2| < 1 ∧ (restoredDepth t z.1, inverse z.2) ∈ gate}

private theorem measure_branch_gate (t : ℝ) {inverse : ℝ → ℝ} (hInv : Measurable inverse)
    {gate : Set ((ℝ × ℝ) × ℝ)} (hGate : MeasurableSet gate) :
    MeasurableSet (branchGate t inverse gate) := by
  have hMap : Measurable (fun z : (ℝ × ℝ) × ℝ => (restoredDepth t z.1, inverse z.2)) := by
    unfold restoredDepth
    fun_prop
  exact (measurableSet_lt (f := fun z : (ℝ × ℝ) × ℝ => |t*z.2|) (by fun_prop) measurable_const).inter
    (hMap hGate)

private theorem split_depth_angle (t : ℝ) (ht : 0 < t) (gate : Set ((ℝ × ℝ) × ℝ))
    (hGate : MeasurableSet gate) :
    let angleVolume := (volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2))
    let physical := (volume : Measure (ℝ × ℝ)).prod angleVolume
    let weight := (volume : Measure ℝ).withDensity (angularWeight t)
    let productLaw := (volume : Measure (ℝ × ℝ)).prod weight
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi - Real.arcsin (t*b)) gate
    (physical.restrict gate).map (scaledSample t) =
      ENNReal.ofReal (2*t^2) • (productLaw.restrict plus + productLaw.restrict minus) := by
  intro angleVolume physical weight productLaw plus minus
  have hScale : Measurable (scaledSample t) := by unfold scaledSample scaledDepthPair; fun_prop
  have hRestore : Measurable (Prod.map (restoredDepth t) (id : ℝ → ℝ)) := by
    unfold restoredDepth
    fun_prop
  have hPlus : MeasurableSet plus := measure_branch_gate t (by fun_prop) hGate
  have hMinus : MeasurableSet minus := measure_branch_gate t (by fun_prop) hGate
  have hInv (z : ℝ × ℝ) : scaledDepthPair t (restoredDepth t z) = z := by
    ext <;> simp [scaledDepthPair, restoredDepth] <;> field_simp <;> ring
  have hInv' (z : ℝ × ℝ) : restoredDepth t (scaledDepthPair t z) = z := by
    ext <;> simp [scaledDepthPair, restoredDepth] <;> field_simp <;> ring
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hScale hE, Measure.restrict_apply (hScale hE), Measure.smul_apply,
    Measure.add_apply, Measure.restrict_apply hE, Measure.restrict_apply hE, smul_eq_mul]
  let S := (Prod.map (restoredDepth t) (id : ℝ → ℝ)) ⁻¹' ((scaledSample t) ⁻¹' E ∩ gate)
  have hS : MeasurableSet S := hRestore ((hScale hE).inter hGate)
  have hImage : (Prod.map (restoredDepth t) (id : ℝ → ℝ)) '' S = (scaledSample t) ⁻¹' E ∩ gate := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hz
      refine ⟨(scaledDepthPair t z.1,z.2),?_,?_⟩
      · change (restoredDepth t (scaledDepthPair t z.1),z.2) ∈ (scaledSample t) ⁻¹' E ∩ gate
        rwa [hInv', Prod.eta]
      · change (restoredDepth t (scaledDepthPair t z.1),z.2) = z
        rw [hInv', Prod.eta]
  rw [← hImage]
  change (volume : Measure (ℝ × ℝ)).prod angleVolume
      ((Prod.map (restoredDepth t) (id : ℝ → ℝ)) '' S) = _
  have hDepth := depth_product_volume t ht angleVolume S hS
  change (volume : Measure (ℝ × ℝ)).prod angleVolume
    ((Prod.map (restoredDepth t) (id : ℝ → ℝ)) '' S) = _ at hDepth
  rw [hDepth]
  congr 1
  change (volume : Measure (ℝ × ℝ)).prod angleVolume S =
    (volume : Measure (ℝ × ℝ)).prod weight (E ∩ plus) +
      (volume : Measure (ℝ × ℝ)).prod weight (E ∩ minus)
  have hSectionMeas : Measurable (fun z : ℝ × ℝ => weight (Prod.mk z ⁻¹' (E ∩ plus))) :=
    measurable_measure_prodMk_left (hE.inter hPlus)
  rw [Measure.prod_apply hS, Measure.prod_apply (hE.inter hPlus), Measure.prod_apply (hE.inter hMinus),
    ← lintegral_add_left hSectionMeas]
  apply lintegral_congr
  intro z
  let gateSection := (Prod.mk (restoredDepth t z)) ⁻¹' gate
  let eventSection := (Prod.mk z) ⁻¹' E
  have hGateSection : MeasurableSet gateSection := measurable_prodMk_left hGate
  have hEventSection : MeasurableSet eventSection := measurable_prodMk_left hE
  have hs : Prod.mk z ⁻¹' S = gateSection ∩ (fun θ => Real.sin θ/t) ⁻¹' eventSection := by
    ext θ
    change (((scaledDepthPair t (restoredDepth t z), Real.sin θ/t) ∈ E) ∧
      (restoredDepth t z, θ) ∈ gate) ↔
      ((restoredDepth t z, θ) ∈ gate ∧ (z, Real.sin θ/t) ∈ E)
    rw [hInv]
    exact and_comm
  rw [hs]
  have hPlusSection : Prod.mk z ⁻¹' (E ∩ plus) =
      arcGate t (fun b => Real.arcsin (t*b)) gateSection eventSection := by
    ext b
    change ((z,b) ∈ E ∧ |t*b| < 1 ∧ (restoredDepth t z, Real.arcsin (t*b)) ∈ gate) ↔
      (|t*b| < 1 ∧ (restoredDepth t z, Real.arcsin (t*b)) ∈ gate ∧ (z,b) ∈ E)
    tauto
  have hMinusSection : Prod.mk z ⁻¹' (E ∩ minus) =
      arcGate t (fun b => Real.pi - Real.arcsin (t*b)) gateSection eventSection := by
    ext b
    change ((z,b) ∈ E ∧ |t*b| < 1 ∧ (restoredDepth t z, Real.pi-Real.arcsin (t*b)) ∈ gate) ↔
      (|t*b| < 1 ∧ (restoredDepth t z, Real.pi-Real.arcsin (t*b)) ∈ gate ∧ (z,b) ∈ E)
    tauto
  rw [hPlusSection, hMinusSection]
  exact angular_gate_volume t ht hGateSection hEventSection

private theorem two_branch_density (t : ℝ) (ht : 0 < t)
    (gate : Set ((ℝ × ℝ) × ℝ)) (hGate : MeasurableSet gate) :
    let angleVolume := (volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2))
    let physical := (volume : Measure (ℝ × ℝ)).prod angleVolume
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi - Real.arcsin (t*b)) gate
    let density (z : (ℝ × ℝ) × ℝ) := ENNReal.ofReal (2*t^3 / Real.sqrt (1-(t*z.2)^2))
    (physical.restrict gate).map (scaledSample t) =
      (volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (plus.indicator density + minus.indicator density) := by
  intro angleVolume physical plus minus density
  have hPlus : MeasurableSet plus := measure_branch_gate t (by fun_prop) hGate
  have hMinus : MeasurableSet minus := measure_branch_gate t (by fun_prop) hGate
  have hW : Measurable (angularWeight t) := by unfold angularWeight; fun_prop
  have hProject : Measurable (fun z : (ℝ × ℝ) × ℝ => angularWeight t z.2) :=
    hW.comp measurable_snd
  have hDensity : Measurable density := by dsimp [density]; fun_prop
  rw [split_depth_angle t ht gate hGate, withDensity_add_left (hDensity.indicator hPlus),
    withDensity_indicator hPlus, withDensity_indicator hMinus]
  simp only [← restrict_withDensity hPlus, ← restrict_withDensity hMinus, smul_add]
  congr 1
  all_goals
    rw [prod_withDensity_right hW]
    change ENNReal.ofReal (2*t^2) •
        ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity
          (fun z => angularWeight t z.2)).restrict _ =
      ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity density).restrict _
    rw [← Measure.restrict_smul, ← withDensity_smul _ hProject]
    congr 2
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, density, angularWeight]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve

private theorem contactSamples_measurable (rho bound : ℝ) (p d : ℝ × ℝ)
    (hCap : capAt rho p ∈ Icc 0 1) :
    MeasurableSet (contactSamples (contactHessian rho p) d bound) := by
  let T := (Prod.fst : ((ℝ × ℝ) × ℝ) → ℝ × ℝ) ⁻¹' depthTriangle 1
  have hT : MeasurableSet T := by
    have hDepth : MeasurableSet (depthTriangle 1) :=
      (measurableSet_lt (f := fun _ : ℝ × ℝ => (0 : ℝ)) (g := Prod.fst)
        measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    exact measurable_fst hDepth
  let hessian (z : (ℝ × ℝ) × ℝ) := contactHessian rho p (z.1, angleDirection d z.2)
  let embed (z : (ℝ × ℝ) × ℝ) := (capAt rho p, z.1, angleDirection d z.2)
  have hMap : Continuous embed := by dsimp [embed, angleDirection]; fun_prop
  have hCont : ContinuousOn hessian T := by
    intro z hz
    have hDom := mem_rationalDomain hCap hz
    have h := normalizedHessian_continuousAt
      (α := 1) (β := 0) (γ := p.1^5) (d := angleDirection d z.2) hDom
    exact (h.comp (x := z) hMap.continuousAt).continuousWithinAt
  obtain ⟨U, hU, hEq⟩ := continuousOn_iff'.mp hCont (Iio bound) isOpen_Iio
  change MeasurableSet (T ∩ hessian ⁻¹' Iio bound)
  rw [inter_comm, hEq]
  exact hU.measurableSet.inter hT

-- The reference direction needs unit norm for the determinant to agree with the scaled sine.
/-- The actual signed sample measure has two independently restricted angular branches. -/
theorem moving_cap_contact_signed_density :
    let read (input : ℝ × (ℝ × ℝ) × ((ℝ × ℝ) × ℝ)) :=
      let (t, d, z) := input
      let sample := angleDirection d z.2
      (scaledDepth t z.1, (d.1*sample.2-d.2*sample.1)/t)
    ∀ (rho bound : ℝ) (p d : ℝ × ℝ),
    0 < p.1 → euclideanSquare d = 1 → capAt rho p ∈ Icc 0 1 →
    let t := p.1
    let gate := contactSamples (contactHessian rho p) d bound
    let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
    let physical := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
    let observe (z : (ℝ × ℝ) × ℝ) := read (t,d,z)
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi - Real.arcsin (t*b)) gate
    let density (z : (ℝ × ℝ) × ℝ) := ENNReal.ofReal (2*t^3 / Real.sqrt (1-(t*z.2)^2))
    (physical.restrict gate).map observe =
      (volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (plus.indicator density + minus.indicator density) := by
  intro read rho bound p d ht hd hCap t gate angles physical observe plus minus density
  have hObserve : observe = scaledSample t := by
    funext z
    unfold observe read scaledSample scaledDepthPair scaledDepth
    dsimp only
    have hDet := angleDirection_det hd z.2
    change d.1*(angleDirection d z.2).2-d.2*(angleDirection d z.2).1 = Real.sin z.2 at hDet
    rw [hDet]
    congr 2
    ring
  rw [hObserve]
  exact two_branch_density t ht gate (contactSamples_measurable rho bound p d hCap)

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity
