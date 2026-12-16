/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedBoxVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedBoxVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Quantitative signed-chart volume comparison and bounded-box limit at contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold

open Set MeasureTheory
open scoped ENNReal symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open QuarticDepthInfima
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume

noncomputable section

abbrev Domain := (ℝ × ℝ) × ℝ

def baseBox (B : ℝ) : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc (-B) B
def box (B : ℝ) : Set Domain := baseBox B ×ˢ Icc 0 B

private theorem volume_baseBox {B : ℝ} (hB : 0 ≤ B) :
    volume (baseBox B) = ENNReal.ofReal (4*B^2) := by
  change (volume.prod volume) (Icc (-B) B ×ˢ Icc (-B) B) = _
  rw [Measure.prod_prod]
  simp only [Real.volume_Icc, ← ENNReal.ofReal_mul (show 0 ≤ B - -B by linarith)]
  congr 1
  ring

private theorem volume_strip_with_projection {f : ℝ × ℝ → ℝ} {B c ell η R : ℝ}
    (hf : Measurable f) (hc : 0 < c) (hR : 0 ≤ R)
    (hProjection : ∀ p ∈ box B ∩ {p : Domain | |f p.1 - c * p.2 - ell| ≤ η}, p.1 ∈ baseBox R) :
    volume (box B ∩ {p : Domain | |f p.1 - c * p.2 - ell| ≤ η}) ≤
      ENNReal.ofReal (2 * η / c * (4 * R ^ 2)) := by
  let S := box B ∩ {p : Domain | |f p.1 - c * p.2 - ell| ≤ η}
  have hBox : MeasurableSet (box B) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
  have hEnergy : Measurable (fun p : Domain => f p.1 - c * p.2 - ell) := by fun_prop
  have hAbs := continuous_abs.measurable.comp hEnergy
  have hS : MeasurableSet S := hBox.inter (measurableSet_le hAbs measurable_const)
  change (volume.prod volume) S ≤ _
  rw [Measure.prod_apply hS]
  have hPoint (x : ℝ × ℝ) : volume (Prod.mk x ⁻¹' S) ≤
      (baseBox R).indicator (fun _ => ENNReal.ofReal (2 * η / c)) x := by
    by_cases hx : x ∈ baseBox R
    · rw [indicator_of_mem hx]
      have hIncl : (Prod.mk x ⁻¹' S) ⊆ Icc ((f x - ell - η) / c) ((f x - ell + η) / c) := by
        intro v hv
        have hh : |f x - c * v - ell| ≤ η := hv.2
        exact ⟨(div_le_iff₀ hc).mpr (by linarith only [(abs_le.mp hh).2]),
          (le_div_iff₀ hc).mpr (by linarith only [(abs_le.mp hh).1])⟩
      refine (measure_mono hIncl).trans_eq ?_
      rw [Real.volume_Icc]
      congr 1
      ring
    · rw [indicator_of_notMem hx, show (Prod.mk x ⁻¹' S) = ∅ from
        eq_empty_iff_forall_notMem.mpr (fun _ hp => hx (hProjection _ hp)),measure_empty]
  have hBase : MeasurableSet (baseBox R) := measurableSet_Icc.prod measurableSet_Icc
  calc
    _ ≤ ∫⁻ x, (baseBox R).indicator (fun _ => ENNReal.ofReal (2 * η / c)) x ∂volume :=
      lintegral_mono hPoint
    _ = _ := by
      rw [lintegral_indicator_const hBase, volume_baseBox hR, mul_comm,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ) * R ^ 2), mul_comm]


private theorem volume_strip_le {f : ℝ × ℝ → ℝ} {B c ell η : ℝ} (hf : Measurable f)
    (hB : 0 ≤ B) (hc : 0 < c) (hη : 0 ≤ η) :
    volume (box B ∩ {p : Domain | |f p.1-c*p.2-ell| ≤ η}) ≤
      ENNReal.ofReal (2*η/c*(4*B^2)) := by
  exact volume_strip_with_projection hf hc hB (fun _ hp => hp.1.1)

def sublevel (B ell : ℝ) (e : Domain → ℝ) : Set Domain :=
  box B ∩ {p | e p < ell}

private theorem error_strip {e e₀ : Domain → ℝ} {B ell η : ℝ}
    (h : ∀ p ∈ box B, |e p-e₀ p| ≤ η) :
    sublevel B ell e ∆ sublevel B ell e₀ ⊆ box B ∩ {p | |e₀ p-ell| ≤ η} := by
  intro p hp
  change p ∈ box B ∧ |e₀ p-ell| ≤ η
  rw [Set.mem_symmDiff] at hp
  rcases hp with ⟨⟨hb,he⟩,hNot⟩ | ⟨⟨hb,h₀⟩,hNot⟩
  · change e p < ell at he
    have h₀ : ell ≤ e₀ p := le_of_not_gt (fun ht => hNot ⟨hb,ht⟩)
    have hBoth := abs_le.mp (h p hb)
    have hη := (abs_nonneg _).trans (h p hb)
    refine ⟨hb, ?_⟩
    rw [abs_le]
    exact ⟨by linarith only [h₀,hη], by linarith only [he,hBoth.1]⟩
  · change e₀ p < ell at h₀
    have he : ell ≤ e p := le_of_not_gt (fun ht => hNot ⟨hb,ht⟩)
    have hBoth := abs_le.mp (h p hb)
    have hη := (abs_nonneg _).trans (h p hb)
    refine ⟨hb, ?_⟩
    rw [abs_le]
    exact ⟨by linarith only [he,hBoth.2], by linarith only [h₀,hη]⟩

private theorem paired_gate_difference_subset {P N P₀ N₀ : Set Domain} :
    (P ∆ N) ∆ (P₀ ∆ N₀) ⊆ (P ∆ P₀) ∪ (N ∆ N₀) := by
  intro p hp
  simp only [Set.mem_symmDiff,Set.mem_union] at hp ⊢
  tauto

private theorem box_disagreement_from_strips
    {eP eN : Domain → ℝ} {fP fN : ℝ × ℝ → ℝ} {B a ell η : ℝ}
    (hB : 0 ≤ B) (ha : 0 < a)
    {boundP boundN : ℝ} (hBoundP : 0 ≤ boundP) (hBoundN : 0 ≤ boundN)
    (hStripP : volume (box B ∩ {p : Domain | |fP p.1 - 2*a*p.2 - ell| ≤ η}) ≤ ENNReal.ofReal boundP)
    (hStripN : volume (box B ∩ {p : Domain | |fN p.1 - 2*a*p.2 - ell| ≤ η}) ≤ ENNReal.ofReal boundN)
    (hErrorP : ∀ p ∈ box B, |eP p-(fP p.1-2*a*p.2)| ≤ η)
    (hErrorN : ∀ p ∈ box B, |eN p-(fN p.1-2*a*p.2)| ≤ η) :
    let actual := sublevel B ell eP ∆ sublevel B ell eN
    let model := sublevel B ell (fun p => fP p.1-2*a*p.2) ∆
      sublevel B ell (fun p => fN p.1-2*a*p.2)
    |volume.real actual-volume.real model| ≤ boundP + boundN := by
  intro actual model
  have hBoxVol : (volume : Measure Domain) (box B) ≠ ∞ := by
    change (volume.prod volume) (baseBox B ×ˢ Icc 0 B) ≠ ∞
    rw [Measure.prod_prod,volume_baseBox hB,Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsub (e f : Domain → ℝ) : sublevel B ell e ∆ sublevel B ell f ⊆ box B :=
    symmDiff_subset_union.trans (union_subset inter_subset_left inter_subset_left)
  have hActualFin := (measure_lt_top_of_subset (hsub eP eN) hBoxVol).ne
  have hModelFin : volume model ≠ ∞ :=
    (measure_lt_top_of_subset (hsub (fun p => fP p.1-2*a*p.2)
      (fun p => fN p.1-2*a*p.2)) hBoxVol).ne
  have hSet : |volume.real actual-volume.real model| ≤ volume.real (actual ∆ model) := by
    have hFin := measure_symmDiff_ne_top hActualFin hModelFin
    have h1 : actual \ model ⊆ actual ∆ model := subset_union_left
    have h2 : model \ actual ⊆ actual ∆ model := subset_union_right
    have hu := (le_measureReal_sdiff (μ := volume) (s₁ := actual) (s₂ := model) hModelFin).trans
      (measureReal_mono h1 hFin)
    have hv := (le_measureReal_sdiff (μ := volume) (s₁ := model) (s₂ := actual) hActualFin).trans
      (measureReal_mono h2 hFin)
    rw [abs_le]
    exact ⟨by linarith only [hv],hu⟩
  let c := 2*a
  have hc : 0 < c := by dsimp [c]; positivity
  let P := box B ∩ {p : Domain | |fP p.1-c*p.2-ell| ≤ η}
  let N := box B ∩ {p : Domain | |fN p.1-c*p.2-ell| ≤ η}
  have hInc : actual ∆ model ⊆ P ∪ N :=
    paired_gate_difference_subset.trans (union_subset_union (error_strip hErrorP) (error_strip hErrorN))
  have hVol : volume (actual ∆ model) ≤ ENNReal.ofReal (boundP + boundN) := by
    calc
      _ ≤ volume (P ∪ N) := measure_mono hInc
      _ ≤ volume P+volume N := measure_union_le P N
      _ ≤ ENNReal.ofReal boundP + ENNReal.ofReal boundN := add_le_add hStripP hStripN
      _ = _ := (ENNReal.ofReal_add hBoundP hBoundN).symm
  have hVolReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol
  rw [ENNReal.toReal_ofReal (add_nonneg hBoundP hBoundN)] at hVolReal
  exact hSet.trans hVolReal


private theorem box_disagreement_stability
    {eP eN : Domain → ℝ} {fP fN : ℝ × ℝ → ℝ} {B a ell η : ℝ}
    (hB : 0 ≤ B) (ha : 0 < a) (hη : 0 ≤ η)
    (hP₀ : Measurable fP) (hN₀ : Measurable fN)
    (hErrorP : ∀ p ∈ box B, |eP p-(fP p.1-2*a*p.2)| ≤ η)
    (hErrorN : ∀ p ∈ box B, |eN p-(fN p.1-2*a*p.2)| ≤ η) :
    let actual := sublevel B ell eP ∆ sublevel B ell eN
    let model := sublevel B ell (fun p => fP p.1-2*a*p.2) ∆
      sublevel B ell (fun p => fN p.1-2*a*p.2)
    |volume.real actual-volume.real model| ≤ 8*B^2*η/a := by
  have hc : 0 < 2*a := by positivity
  have hEach : 0 ≤ 2*η/(2*a)*(4*B^2) := by positivity
  have hBound := box_disagreement_from_strips (ell := ell) hB ha hEach hEach
    (volume_strip_le (ell := ell) hP₀ hB hc hη) (volume_strip_le (ell := ell) hN₀ hB hc hη) hErrorP hErrorN
  refine hBound.trans_eq ?_
  ring

def clip (B x : ℝ) : ℝ := min B (max 0 x)

private theorem clip_nonneg {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : 0 ≤ clip B x :=
  le_min hB (le_max_left _ _)

private theorem clip_mono (B : ℝ) : Monotone (clip B) := by
  intro x y h
  exact min_le_min_left B (max_le_max_left 0 h)

private def lowerSlice (B c : ℝ) : Set ℝ := Icc 0 B ∩ Iic c

private theorem volume_lowerSlice {B : ℝ} (hB : 0 ≤ B) (c : ℝ) :
    volume (lowerSlice B c) = ENNReal.ofReal (clip B c) := by
  have hSet : lowerSlice B c = Icc 0 (min B c) := by
    ext q
    simp only [lowerSlice, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, le_min_iff]
    tauto
  rw [hSet, Real.volume_Icc,sub_zero]
  by_cases hc : 0 ≤ c
  · rw [clip,max_eq_right hc]
  · rw [clip,max_eq_left (le_of_not_ge hc),min_eq_right hB]
    simpa only [ENNReal.ofReal_zero] using ENNReal.ofReal_of_nonpos ((min_le_right B c).trans (le_of_not_ge hc))

private theorem volume_slice_disagreement {B : ℝ} (hB : 0 ≤ B) (c d : ℝ) :
    volume ((Icc 0 B ∩ Ioi c) ∆ (Icc 0 B ∩ Ioi d)) =
      ENNReal.ofReal |clip B c-clip B d| := by
  have hOrdered (c d : ℝ) (hcd : c ≤ d) :
      volume ((Icc 0 B ∩ Ioi c) ∆ (Icc 0 B ∩ Ioi d)) =
        ENNReal.ofReal (clip B d-clip B c) := by
    have hs : (Icc 0 B ∩ Ioi c) ∆ (Icc 0 B ∩ Ioi d) = lowerSlice B d \ lowerSlice B c := by
      ext v
      simp only [Set.mem_symmDiff,lowerSlice,Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Iic,Set.mem_sdiff]
      rw [← not_lt,← not_lt]
      have imp : d < v → c < v := fun hv => hcd.trans_lt hv
      tauto
    have hIncl : lowerSlice B c ⊆ lowerSlice B d := fun _ h => ⟨h.1,h.2.trans hcd⟩
    have hMeas : MeasurableSet (lowerSlice B c) := measurableSet_Icc.inter measurableSet_Iic
    rw [hs,measure_sdiff hIncl hMeas.nullMeasurableSet
      (volume_lowerSlice hB c ▸ ENNReal.ofReal_ne_top),volume_lowerSlice hB d,volume_lowerSlice hB c,
      ← ENNReal.ofReal_sub _ (clip_nonneg hB c)]
  rcases le_total c d with h|h
  · rw [hOrdered c d h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (clip_mono B h))]
  · rw [symmDiff_comm,hOrdered d c h,abs_of_nonneg (sub_nonneg.mpr (clip_mono B h))]

theorem model_disagreement_integral
    {fP fN : ℝ × ℝ → ℝ} {B a ell : ℝ}
    (hB : 0 ≤ B) (ha : 0 < a) (hP : Measurable fP) (hN : Measurable fN) :
    let model := sublevel B ell (fun p => fP p.1-2*a*p.2) ∆
      sublevel B ell (fun p => fN p.1-2*a*p.2)
    volume model = ∫⁻ y in baseBox B,
      ENNReal.ofReal |clip B ((fP y-ell)/(2*a))-clip B ((fN y-ell)/(2*a))| := by
  intro model
  have hBase : MeasurableSet (baseBox B) := measurableSet_Icc.prod measurableSet_Icc
  have hGate (f : Domain → ℝ) (hf : Measurable f) : MeasurableSet (sublevel B ell f) :=
    (hBase.prod measurableSet_Icc).inter (measurableSet_lt hf measurable_const)
  have hModel : MeasurableSet model :=
    (hGate _ (by fun_prop : Measurable (fun p : Domain => fP p.1-2*a*p.2))).symmDiff
      (hGate _ (by fun_prop : Measurable (fun p : Domain => fN p.1-2*a*p.2)))
  change (volume.prod volume) model = _
  rw [Measure.prod_apply hModel,← lintegral_indicator hBase]
  congr 1
  funext y
  by_cases hy : y ∈ baseBox B
  · rw [indicator_of_mem hy]
    have hSlice (f : ℝ × ℝ → ℝ) :
        Prod.mk y ⁻¹' sublevel B ell (fun p => f p.1-2*a*p.2) =
          Icc 0 B ∩ Ioi ((f y-ell)/(2*a)) := by
      ext v
      change (y ∈ baseBox B ∧ v ∈ Icc 0 B) ∧ f y-2*a*v < ell ↔ _
      rw [Set.mem_inter_iff,Set.mem_Ioi,and_iff_right_of_imp (fun _ => hy),div_lt_iff₀ (by positivity : 0 < 2*a)]
      exact and_congr_right' (by constructor <;> intro h <;> linarith only [h])
    rw [show Prod.mk y ⁻¹' model = (Icc 0 B ∩ Ioi ((fP y-ell)/(2*a))) ∆
        (Icc 0 B ∩ Ioi ((fN y-ell)/(2*a))) by
      unfold model
      rw [preimage_symmDiff,hSlice fP,hSlice fN]]
    exact volume_slice_disagreement hB _ _
  · rw [indicator_of_notMem hy]
    rw [show Prod.mk y ⁻¹' model = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      change (y,v) ∈ model at hv
      rcases (Set.mem_symmDiff.mp hv) with ⟨h,_⟩|⟨h,_⟩
      · exact hy h.1.1
      · exact hy h.1.1,measure_empty]


private def coordinates : Domain ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1.1,p.1.2,p.2]
  invFun p := ((p 0,p 1),p 2)
  left_inv p := by simp
  right_inv p := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' a p := by ext i; fin_cases i <;> rfl

private def sampleLinear (s h : ℝ) : Domain →ₗ[ℝ] Domain where
  toFun p := ((s*p.1.1,s*p.1.1+h*p.2),s*p.1.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp <;> ring

private theorem sampleLinear_det (s h : ℝ) :
    LinearMap.det (sampleLinear s h) = -(s^2*h) := by
  let basis := Module.Basis.ofEquivFun coordinates
  rw [← LinearMap.det_toMatrix basis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, basis, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun,
    coordinates, sampleLinear]
  ring

def sampleMap (t d m : ℝ) (p : Domain) : Domain :=
  ((m+t*d*p.1.1,m+t*d*p.1.1+t^2*d*p.2),t*d*p.1.2)

private theorem sample_eq (t d m : ℝ) (p : Domain) :
    sampleMap t d m p = ((m,m),0)+sampleLinear (t*d) (t^2*d) p := by
  ext <;> simp [sampleMap,sampleLinear] <;> ring

private theorem sample_image_volume {t d m : ℝ} (ht : 0 < t) (hd : 0 < d)
    (S : Set Domain) :
    volume (sampleMap t d m '' S) = ENNReal.ofReal (t^4*d^3)*volume S := by
  letI : (volume : Measure Domain).IsAddHaarMeasure :=
    show (((volume : Measure ℝ).prod volume).prod volume).IsAddHaarMeasure from inferInstance
  have hImage : sampleMap t d m '' S =
      (fun p : Domain => ((m,m),0)+p) '' (sampleLinear (t*d) (t^2*d) '' S) := by
    rw [Set.image_image]
    congr 1
    funext p
    exact sample_eq t d m p
  have translate (X : Set Domain) :
      (fun p : Domain => ((m,m),0)+p) '' X =
        (fun p : Domain => -((m,m),0)+p) ⁻¹' X := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change -((m,m),0)+(((m,m),0)+q) ∈ X
      rwa [neg_add_cancel_left]
    · intro hp
      refine ⟨-((m,m),0)+p,hp,?_⟩
      abel
  rw [hImage,translate,measure_preimage_add,Measure.addHaar_image_linearMap, sampleLinear_det,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (t*d)^2*(t^2*d))]
  congr 2
  ring


private theorem sample_gate_image
    {rho t w d m Q E ell : ℝ} {region : Set Domain} (ht : 0 < t) (hd : 0 < d)
    (dir : ℝ × ℝ)
    (hFeasible : ∀ p ∈ region, let z := sampleMap t d m p;
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) :
    let cut := Q+t^2*E+t^4*d^2*ell
    let gate := contactSamples (contactHessian rho (t,w)) dir cut
    let invP (b : ℝ) := Real.arcsin (t*b)
    let invN (b : ℝ) := Real.pi-invP b
    let read (angle : ℝ → ℝ) (p : Domain) :=
      let z := sampleMap t d m p
      (contactHessian rho (t,w) (depths (t,z.1),angleDirection dir (angle z.2))
        -(Q+t^2*E))/(t^4*d^2)
    ((branchGate t invP gate ∆ branchGate t invN gate) ∩ sampleMap t d m '' region) =
      sampleMap t d m '' ((region ∩ {p | read invP p < ell}) ∆ (region ∩ {p | read invN p < ell})) := by
  intro cut gate invP invN read
  have hScale : 0 < t^4*d^2 := by positivity
  have hEq (z : ℝ × ℝ) : restoredDepth t z = depths (t,z) := by
    ext <;> dsimp [restoredDepth,depths] <;> ring
  have hOne (angle : ℝ → ℝ) (p : Domain) (hp : p ∈ region) :
      sampleMap t d m p ∈ branchGate t angle gate ↔
        p ∈ region ∩ {p | read angle p < ell} := by
    let z := sampleMap t d m p
    obtain ⟨hz,hb⟩ := hFeasible p hp
    change (|t*z.2| < 1 ∧ restoredDepth t z.1 ∈ depthTriangle 1 ∧
      contactHessian rho (t,w) (restoredDepth t z.1,angleDirection dir (angle z.2)) < cut) ↔
      (p ∈ region ∧ (contactHessian rho (t,w) (depths (t,z.1),angleDirection dir (angle z.2))
        -(Q+t^2*E))/(t^4*d^2) < ell)
    change |t*z.2| < 1 at hb
    change depths (t,z.1) ∈ depthTriangle 1 at hz
    rw [hEq]
    simp only [hb,hz,hp,true_and,div_lt_iff₀ hScale]
    dsimp only [cut]
    simp only [sub_lt_iff_lt_add,add_comm,add_left_comm,add_assoc,mul_comm ell]
  ext z
  constructor
  · rintro ⟨hz,⟨p,hp,rfl⟩⟩
    refine ⟨p,?_,rfl⟩
    simpa only [Set.mem_symmDiff,hOne invP p hp,hOne invN p hp] using hz
  · rintro ⟨p,hp,rfl⟩
    have hBox : p ∈ region := by
      rcases Set.mem_symmDiff.mp hp with ⟨h,_⟩|⟨h,_⟩
      · exact h.1
      · exact h.1
    refine ⟨?_,⟨p,hBox,rfl⟩⟩
    simpa only [Set.mem_symmDiff,hOne invP p hBox,hOne invN p hBox] using hp


/-- Transfer the model comparison to a feasible region containing both model gates. -/
theorem actual_box_error_on_subregion
    {rho t w d m Q E ell B a η : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hB : 0 ≤ B) (ha : 0 < a) (hη : 0 ≤ η)
    (dir : ℝ × ℝ) {fP fN : ℝ × ℝ → ℝ} (hP₀ : Measurable fP) (hN₀ : Measurable fN)
    {boundP boundN : ℝ} (hBoundP : 0 ≤ boundP) (hBoundN : 0 ≤ boundN)
    (hStripP : volume (box B ∩ {p : Domain | |fP p.1 - 2*a*p.2 - ell| ≤ η}) ≤ ENNReal.ofReal boundP)
    (hStripN : volume (box B ∩ {p : Domain | |fN p.1 - 2*a*p.2 - ell| ≤ η}) ≤ ENNReal.ofReal boundN)
    {region : Set Domain} (hRegion : region ⊆ box B)
    (supportP : sublevel B ell (fun p => fP p.1 - 2*a*p.2) ⊆ region)
    (supportN : sublevel B ell (fun p => fN p.1 - 2*a*p.2) ⊆ region)
    (hFeasible : ∀ p ∈ region, let z := sampleMap t d m p;
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) :
    let gate := contactSamples (contactHessian rho (t,w)) dir (Q+t^2*E+t^4*d^2*ell)
    let invP (b : ℝ) := Real.arcsin (t*b)
    let invN (b : ℝ) := Real.pi-invP b
    let read (angle : ℝ → ℝ) (p : Domain) :=
      let z := sampleMap t d m p
      (contactHessian rho (t,w) (depths (t,z.1),angleDirection dir (angle z.2))
        -(Q+t^2*E))/(t^4*d^2)
    (∀ p ∈ box B, read invP p < ell ∨ read invN p < ell → p ∈ region) →
    (∀ p ∈ region, |read invP p-(fP p.1-2*a*p.2)| ≤ η) →
    (∀ p ∈ region, |read invN p-(fN p.1-2*a*p.2)| ≤ η) →
    branchGate t invP gate ∩ sampleMap t d m '' box B =
      branchGate t invP gate ∩ sampleMap t d m '' region ∧
    branchGate t invN gate ∩ sampleMap t d m '' box B =
      branchGate t invN gate ∩ sampleMap t d m '' region ∧
      |volume.real ((branchGate t invP gate ∆ branchGate t invN gate) ∩
        sampleMap t d m '' region)/(t^4*d^3) -
        (∫⁻ y in baseBox B, ENNReal.ofReal
          |clip B ((fP y-ell)/(2*a))-clip B ((fN y-ell)/(2*a))|).toReal| ≤
      boundP + boundN := by
  classical
  intro gate invP invN read supportActual hPlus hMinus
  let hybrid (e₀ : ℝ × ℝ → ℝ) (e : Domain → ℝ) (p : Domain) :=
    if p ∈ region then e p else e₀ p.1-2*a*p.2
  have hybrid_error (e₀ : ℝ × ℝ → ℝ) (e : Domain → ℝ)
      (h : ∀ p ∈ region, |e p-(e₀ p.1-2*a*p.2)| ≤ η) :
      ∀ p ∈ box B, |hybrid e₀ e p-(e₀ p.1-2*a*p.2)| ≤ η := by
    intro p hp
    by_cases hr : p ∈ region
    · simpa only [hybrid,ite_eq_left hr] using h p hr
    · simpa only [hybrid,ite_eq_right hr,sub_self,abs_zero] using hη
  have hybrid_sublevel (e₀ : ℝ × ℝ → ℝ) (e : Domain → ℝ)
      (h : sublevel B ell (fun p => e₀ p.1-2*a*p.2) ⊆ region) :
      sublevel B ell (hybrid e₀ e) = region ∩ {p | e p < ell} := by
    ext p
    by_cases hr : p ∈ region
    · simp [sublevel,hybrid,hr,hRegion hr]
    · have hn : ¬ (p ∈ box B ∧ e₀ p.1-2*a*p.2 < ell) := fun hh => hr (h hh)
      simp [sublevel,hybrid,hr,hn]
  let actual := (region ∩ {p | read invP p < ell}) ∆ (region ∩ {p | read invN p < ell})
  let model := sublevel B ell (fun p => fP p.1-2*a*p.2) ∆
    sublevel B ell (fun p => fN p.1-2*a*p.2)
  have h := box_disagreement_from_strips (ell := ell) hB ha hBoundP hBoundN hStripP hStripN
    (hybrid_error fP (read invP) hPlus) (hybrid_error fN (read invN) hMinus)
  dsimp only at h
  rw [hybrid_sublevel fP (read invP) supportP, hybrid_sublevel fN (read invN) supportN] at h
  change |volume.real actual-volume.real model| ≤ boundP + boundN at h
  have hImageRegion := sample_gate_image (rho := rho) (w := w) (Q := Q)
    (E := E) (ell := ell) (region := region) ht hd dir hFeasible
  change ((branchGate t invP gate ∆ branchGate t invN gate) ∩ sampleMap t d m '' region) =
    sampleMap t d m '' actual at hImageRegion
  have restrict (angle : ℝ → ℝ)
      (hSupport : ∀ p ∈ box B, read angle p < ell → p ∈ region) :
      branchGate t angle gate ∩ sampleMap t d m '' box B =
        branchGate t angle gate ∩ sampleMap t d m '' region := by
    apply le_antisymm
    · rintro z ⟨hz,⟨p,hp,rfl⟩⟩
      refine ⟨hz,p,hSupport p hp ?_,rfl⟩
      change |t*(sampleMap t d m p).2| < 1 ∧
        restoredDepth t (sampleMap t d m p).1 ∈ depthTriangle 1 ∧
        contactHessian rho (t,w) (restoredDepth t (sampleMap t d m p).1,
          angleDirection dir (angle (sampleMap t d m p).2)) < Q+t^2*E+t^4*d^2*ell at hz
      have hDepth : restoredDepth t (sampleMap t d m p).1 =
          depths (t,(sampleMap t d m p).1) := by
        ext <;> dsimp [restoredDepth,depths] <;> ring
      rw [hDepth] at hz
      change (contactHessian rho (t,w) (depths (t,(sampleMap t d m p).1),
        angleDirection dir (angle (sampleMap t d m p).2))-(Q+t^2*E))/(t^4*d^2) < ell
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [hz.2.2])
    · exact inter_subset_inter Subset.rfl (Set.image_mono hRegion)
  refine ⟨restrict invP (fun p hp h => supportActual p hp (Or.inl h)),
    restrict invN (fun p hp h => supportActual p hp (Or.inr h)),?_⟩
  have hModel := model_disagreement_integral (ell := ell) hB ha hP₀ hN₀
  change volume model = _ at hModel
  rw [hImageRegion,Measure.real,sample_image_volume ht hd,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_comm (t^4*d^3),
    mul_div_cancel_right₀ _ (by positivity : t^4*d^3 ≠ 0),← hModel]
  exact h

theorem actual_box_error_from_strips
    {rho t w d m Q E ell B a η : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hB : 0 ≤ B) (ha : 0 < a)
    (dir : ℝ × ℝ) {fP fN : ℝ × ℝ → ℝ} (hP₀ : Measurable fP) (hN₀ : Measurable fN)
    {boundP boundN : ℝ} (hBoundP : 0 ≤ boundP) (hBoundN : 0 ≤ boundN)
    (hStripP : volume (box B ∩ {p : Domain | |fP p.1 - 2*a*p.2 - ell| ≤ η}) ≤ ENNReal.ofReal boundP)
    (hStripN : volume (box B ∩ {p : Domain | |fN p.1 - 2*a*p.2 - ell| ≤ η}) ≤ ENNReal.ofReal boundN)
    (hFeasible : ∀ p ∈ box B, let z := sampleMap t d m p;
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) :
    let gate := contactSamples (contactHessian rho (t,w)) dir (Q+t^2*E+t^4*d^2*ell)
    let invP (b : ℝ) := Real.arcsin (t*b)
    let invN (b : ℝ) := Real.pi-invP b
    let read (angle : ℝ → ℝ) (p : Domain) :=
      let z := sampleMap t d m p
      (contactHessian rho (t,w) (depths (t,z.1),angleDirection dir (angle z.2))
        -(Q+t^2*E))/(t^4*d^2)
    (∀ p ∈ box B, |read invP p-(fP p.1-2*a*p.2)| ≤ η) →
    (∀ p ∈ box B, |read invN p-(fN p.1-2*a*p.2)| ≤ η) →
      |volume.real ((branchGate t invP gate ∆ branchGate t invN gate) ∩
        sampleMap t d m '' box B)/(t^4*d^3) -
        (∫⁻ y in baseBox B, ENNReal.ofReal
          |clip B ((fP y-ell)/(2*a))-clip B ((fN y-ell)/(2*a))|).toReal| ≤
      boundP + boundN := by
  intro gate invP invN read hPlus hMinus
  by_cases hη : 0 ≤ η
  · exact (actual_box_error_on_subregion ht hd hB ha hη dir hP₀ hN₀
      hBoundP hBoundN hStripP hStripN Subset.rfl (fun _ h => h.1) (fun _ h => h.1)
      hFeasible (fun _ hp _ => hp) hPlus hMinus).2.2
  · have hZero : ((0, 0), 0) ∈ box B := by
      exact ⟨⟨⟨by linarith, hB⟩, ⟨by linarith, hB⟩⟩, ⟨le_rfl, hB⟩⟩
    exact (hη ((abs_nonneg _).trans (hPlus _ hZero))).elim

theorem actual_box_volume_error
    {rho t w d m Q E ell B a η : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hB : 0 ≤ B) (ha : 0 < a) (hη : 0 ≤ η)
    (dir : ℝ × ℝ) {fP fN : ℝ × ℝ → ℝ} (hP₀ : Measurable fP) (hN₀ : Measurable fN)
    (hFeasible : ∀ p ∈ box B, let z := sampleMap t d m p;
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) :
    let gate := contactSamples (contactHessian rho (t,w)) dir (Q+t^2*E+t^4*d^2*ell)
    let invP (b : ℝ) := Real.arcsin (t*b)
    let invN (b : ℝ) := Real.pi-invP b
    let read (angle : ℝ → ℝ) (p : Domain) :=
      let z := sampleMap t d m p
      (contactHessian rho (t,w) (depths (t,z.1),angleDirection dir (angle z.2))
        -(Q+t^2*E))/(t^4*d^2)
    (∀ p ∈ box B, |read invP p-(fP p.1-2*a*p.2)| ≤ η) →
    (∀ p ∈ box B, |read invN p-(fN p.1-2*a*p.2)| ≤ η) →
      |volume.real ((branchGate t invP gate ∆ branchGate t invN gate) ∩
        sampleMap t d m '' box B)/(t^4*d^3) -
        (∫⁻ y in baseBox B, ENNReal.ofReal
          |clip B ((fP y-ell)/(2*a))-clip B ((fN y-ell)/(2*a))|).toReal| ≤
      8*B^2*η/a := by
  intro gate invP invN read hPlus hMinus
  have hc : 0 < 2*a := by positivity
  have hEach : 0 ≤ 2*η/(2*a)*(4*B^2) := by positivity
  have hBound := actual_box_error_from_strips (ell := ell) ht hd hB ha dir hP₀ hN₀ hEach hEach
    (volume_strip_le (ell := ell) hP₀ hB hc hη) (volume_strip_le (ell := ell) hN₀ hB hc hη) hFeasible hPlus hMinus
  refine hBound.trans_eq ?_
  ring

theorem quadratic_coercivity {A G L u b : ℝ} (hG : 0 < G) :
    min A (G / 2) * (u ^ 2 + b ^ 2) ≤ A * u ^ 2 + G * b ^ 2 - L * b + L ^ 2 / (2 * G) := by
  have hu := mul_le_mul_of_nonneg_right (min_le_left A (G / 2)) (sq_nonneg u)
  have hb := mul_le_mul_of_nonneg_right (min_le_right A (G / 2)) (sq_nonneg b)
  have hs : 0 ≤ G / 2 * b ^ 2 - L * b + L ^ 2 / (2 * G) := by
    apply (le_of_mul_le_mul_right ?_ (show 0 < 2 * G by positivity))
    field_simp
    nlinarith only [sq_nonneg (G*b-L)]
  nlinarith only [hu, hb, hs]


theorem quadratic_strip_linear_base
    {A G L c ell Λ : ℝ} (hA : 0 < A) (hG : 0 < G) (hc : 0 < c) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B η : ℝ}, 1 ≤ B → 0 ≤ η → η ≤ Λ * B →
      volume (box B ∩ {p : Domain |
        |A * p.1.1 ^ 2 + G * p.1.2 ^ 2 - L * p.1.2 - c * p.2 - ell| ≤ η}) ≤
        ENNReal.ofReal (C * B * η) := by
  let m := min A (G / 2)
  let K := L ^ 2 / (2 * G)
  let D := (c + |ell| + Λ + K) / m
  let f (z : ℝ × ℝ) := A * z.1 ^ 2 + G * z.2 ^ 2 - L * z.2
  have hm : 0 < m := lt_min hA (by positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨8 * D / c, by positivity, ?_⟩
  intro B η hB hη hηB
  have hBn : 0 ≤ B := by linarith
  let R := Real.sqrt (D * B)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = D * B := Real.sq_sqrt (by positivity)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hCoercive : ∀ z : ℝ × ℝ, m * (z.1 ^ 2 + z.2 ^ 2) ≤ f z + K :=
    fun _ => quadratic_coercivity hG
  have hSize : c * B + ell + η + K ≤ m * R ^ 2 := by
    rw [hR2]
    have hEq : m * (D * B) = (c + |ell| + Λ + K) * B := by
      dsimp only [D]
      field_simp
    rw [hEq]
    have hGrow := mul_le_mul_of_nonneg_left hB (show 0 ≤ |ell| + K by positivity)
    nlinarith only [hGrow, le_abs_self ell, hηB]
  change volume (box B ∩ {p : Domain | |f p.1 - c * p.2 - ell| ≤ η}) ≤ _
  have hProjection : ∀ p ∈ box B ∩ {p : Domain | |f p.1 - c * p.2 - ell| ≤ η}, p.1 ∈ baseBox R := by
    rintro ⟨x,v⟩ hp
    have hv : v ≤ B := hp.1.2.2
    have hBand : |f x - c * v - ell| ≤ η := hp.2
    have hfUpper := (abs_le.mp hBand).2
    have hsq : x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [hCoercive x, mul_le_mul_of_nonneg_left hv hc.le, hfUpper, hSize]
    have hFirst : |x.1| ≤ R := by
      have hx : x.1 ^ 2 ≤ R ^ 2 := by linarith only [hsq, sq_nonneg x.2]
      exact abs_le_of_sq_le_sq hx hR
    have hSecond : |x.2| ≤ R := by
      have hx : x.2 ^ 2 ≤ R ^ 2 := by linarith only [hsq, sq_nonneg x.1]
      exact abs_le_of_sq_le_sq hx hR
    exact ⟨abs_le.mp hFirst, abs_le.mp hSecond⟩
  refine (volume_strip_with_projection hf hc hR hProjection).trans_eq ?_
  congr 1
  rw [hR2]
  ring



open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume

/-- The actual signed-chart volume on a bounded rescaled box is the clipped model
integral in the limit, with a quantitative estimate in terms of the two energy errors. -/
theorem actual_reflected_box_volume :
    let readH (cn : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, sample, direction) := cn
      lineHessian (normalizeCost 1 0 weight cap) sample direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
      let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
      let H := 5*anchorScaleCoefficient rho 1
      let D := radialCoefficient rho rho 1
      let a := H*D/(H+D)
      let G := jointSeparation rho (0,k,k)
      let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
        readH (capAt rho p,p.1^5,y.1,y.2)
      let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
      ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
        (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
          ∃ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) ∧
            ∀ z ∈ cappedUnitDirections, energy (t,w) z = Q (t,w) →
              z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ B > 0, ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧
          ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            let I := Icc (k-R) (k+R)
            ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
              (∀ r ∈ I, E r = E m → r = m) ∧
              ∀ ell : ℝ,
                let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
                let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
                let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
                let V := volume.real ((plus ∆ minus) ∩ sampleMap t d m '' box B)/(t^4*d^3)
                let fP (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2-4*k*a*z.2
                let fN (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2+4*k*a*z.2
                let M := (∫⁻ z in baseBox B, ENNReal.ofReal
                  |clip B ((fP z-ell)/(2*a))-clip B ((fN z-ell)/(2*a))|).toReal
                let read (angle : ℝ → ℝ) (p : Domain) :=
                  let z := sampleMap t d m p
                  (energy (t,w) (depths (t,z.1),angleDirection y.2 (angle z.2))
                    -(Q (t,w)+t^2*E m))/(t^4*d^2)
                (∀ η ≥ 0,
                  (∀ p ∈ box B, |read (fun b => Real.arcsin (t*b)) p-(fP p.1-2*a*p.2)| ≤ η) →
                  (∀ p ∈ box B, |read (fun b => Real.pi-Real.arcsin (t*b)) p-(fN p.1-2*a*p.2)| ≤ η) →
                    |V-M| ≤ 8*B^2*η/a) ∧ |V-M| < ε := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨_,_,_,hD,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by
    dsimp [H]
    obtain ⟨_,hA,_,_,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
    positivity
  have ha : 0 < a := by dsimp [a,D]; positivity
  obtain ⟨W,R,T,h0,hW,hR,hT,hClass,hUniform⟩ := D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit.actual_reflected_face_limit hRoot
  refine ⟨W,R,T,h0,hW,hR,hT,hClass,?_⟩
  intro B hB ε hε
  let C := 8*B^2/a
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let tolerance := ε/(C+1)
  have hTol : 0 < tolerance := by dsimp [tolerance]; positivity
  obtain ⟨δ,hδ,hδT,hLocal⟩ := hUniform B hB tolerance hTol
  refine ⟨δ,hδ,hδT,?_⟩
  intro t w ht htt hww hw y hy hVal x d E I
  obtain ⟨m,hm,hMin,hUnique,hProof⟩ := hLocal t w ht htt hww hw y hy hVal
  refine ⟨m,hm,hMin,hUnique,?_⟩
  have hd : 0 < d := sub_pos.mpr hw
  have hFeasible : ∀ p ∈ box B, let z := sampleMap t d m p;
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1 := by
    intro p hp
    rcases p with ⟨⟨u,b⟩,v⟩
    have hu : |u| ≤ B := abs_le.mpr hp.1.1
    have hv : |v| ≤ B := (abs_of_nonneg hp.2.1) ▸ hp.2.2
    have hb : |b| ≤ B := abs_le.mpr hp.1.2
    obtain ⟨hz,hb',_,_⟩ := hProof u v b hu hv hb hp.2.1
    exact ⟨hz,hb'⟩
  intro ell gate plus minus V fP fN M read
  have hP₀ : Measurable fP := by dsimp [fP]; fun_prop
  have hN₀ : Measurable fN := by dsimp [fN]; fun_prop
  have hBound := fun η hη => actual_box_volume_error
    (rho := rho) (w := w) (Q := Q (t,w)) (E := E m) (ell := ell) (η := η)
    ht hd hB.le ha hη y.2 hP₀ hN₀ hFeasible
  refine ⟨hBound,?_⟩
  have heP : ∀ p ∈ box B, |read (fun b => Real.arcsin (t*b)) p-(fP p.1-2*a*p.2)| ≤ tolerance := by
    intro p hp
    rcases p with ⟨⟨u,b⟩,v⟩
    have hu : |u| ≤ B := abs_le.mpr hp.1.1
    have hv : |v| ≤ B := (abs_of_nonneg hp.2.1) ▸ hp.2.2
    have hb : |b| ≤ B := abs_le.mpr hp.1.2
    have h := (hProof u v b hu hv hb hp.2.1).2.2.1.le
    have hForm : fP (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2-4*k*a*b := by
      dsimp [fP]
      ring
    rw [show fP ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
    exact h
  have heN : ∀ p ∈ box B, |read (fun b => Real.pi-Real.arcsin (t*b)) p-(fN p.1-2*a*p.2)| ≤ tolerance := by
    intro p hp
    rcases p with ⟨⟨u,b⟩,v⟩
    have hu : |u| ≤ B := abs_le.mpr hp.1.1
    have hv : |v| ≤ B := (abs_of_nonneg hp.2.1) ▸ hp.2.2
    have hb : |b| ≤ B := abs_le.mpr hp.1.2
    have h := (hProof u v b hu hv hb hp.2.1).2.2.2.le
    have hForm : fN (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2+4*k*a*b := by
      dsimp [fN]
      ring
    rw [show fN ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
    exact h
  have hStrict : C*tolerance < ε := by
    have h := (div_mul_cancel₀ ε (by positivity : C+1 ≠ 0))
    change tolerance*(C+1) = ε at h
    linarith only [h,hTol]
  exact (hBound tolerance hTol.le heP heN).trans_lt
    (show 8*B^2*tolerance/a < ε by
      rw [show 8*B^2*tolerance/a = C*tolerance by dsimp [C]; ring]
      exact hStrict)



end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume
