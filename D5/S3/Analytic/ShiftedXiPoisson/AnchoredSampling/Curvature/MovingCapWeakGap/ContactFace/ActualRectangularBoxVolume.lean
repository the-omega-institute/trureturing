/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualRectangularBoxVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualRectangularBoxVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Localization and uniform volume error on feasible reflected boxes. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualRectangularBoxVolume

noncomputable section

open Set MeasureTheory Filter
open scoped Topology
open scoped ENNReal symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open QuarticDepthInfima FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry

private theorem quadratic_model_sublevels_localized
    {A G c ell L allowance : ℝ}
    (hA : 0 < A) (hG : 0 < G) (hc : 0 < c) (hAllowance : 0 ≤ allowance) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ B : ℝ, 1 ≤ B → ∀ L' : ℝ, |L'| ≤ |L| →
      sublevel B (ell+allowance*B) (fun p => A*p.1.1^2+G*p.1.2^2-L'*p.1.2-c*p.2) ⊆
        baseBox (R*Real.sqrt B) ×ˢ Icc 0 B := by
  let m := min A (G/2)
  let K := L^2/(2*G)
  have hm : 0 < m := lt_min hA (by positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let D := (c+|ell|+K+allowance+1)/m
  have hD : 0 < D := by dsimp [D]; positivity
  let R := Real.sqrt (max 1 D)
  refine ⟨R, by simpa only [Real.sqrt_one] using
    Real.sqrt_le_sqrt (le_max_left 1 D),?_⟩
  intro B hB L' hL p hp
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hV : p.2 ≤ B := hp.1.2.2
  have hE : A*p.1.1^2+G*p.1.2^2-L'*p.1.2-c*p.2 < ell+allowance*B := hp.2
  have hQuad := quadratic_coercivity (A := A) (G := G) (L := L') (u := p.1.1)
    (b := p.1.2) hG
  have hK' : L'^2/(2*G) ≤ K := by
    dsimp [K]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr hL) (by positivity)
  have hStep := mul_le_mul_of_nonneg_left hV hc.le
  have hScale := mul_le_mul_of_nonneg_left hB (show 0 ≤ |ell|+K+1 by positivity)
  have hBook : (c+|ell|+K+allowance+1)*B ≤ m*((R*Real.sqrt B)^2) := by
    rw [mul_pow,Real.sq_sqrt hB₀,Real.sq_sqrt (hD.le.trans (le_max_right 1 D))]
    have hDB := mul_le_mul_of_nonneg_right (le_max_right 1 D) hB₀
    calc
      _ = m*(D*B) := by dsimp [D]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hDB hm.le
  have hSquare : p.1.1^2+p.1.2^2 ≤ (R*Real.sqrt B)^2 := by
    apply le_of_mul_le_mul_left _ hm
    dsimp only [m,K] at hQuad hK' hScale hBook
    apply le_trans _ hBook
    nlinarith only [hQuad,hK',hStep,hScale,hE,le_abs_self ell]
  have hR' : 0 ≤ R*Real.sqrt B := by dsimp [R]; positivity
  exact ⟨⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith only [hSquare,sq_nonneg p.1.2]) hR'),
    abs_le.mp (abs_le_of_sq_le_sq (by nlinarith only [hSquare,sq_nonneg p.1.1]) hR')⟩,hp.1.2⟩

private theorem normalized_error_for_growing_width
    {e B V M K C L : ℝ} (hB : 1 ≤ B)
    (hComp : |V-M| ≤ L*(e*B^2*Real.sqrt B))
    (hModel : |M-K*(Real.sqrt B)^3| ≤ C*Real.sqrt B) :
    |V/(Real.sqrt B)^3-K| ≤ C*B⁻¹ + L*(e*B) := by
  have hBpos := zero_lt_one.trans_le hB
  let s := Real.sqrt B
  have hs : 0 < s := Real.sqrt_pos.mpr hBpos
  have hss : s^2 = B := Real.sq_sqrt hBpos.le
  have hTriangle : |V-K*s^3| ≤ L*(e*B^2*s)+C*s := by
    rw [show V-K*s^3 = (V-M)+(M-K*s^3) by ring]
    exact (abs_add_le ..).trans (add_le_add hComp hModel)
  change |V/s^3-K| ≤ _
  rw [div_sub' (pow_ne_zero _ hs.ne'),mul_comm (s^3) K,abs_div,abs_of_pos (pow_pos hs _)]
  apply (div_le_iff₀ (pow_pos hs _)).mpr
  refine hTriangle.trans_eq ?_
  have hs3 : s^3 = B*s := by rw [← hss]; ring
  rw [hs3]
  calc
    _ = (C*(B⁻¹*B))*s + L*(e*B^2*s) := by rw [inv_mul_cancel₀ hBpos.ne',mul_one]; ring
    _ = _ := by ring


theorem actual_rectangular_volume_bound :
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
      ∃ (W : ℝ → ℝ) (R T K : ℝ),
        W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧ 0 ≤ K ∧
        (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
          ∃ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) ∧
            ∀ z ∈ cappedUnitDirections, energy (t,w) z = Q (t,w) →
              z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∃ δ > 0, δ ≤ T ∧
        ∀ ell : ℝ, ∃ Rbox > 0, ∃ C ≥ 0, ∃ L ≥ 0, ∃ B₀ ≥ 1,
          ∀ t w width : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          B₀ ≤ width → (t+|w-k|)*width < 1 →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            let I := Icc (k-R) (k+R)
            let e := t+|w-k|
            let region := baseBox (Rbox*Real.sqrt width) ×ˢ Icc 0 width
            ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
              (∀ r ∈ I, E r = E m → r = m) ∧
              (∀ p ∈ box width, let z := sampleMap t d m p;
                depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) ∧
              (∀ level : ℝ, level ≤ ell+K*width →
                sublevel width level (fun p => (H+D)*p.1.1^2+G*p.1.2^2-4*k*a*p.1.2-2*a*p.2) ⊆ region ∧
                sublevel width level (fun p => (H+D)*p.1.1^2+G*p.1.2^2+4*k*a*p.1.2-2*a*p.2) ⊆ region) ∧
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
              let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
              let whole := (plus ∆ minus) ∩ sampleMap t d m '' box width
              let restricted := (plus ∆ minus) ∩ sampleMap t d m '' region
              let V := volume.real whole
              plus ∩ sampleMap t d m '' box width = plus ∩ sampleMap t d m '' region ∧
              minus ∩ sampleMap t d m '' box width = minus ∩ sampleMap t d m '' region ∧
              whole = restricted ∧
              |V/(t^4*d^3*(Real.sqrt width)^3) -
                16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt (H+D))| ≤ C*width⁻¹ + L*(e*width) := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨hρ,hA,_,hD,hk,_,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    have hGeometry := mem_of_mem_nhds (variable_depth_geometry hρ hk)
    simpa [G, capSep, movingCap] using hGeometry.2.2

  obtain ⟨W,R,T,K,h0,hW,hR,hT,hK,hClass,δ₀,hδ₀,hδT,hUniform⟩ :=
    actual_reflected_face_rate hRoot
  refine ⟨W,R,T,K,h0,hW,hR,hT,hK,hClass,δ₀,hδ₀,hδT,?_⟩
  intro ell
  obtain ⟨Rbox,hRbox,hSupport⟩ := quadratic_model_sublevels_localized
    (ell := ell) (L := 4*k*a) (add_pos hH hD) hG (show 0 < 2*a by positivity) hK
  let L0 := K*Rbox
  have hL0 : 0 ≤ L0 := mul_nonneg hK (zero_le_one.trans hRbox)
  refine ⟨Rbox,zero_lt_one.trans_le hRbox,?_⟩
  obtain ⟨B₀,_,C,hC,hModel⟩ := growing_model_mass (ell := ell) (add_pos hH hD) hG ha hk
  obtain ⟨Cp,hCp,hStripP⟩ := quadratic_strip_linear_base (L := 4*k*a) (ell := ell)
    (add_pos hH hD) hG (show 0 < 2*a by positivity) hL0
  obtain ⟨Cn,hCn,hStripN⟩ := quadratic_strip_linear_base (L := -(4*k*a)) (ell := ell)
    (add_pos hH hD) hG (show 0 < 2*a by positivity) hL0
  let L := (Cp+Cn)*L0
  refine ⟨C,hC,L,by dsimp [L]; positivity,max 1 (max B₀ (Rbox^2)),le_max_left ..,?_⟩
  intro t w width ht htδ hwδ hw hWidth hFitWidth y hy hQ x d E I e region
  have hwidth : 1 ≤ width := (le_max_left ..).trans hWidth
  have hB₀ : B₀ ≤ width := ((le_max_left ..).trans (le_max_right ..)).trans hWidth
  have hR2 : Rbox^2 ≤ width := ((le_max_right ..).trans (le_max_right ..)).trans hWidth
  have hWidthHorizontal : Rbox*Real.sqrt width ≤ width := by
    have hS := Real.sq_sqrt ((zero_le_one : (0:ℝ) ≤ 1).trans hwidth)
    have hRW : Rbox ≤ Real.sqrt width := le_of_sq_le_sq (hR2.trans_eq hS.symm) (Real.sqrt_nonneg _)
    nth_rw 2 [← hS]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hRW (Real.sqrt_nonneg _)
  have hSubset : region ⊆ box width := by
    rintro ⟨⟨u,b⟩,v⟩ h
    change (⟨(u,b),v⟩ : Domain) ∈ box width
    exact ⟨⟨abs_le.mp ((abs_le.mpr h.1.1).trans hWidthHorizontal),
      abs_le.mp ((abs_le.mpr h.1.2).trans hWidthHorizontal)⟩,h.2⟩
  have hHorizontal : 1 ≤ Rbox*Real.sqrt width := by
    have hS : 1 ≤ Real.sqrt width := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hwidth
    exact one_le_mul_of_one_le_of_one_le hRbox hS
  obtain ⟨m,hm,hMin,hUnique,hEnergy⟩ := hUniform t w width ht htδ hwδ hw hwidth hFitWidth y hy hQ
  have hWide := hEnergy width hwidth le_rfl
  have hNarrow := hEnergy (Rbox*Real.sqrt width) hHorizontal hWidthHorizontal
  have hFit (p : Domain) (hp : p ∈ box width) :
      let z := sampleMap t d m p
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1 := by
    rcases p with ⟨⟨u,b⟩,v⟩
    obtain ⟨hz,hb,_,_⟩ := hWide u v b (abs_le.mpr hp.1.1)
      ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1
    exact ⟨hz,hb⟩
  let fP (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2-4*k*a*z.2
  let fN (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2+4*k*a*z.2
  have hP₀ : Measurable fP := by dsimp [fP]; fun_prop
  have hN₀ : Measurable fN := by dsimp [fN]; fun_prop
  have hd : 0 < d := sub_pos.mpr hw
  let η := L0*(e*width*Real.sqrt width)
  have hScaleBound : η = K*((t+|w-k|)*width*(Rbox*Real.sqrt width)) := by
    dsimp [η,L0,e]
    ring
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hηBound : η ≤ L0*width := by
    have hWidthPos : 0 < width := zero_lt_one.trans_le hwidth
    have hRoot : Real.sqrt width ≤ width := by
      have hS : 1 ≤ Real.sqrt width := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hwidth
      have hSquare := Real.sq_sqrt hWidthPos.le
      nth_rw 2 [← hSquare]
      rw [pow_two]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hS
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hFit : e*Real.sqrt width ≤ 1 :=
      (mul_le_mul_of_nonneg_left hRoot he).trans hFitWidth.le
    calc
      _ = (L0*width)*(e*Real.sqrt width) := by dsimp [η]; ring
      _ ≤ (L0*width)*1 := mul_le_mul_of_nonneg_left hFit (by positivity)
      _ = _ := mul_one _
  have hsp := hStripP hwidth hη hηBound
  have hsn := hStripN hwidth hη hηBound
  have hsn' : volume (box width ∩ {p : Domain | |fN p.1 - 2*a*p.2 - ell| ≤ η}) ≤
      ENNReal.ofReal (Cn * width * η) := by
    simpa only [fN, neg_mul, sub_neg_eq_add] using hsn
  have hSupportP : sublevel width (ell+K*width) (fun p => fP p.1-2*a*p.2) ⊆ region :=
    hSupport width hwidth (4*k*a) le_rfl
  have hSupportN : sublevel width (ell+K*width) (fun p => fN p.1-2*a*p.2) ⊆ region := by
    simpa only [fN, neg_mul, sub_neg_eq_add] using
      hSupport width hwidth (-(4*k*a)) (by rw [abs_neg])
  refine ⟨m,hm,hMin,hUnique,hFit,?_,?_⟩
  · intro level hLevel
    exact ⟨fun _ hp => hSupportP ⟨hp.1,hp.2.trans_le hLevel⟩,
      fun _ hp => hSupportN ⟨hp.1,hp.2.trans_le hLevel⟩⟩
  intro gate plus minus whole restricted V
  have hShift : ell ≤ ell+K*width := le_add_of_nonneg_right (by positivity)
  let invP (β : ℝ) := Real.arcsin (t*β)
  let invN (β : ℝ) := Real.pi-invP β
  let read (angle : ℝ → ℝ) (p : Domain) :=
    let z := sampleMap t d m p
    (energy (t,w) (depths (t,z.1),angleDirection y.2 (angle z.2)) -
      (Q (t,w)+t^2*E m))/(t^4*d^2)
  have hBudget : K*(e*width*width) ≤ K*width := by
    calc
      _ ≤ K*(1*width) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hFitWidth.le (by positivity)) hK
      _ = _ := by rw [one_mul]
  have limitShift {x q : ℝ} (h : |x-q| ≤ K*(e*width*width)) (hx : x < ell) :
      q < ell+K*width := by
    have hq := (neg_le_of_abs_le (h.trans hBudget))
    linarith
  have hActual (p : Domain) (hp : p ∈ box width) :
      read invP p < ell ∨ read invN p < ell → p ∈ region := by
    rcases p with ⟨⟨u,b⟩,v⟩
    obtain ⟨_,_,hpRate,hnRate⟩ := hWide u v b (abs_le.mpr hp.1.1)
      ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1
    have hP : fP (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2-4*k*a*b := by
      dsimp [fP]
      ring
    have hN : fN (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2+4*k*a*b := by
      dsimp [fN]
      ring
    rintro (h | h)
    · apply hSupportP
      refine ⟨hp,?_⟩
      change fP (u,b)-2*a*v < ell+K*width
      rw [hP]
      exact limitShift hpRate h
    · apply hSupportN
      refine ⟨hp,?_⟩
      change fN (u,b)-2*a*v < ell+K*width
      rw [hN]
      exact limitShift hnRate h
  have hCmp := actual_box_error_on_subregion (rho := rho) (w := w) (Q := Q (t,w))
    (E := E m) (ell := ell) (η := η) ht hd
    ((zero_le_one : (0:ℝ) ≤ 1).trans hwidth) ha hη y.2 hP₀ hN₀
    (by positivity) (by positivity) hsp hsn' hSubset
    (fun _ hp => hSupportP ⟨hp.1,hp.2.trans_le hShift⟩)
    (fun _ hp => hSupportN ⟨hp.1,hp.2.trans_le hShift⟩)
    (fun p hp => hFit p (hSubset hp)) hActual
  have hCompared :
      plus ∩ sampleMap t d m '' box width = plus ∩ sampleMap t d m '' region ∧
      minus ∩ sampleMap t d m '' box width = minus ∩ sampleMap t d m '' region ∧
      |volume.real restricted/(t^4*d^3)-modelMass width (H+D) G a k ell| ≤
        Cp*width*η+Cn*width*η := by
    refine hCmp ?_ ?_
    · rintro ⟨⟨u,b⟩,v⟩ hp
      have he := (hNarrow u v b (abs_le.mpr hp.1.1)
        ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1).2.2.1
      have hForm : fP (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2-4*k*a*b := by
        dsimp [fP]
        ring
      rw [show fP ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
      rw [hScaleBound]
      exact he
    · rintro ⟨⟨u,b⟩,v⟩ hp
      have he := (hNarrow u v b (abs_le.mpr hp.1.1)
        ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1).2.2.2
      have hForm : fN (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2+4*k*a*b := by
        dsimp [fN]
        ring
      rw [show fN ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
      rw [hScaleBound]
      exact he

  obtain ⟨hPlusEq,hMinusEq,hError⟩ := hCompared
  have hEquality : whole = restricted := by
    dsimp only [whole,restricted]
    rw [Set.inter_symmDiff_distrib_right, Set.inter_symmDiff_distrib_right, hPlusEq, hMinusEq]
  refine ⟨hPlusEq,hMinusEq,hEquality,?_⟩
  change |V / (t^4*d^3*(Real.sqrt width)^3) - _| ≤ C*width⁻¹ + L*(e*width)
  rw [← div_div]
  change |(volume.real whole / (t^4*d^3)) / (Real.sqrt width)^3 - _| ≤ _
  rw [hEquality]
  apply normalized_error_for_growing_width hwidth
    (M := modelMass width (H+D) G a k ell) (L := (Cp+Cn)*L0) (C := C)
  · convert hError using 1
    dsimp [η]
    ring
  · exact hModel width hB₀

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualRectangularBoxVolume
