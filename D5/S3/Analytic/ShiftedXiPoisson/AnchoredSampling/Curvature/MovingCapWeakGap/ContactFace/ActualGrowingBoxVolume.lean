/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualGrowingBoxVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualGrowingBoxVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: A common growing box for the reflected Hessian volume limit. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume

/-! The reflected Hessian volume limit on feasible boxes with a common divergent width. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualGrowingBoxVolume

open Set MeasureTheory
open scoped ENNReal symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open QuarticDepthInfima FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
  (variable_depth_geometry)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume


private theorem growing_width {k T : ℝ} (W : ℝ → ℝ)
    (P : ℕ → ℝ → ℝ → Prop)
    (hP : ∀ n : ℕ, 0 < n → ∃ δ > 0, δ ≤ T ∧
      ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w → P n t w) :
    ∃ B : ℝ → ℝ → ℕ, (∀ t w, 0 < B t w) ∧
      (∀ N : ℕ, ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          N ≤ B t w ∧ P (B t w) t w) := by
  classical
  choose δ hδ hδT hValid using hP
  let valid (t w : ℝ) (n : ℕ) : Prop :=
    ∃ hn : 0 < n, t < δ n hn ∧ |w-k| < δ n hn
  let B (t w : ℝ) := max 1 (Nat.findGreatest (valid t w) ⌈t⁻¹⌉₊)
  refine ⟨B, fun t w => (Nat.zero_lt_succ 0).trans_le (le_max_left ..), ?_⟩
  intro N
  let n := max 1 N
  have hn : 0 < n := (Nat.zero_lt_succ 0).trans_le (le_max_left ..)
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨min (δ n hn) r, lt_min (hδ n hn) hr, (min_le_left ..).trans (hδT n hn), ?_⟩
  intro t w ht htt hww hw
  have hCap : n ≤ ⌈t⁻¹⌉₊ := by
    have hInv : (n : ℝ) + 1 < t⁻¹ := by
      have htr : t < r := htt.trans_le (min_le_right ..)
      have h := (inv_lt_inv₀ hr ht).mpr htr
      simpa [r] using h
    exact_mod_cast (show (n : ℝ) ≤ (⌈t⁻¹⌉₊ : ℝ) by
      exact (by linarith only [hInv] : (n : ℝ) ≤ t⁻¹).trans (Nat.le_ceil _))
  have h : valid t w n :=
    ⟨hn, htt.trans_le (min_le_left ..), hww.trans_le (min_le_left ..)⟩
  have hLe := Nat.le_findGreatest hCap h
  have hEq : B t w = Nat.findGreatest (valid t w) ⌈t⁻¹⌉₊ :=
    max_eq_right ((le_max_left 1 N).trans hLe)
  obtain ⟨hPos, ht', hw'⟩ := Nat.findGreatest_spec hCap h
  rw [hEq]
  exact ⟨(le_max_right 1 N).trans hLe, hValid _ hPos t w ht ht' hw' hw⟩

private theorem normalized_model_transfer {V M B K C ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε)
    (hLarge : (C + 1) / ε < B)
    (hCompare : |V - M| < 1)
    (hModel : |M - K * (Real.sqrt B)^3| ≤ C * Real.sqrt B) :
    |V / (Real.sqrt B)^3 - K| < ε := by
  let s := Real.sqrt B
  have hs : 1 ≤ s := by
    dsimp [s]
    simpa using Real.sqrt_le_sqrt hB
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hsq : s^2 = B := Real.sq_sqrt (zero_le_one.trans hB)
  have hεB := (div_lt_iff₀ hε).mp hLarge
  have hsum : |V-K*s^3| ≤ |V-M|+|M-K*s^3| := by
    rw [show V-K*s^3 = (V-M)+(M-K*s^3) by ring]
    exact abs_add_le ..
  have hbound : |V-K*s^3| < ε*s^3 := calc
    _ ≤ |V-M|+|M-K*s^3| := hsum
    _ < 1+C*s := add_lt_add_of_lt_of_le hCompare hModel
    _ ≤ (C+1)*s := by linarith only [hs]
    _ < (B*ε)*s := mul_lt_mul_of_pos_right hεB hspos
    _ = ε*s^3 := by rw [← hsq]; ring
  change |V/s^3-K| < ε
  rw [div_sub' (pow_ne_zero _ hspos.ne'), mul_comm (s^3) K, abs_div, abs_of_pos (pow_pos hspos _)]
  exact (div_lt_iff₀ (pow_pos hspos _)).mpr hbound

/-- A common divergent width transfers the quadratic model limit to feasible actual boxes. -/
theorem actual_growing_box_volume :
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
      ∃ (W : ℝ → ℝ) (R T : ℝ) (B : ℝ → ℝ → ℕ),
        W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧ (∀ t w, 0 < B t w) ∧
        (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
          ∃ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) ∧
            ∀ z ∈ cappedUnitDirections, energy (t,w) z = Q (t,w) →
              z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ ell : ℝ, ∀ ε > 0, ∀ N : ℕ, ∃ δ > 0, δ ≤ T ∧
          ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          N ≤ B t w ∧ ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            let I := Icc (k-R) (k+R)
            let width : ℝ := B t w
            ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
              (∀ r ∈ I, E r = E m → r = m) ∧
              (∀ p ∈ box width, let z := sampleMap t d m p;
                depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) ∧
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
              let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
              let V := volume.real ((plus ∆ minus) ∩ sampleMap t d m '' box width)
              |V/(t^4*d^3*(Real.sqrt width)^3) -
                16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt (H+D))| < ε := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨hρ,hA,_,hD,hk,_,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    have hGeometry := mem_of_mem_nhds (variable_depth_geometry hρ hk)
    simpa [G, capSep, movingCap] using hGeometry.2.2
  obtain ⟨W,R,T,h0,hW,hR,hT,hClass,hUniform⟩ := actual_reflected_face_limit hRoot
  let modelError (n : ℕ) := a/(8*(n : ℝ)^2+1)
  let P (n : ℕ) (t w : ℝ) :=
    ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
      let x := scaledDepth t y.1
      let d := w-W t
      let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
      let I := Icc (k-R) (k+R)
      ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
        (∀ r ∈ I, E r = E m → r = m) ∧
        ∀ u v b : ℝ, |u| ≤ (n : ℝ) → |v| ≤ (n : ℝ) → |b| ≤ (n : ℝ) → 0 ≤ v →
          let r := m+t*d*u
          let z : ℝ × ℝ := (r,r+t^2*d*v)
          let α := Real.arcsin (t*(t*d*b))
          let qp := energy (t,w) (depths (t,z),angleDirection y.2 α)
          let qn := energy (t,w) (depths (t,z),angleDirection y.2 (Real.pi-α))
          let E₀ := Q (t,w)+t^2*E m
          let even := (H+D)*u^2-2*a*v+G*b^2
          let odd := 4*k*a*b
          depths (t,z) ∈ depthTriangle 1 ∧ |t*(t*d*b)| < 1 ∧
          |(qp-E₀)/(t^4*d^2)-(even-odd)| < modelError n ∧
          |(qn-E₀)/(t^4*d^2)-(even+odd)| < modelError n
  have hErrPos (n : ℕ) : 0 < modelError n := by dsimp [modelError]; positivity
  have hP : ∀ n : ℕ, 0 < n → ∃ δ > 0, δ ≤ T ∧
      ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w → P n t w := by
    intro n hn
    exact hUniform n (by exact_mod_cast hn) (modelError n) (hErrPos n)
  obtain ⟨B,hB,hSelect⟩ := growing_width W P hP
  refine ⟨W,R,T,B,h0,hW,hR,hT,hB,hClass,?_⟩
  intro ell ε hε N
  obtain ⟨B₀,_,C,_,hModel⟩ := growing_model_mass (ell := ell) (add_pos hH hD) hG ha hk
  obtain ⟨N₀,hNlarge⟩ := exists_nat_gt (max B₀ ((C+1)/ε))
  obtain ⟨δ,hδ,hδT,hWindow⟩ := hSelect (max N N₀)
  refine ⟨δ,hδ,hδT,?_⟩
  intro t w ht htδ hwδ hw
  obtain ⟨hWidth,hActual⟩ := hWindow t w ht htδ hwδ hw
  refine ⟨(le_max_left ..).trans hWidth,?_⟩
  intro y hy hQ x d E I width
  obtain ⟨m,hm,hMin,hUnique,hEnergy⟩ := hActual y hy hQ
  have hFit (p : Domain) (hp : p ∈ box width) :
      let z := sampleMap t d m p
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1 := by
    rcases p with ⟨⟨u,b⟩,v⟩
    obtain ⟨hz,hb,_,_⟩ := hEnergy u v b (abs_le.mpr hp.1.1)
      ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1
    exact ⟨hz,hb⟩
  refine ⟨m,hm,hMin,hUnique,hFit,?_⟩
  intro gate plus minus V
  let fP (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2-4*k*a*z.2
  let fN (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2+4*k*a*z.2
  have hP₀ : Measurable fP := by dsimp [fP]; fun_prop
  have hN₀ : Measurable fN := by dsimp [fN]; fun_prop
  have hwidth : 1 ≤ width := by
    change (1 : ℝ) ≤ (B t w : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (hB t w)
  have hd : 0 < d := sub_pos.mpr hw
  have hCmp := actual_box_volume_error (rho := rho) (w := w) (Q := Q (t,w))
    (E := E m) (ell := ell) (η := modelError (B t w)) ht hd
    ((zero_le_one : (0:ℝ) ≤ 1).trans hwidth) ha (hErrPos _).le y.2 hP₀ hN₀ hFit
  have hError : |V/(t^4*d^3)-modelMass width (H+D) G a k ell| ≤
      8*width^2*modelError (B t w)/a := by
    apply hCmp
    · rintro ⟨⟨u,b⟩,v⟩ hp
      have he := (hEnergy u v b (abs_le.mpr hp.1.1)
        ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1).2.2.1.le
      have hForm : fP (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2-4*k*a*b := by
        dsimp [fP]
        ring
      rw [show fP ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
      exact he
    · rintro ⟨⟨u,b⟩,v⟩ hp
      have he := (hEnergy u v b (abs_le.mpr hp.1.1)
        ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1).2.2.2.le
      have hForm : fN (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2+4*k*a*b := by
        dsimp [fN]
        ring
      rw [show fN ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
      exact he
  have hOne : 8*width^2*modelError (B t w)/a < 1 := by
    dsimp [modelError,width]
    rw [mul_div_assoc, div_div, mul_comm (8*(B t w : ℝ)^2+1) a, ← div_div,
      div_self ha.ne', mul_one_div]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hLower : (N₀ : ℝ) ≤ width := by
    change (N₀ : ℝ) ≤ (B t w : ℝ)
    exact_mod_cast (le_max_right N N₀).trans hWidth
  change |V / (t^4*d^3*(Real.sqrt width)^3) - _| < ε
  rw [← div_div]
  have hLarge : (C+1)/ε < width := (le_max_right ..).trans_lt (hNlarge.trans_le hLower)
  have hModelWidth : B₀ ≤ width := (le_max_left ..).trans (hNlarge.le.trans hLower)
  exact normalized_model_transfer hwidth hε hLarge (hError.trans_lt hOne)
    (hModel width hModelWidth)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualGrowingBoxVolume
