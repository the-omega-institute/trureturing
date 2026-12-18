/- GID: D5/S3/Geometry/Clairaut/GaussPrefixConnector
   generality: G
   mirror-B: D5/B/S3/Geometry/Clairaut/GaussPrefixConnector
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The cubic angle and spin correction from the same physical prefix marks. -/

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import D5.S3.Geometry.Clairaut.LatitudeTransport
import D5.S3.Geometry.Clairaut.ConnectorAxis

/-! The induced and round spin comparison for a short prefix connector. -/

namespace D5.S3.Geometry.Clairaut

open Filter
open scoped Quaternion Topology

/-- A signed axis correction with a cubic angle has an exact and jointly smooth
divided spin lift. Its leading imaginary vector is half the angle coefficient. -/
private theorem cubic_axis_spin_correction
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {scale coefficient : P → ℝ} {axis : P → ℍ[ℝ]} {p : P} {n : ℕ}
    (hScale : ContDiffAt ℝ n scale p) (hCoeff : ContDiffAt ℝ n coefficient p)
    (hAxis : ContDiffAt ℝ n axis p) (hZero : scale p = 0) :
    let θ := fun z => scale z^3 * coefficient z
    ∃ Q : P → ℍ[ℝ], ContDiffAt ℝ n Q p ∧
      Q p = (coefficient p / 2) • axis p ∧
      ∀ᶠ z in 𝓝 p, Real.cos (θ z / 2) • (1:ℍ[ℝ]) + Real.sin (θ z / 2) • axis z =
        1 + scale z^3 • Q z := by
  let θ : P → ℝ := fun z => scale z^3 * coefficient z
  let FC (z : ℝ × ℝ) := Real.cos (z.1 / 2) - 1
  let FS (z : ℝ × ℝ) := Real.sin (z.1 / 2)
  have hFC : ContDiffAt ℝ (n+1 : ℕ) FC (0,0) := by unfold FC; fun_prop
  have hFS : ContDiffAt ℝ (n+1 : ℕ) FS (0,0) := by unfold FS; fun_prop
  obtain ⟨C,hC,hC0,hCexact⟩ := exists_divided_germ hFC (by simp [FC])
  obtain ⟨S,hS,hS0,hSexact⟩ := exists_divided_germ hFS (by simp [FS])
  have hCp : C (0,0) = 0 := by
    simp [hC0, FC]
  have hSp : S (0,0) = 1/2 := by
    simp [hS0, FS]
  let lift (z : P) : ℝ × ℝ := (θ z,0)
  have hLift : ContDiffAt ℝ n lift p := ((hScale.pow 3).mul hCoeff).prodMk contDiffAt_const
  have hLift0 : lift p = (0,0) := by simp [lift,θ,hZero]
  have hCT : ContDiffAt ℝ n (C ∘ lift) p := (hLift0.symm ▸ hC).comp p hLift
  have hST : ContDiffAt ℝ n (S ∘ lift) p := (hLift0.symm ▸ hS).comp p hLift
  let Q (z : P) := coefficient z • (C (lift z) • (1:ℍ[ℝ]) + S (lift z) • axis z)
  have hQ : ContDiffAt ℝ n Q p :=
    hCoeff.smul ((hCT.smul contDiffAt_const).add (hST.smul hAxis))
  have hLiftT := hLift.continuousAt.tendsto
  rw [hLift0] at hLiftT
  refine ⟨Q,hQ,?_,?_⟩
  · simp [Q,hLift0,hCp,hSp,smul_smul,div_eq_mul_inv]
  · filter_upwards [hLiftT.eventually hCexact,hLiftT.eventually hSexact] with z hc hs
    change Real.cos (θ z/2)-1 = θ z * C (lift z) at hc
    change Real.sin (θ z/2) = θ z * S (lift z) at hs
    have hc' : Real.cos (θ z/2) = 1 + θ z * C (lift z) := by linarith
    change Real.cos (θ z/2) • (1:ℍ[ℝ]) + Real.sin (θ z/2) • axis z = _
    rw [hc',hs]
    simp only [Q,θ,add_smul,smul_add,smul_smul,one_smul,mul_assoc,add_assoc]

open Filter
open scoped Topology

/-- The endpoint coordinates for the Clairaut shooting chart extend smoothly when
both marks coalesce, as long as the limiting angular chord and latitude span
are nonzero. The positive-length angle is the shorter angular arc. -/
private theorem smooth_prefix_connector_coordinates
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a₀ a₁ slope : ℝ × E → ℝ} {w₀ w₁ direction : ℝ × E → H}
    {p : E} {n : ℕ}
    (ha₀ : ContDiffAt ℝ n a₀ (0,p)) (hSlope : ContDiffAt ℝ n slope (0,p))
    (hDirection : ContDiffAt ℝ n direction (0,p))
    (hSlope₀ : slope (0,p) ≠ 0) (hDirection₀ : direction (0,p) ≠ 0)
    (hDiff : ∀ᶠ z in 𝓝 (0,p), a₁ z - a₀ z = z.1 * slope z ∧
      w₁ z - w₀ z = z.1 • direction z) :
    ∃ readout : ℝ × E → ℝ × ℝ × ℝ,
      ContDiffAt ℝ n readout (0,p) ∧
      readout (0,p) = (0,‖direction (0,p)‖ / slope (0,p),a₀ (0,p)) ∧
      ∀ᶠ z in 𝓝 (0,p), (readout z).1 = z.1*slope z ∧ (readout z).2.2 = a₀ z ∧
        (0 < z.1 →
          (readout z).1 = a₁ z - a₀ z ∧
          (readout z).1 * (readout z).2.1 = 2 * Real.arcsin (‖w₁ z-w₀ z‖/2)) := by
  let length (z : ℝ × E) := ‖direction z‖
  let F (x : ℝ × ℝ) := 2 * Real.arcsin (x.1/2)
  have hF : ContDiffAt ℝ (n+1 : ℕ) F (0,0) := by
    unfold F
    have hArg : ContDiffAt ℝ (n+1 : ℕ) (fun x : ℝ × ℝ => x.1/2) (0,0) := by fun_prop
    have hArc := Real.contDiffAt_arcsin (n := (n+1 : ℕ)) (x := (0:ℝ)) (by norm_num) (by norm_num)
    have hArg₀ : (fun x : ℝ × ℝ => x.1/2) (0,0) = 0 := by simp
    have hArc' : ContDiffAt ℝ (n+1 : ℕ) Real.arcsin ((fun x : ℝ × ℝ => x.1/2) (0,0)) :=
      hArg₀.symm ▸ hArc
    have hComp : ContDiffAt ℝ (n+1 : ℕ) (Real.arcsin ∘ fun x : ℝ × ℝ => x.1/2) (0,0) :=
      hArc'.comp (0,0) hArg
    exact contDiffAt_const.mul hComp
  obtain ⟨G,hG,hG₀,hExact⟩ := exists_divided_germ hF (by simp [F])
  have hDeriv : G (0,0) = 1 := by
    rw [hG₀]
    dsimp [F]
    have hA : HasDerivAt Real.arcsin 1 0 := by simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hD := hA.scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).div_const 2) (by simp)
    have hSpan : HasDerivAt (fun l => 2 * Real.arcsin (l/2)) 1 0 := by
      convert hD.const_mul 2 using 1 <;> norm_num [Function.comp_def]
    exact hSpan.deriv
  let lift (z : ℝ × E) : ℝ × ℝ := (z.1*length z,0)
  have hLength : ContDiffAt ℝ n length (0,p) := hDirection.norm ℝ hDirection₀
  have hLift : ContDiffAt ℝ n lift (0,p) :=
    (contDiffAt_fst.mul hLength).prodMk contDiffAt_const
  have hLift₀ : lift (0,p) = (0,0) := by simp [lift]
  let readout (z : ℝ × E) := (z.1 * slope z,length z * G (lift z) / slope z,a₀ z)
  have hGComp : ContDiffAt ℝ n (G ∘ lift) (0,p) := (hLift₀.symm ▸ hG).comp _ hLift
  refine ⟨readout,(contDiffAt_fst.mul hSlope).prodMk
    (((hLength.mul hGComp).div hSlope hSlope₀).prodMk ha₀),by simp [readout,lift,length,hDeriv],?_⟩
  have hT := hLift.continuousAt.tendsto
  rw [hLift₀] at hT
  filter_upwards [hT.eventually hExact,hDiff,hSlope.continuousAt.eventually_ne hSlope₀] with z hz hD hNz
  refine ⟨rfl,rfl,fun hPos => ⟨hD.1.symm,?_⟩⟩
  have hL : ‖w₁ z - w₀ z‖ = z.1 * length z := by
    rw [hD.2,norm_smul,Real.norm_eq_abs,abs_of_pos hPos]
  rw [hL]
  change 2 * Real.arcsin (z.1*length z/2) = (z.1*length z)*G (lift z) at hz
  rw [hz]
  change (z.1*slope z)*(length z*G (lift z)/slope z) = _
  field_simp [hNz]

open Filter
open scoped Quaternion Interval Topology


/-- For a jointly smooth family of connector endpoints with linearly divided
latitude span, the actual relative frame integral and its signed axis lift both
factor through the same cubic length scale. -/
private theorem parameterized_warped_round_spin
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b a p : ℝ} {e : E} {n : ℕ}
    {readout : ℝ × E → ConnectorInput} {span : ℝ × E → ℝ} {axis : ℝ × E → ℍ[ℝ]}
    (hb : 0 < b) (hf : 0 < warpedRadius b a) (hp : p^2 < (warpedRadius b a)^2)
    (hSin : Real.sin a ≠ 0) (hCurv : b*Real.cos a ≤ 1)
    (hAngle : (warpedRadius b a)^2 < 2*p^2)
    (hInput : ContDiffAt ℝ n readout (0,e))
    (hCollapse : readout (0,e) = (0,kernel b (warpedRadius b) a p,a))
    (hSpan : ContDiffAt ℝ n span (0,e)) (hAxis : ContDiffAt ℝ n axis (0,e))
    (hSpanExact : ∀ᶠ z in 𝓝 (0,e), (readout z).1 = z.1 * span z) :
    let m := kernel b (warpedRadius b) a p
    let c₀ := Real.cos a * (m*Real.sin a*(1/(warpedRadius b a*Real.cos a)-m^2/(2*b))) / 12
    ∃ M N H : ℝ × E → ℝ, ∃ Q : ℝ × E → ℍ[ℝ],
      ContDiffAt ℝ n H (0,e) ∧ ContDiffAt ℝ n Q (0,e) ∧
      H (0,e) = span (0,e)^3 * c₀ ∧ Q (0,e) = (H (0,e)/2) • axis (0,e) ∧
      ∀ᶠ z in 𝓝 (0,e),
        let s := readout z
        let θ := ∫ t in s.2.2..s.2.2+s.1, Real.sin t *
          (kernel b (warpedRadius b) t (M z)-kernel 1 Real.cos t (N z))
        (∫ t in s.2.2..s.2.2+s.1, kernel b (warpedRadius b) t (M z)) = s.1*s.2.1 ∧
        (∫ t in s.2.2..s.2.2+s.1, kernel 1 Real.cos t (N z)) = s.1*s.2.1 ∧
        θ = z.1^3 * H z ∧
        Real.cos (θ/2) • (1:ℍ[ℝ]) + Real.sin (θ/2) • axis z = 1 + z.1^3 • Q z := by
  obtain ⟨M,N,C,_,_,hC,_,hC₀,hMatched⟩ :=
    warped_round_connector_cubic (n := n) hb hf hp hSin hCurv hAngle
  let H (z : ℝ × E) := span z^3 * C (readout z)
  have hCC : ContDiffAt ℝ n C (readout (0,e)) := hCollapse.symm ▸ hC
  have hH : ContDiffAt ℝ n H (0,e) := (hSpan.pow 3).mul (hCC.comp _ hInput)
  obtain ⟨Q,hQ,hQ₀,hQexact⟩ := cubic_axis_spin_correction contDiffAt_fst hH hAxis rfl
  refine ⟨M ∘ readout,N ∘ readout,H,Q,hH,hQ,?_,hQ₀,?_⟩
  · dsimp [H]
    rw [hCollapse,hC₀]
  · have hT := hInput.continuousAt.tendsto
    rw [hCollapse] at hT
    filter_upwards [hT.eventually hMatched,hSpanExact,hQexact] with z hz hs hq
    have hCubic : ((readout z).1)^3 * C (readout z) = z.1^3 * H z := by
      rw [hs]
      dsimp [H]
      ring
    refine ⟨hz.1,hz.2.1,?_,?_⟩
    · exact hz.2.2.1.trans hCubic
    · have hAngleCombined := hz.2.2.1.trans hCubic
      change Real.cos (_/2) • (1:ℍ[ℝ]) + Real.sin (_/2) • axis z = _
      simp only [Function.comp_apply]
      rw [hAngleCombined]
      exact hq

open Filter
open scoped Quaternion Interval Topology


/-- The coalescing prefix marks themselves supply the common latitude and
azimuth endpoints. Their exact frame defect and signed axis correction admit
smooth divided profiles in the same scale. -/
private theorem prefix_marks_clairaut_connection
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a₀ a₁ slope : ℝ × E → ℝ} {w₀ w₁ direction : ℝ × E → H}
    {axis : ℝ × E → ℍ[ℝ]} {b : ℝ} {p : E} {n : ℕ}
    (hb : 0 < b) (hf : 0 < warpedRadius b (a₀ (0,p)))
    (hOff : Real.sin (a₀ (0,p)) ≠ 0) (hCap : b*Real.cos (a₀ (0,p)) ≤ 1)
    (ha₀ : ContDiffAt ℝ n a₀ (0,p)) (hSlope : ContDiffAt ℝ n slope (0,p))
    (hDirection : ContDiffAt ℝ n direction (0,p)) (hAxis : ContDiffAt ℝ n axis (0,p))
    (hSlope₀ : slope (0,p) ≠ 0) (hDir₀ : direction (0,p) ≠ 0)
    (hRange : (b/warpedRadius b (a₀ (0,p)))^2 < (‖direction (0,p)‖/slope (0,p))^2)
    (hDiff : ∀ᶠ z in 𝓝 (0,p), a₁ z - a₀ z = z.1 * slope z ∧
      w₁ z - w₀ z = z.1 • direction z) :
    ∃ M N F : ℝ × E → ℝ, ∃ Q : ℝ × E → ℍ[ℝ],
      ContDiffAt ℝ n F (0,p) ∧ ContDiffAt ℝ n Q (0,p) ∧
      F (0,p) ≠ 0 ∧ Q (0,p) = (F (0,p)/2) • axis (0,p) ∧
      ∀ᶠ z in 𝓝 (0,p), 0 < z.1 →
        let azimuth := 2 * Real.arcsin (‖w₁ z-w₀ z‖/2)
        let angle := ∫ t in a₀ z..a₁ z, Real.sin t *
          (kernel b (warpedRadius b) t (M z)-kernel 1 Real.cos t (N z))
        (∫ t in a₀ z..a₁ z, kernel b (warpedRadius b) t (M z)) = azimuth ∧
        (∫ t in a₀ z..a₁ z, kernel 1 Real.cos t (N z)) = azimuth ∧
        angle = z.1^3 * F z ∧
        Real.cos (angle/2) • (1:ℍ[ℝ]) + Real.sin (angle/2) • axis z = 1 + z.1^3 • Q z := by
  let m := ‖direction (0,p)‖/slope (0,p)
  let a := a₀ (0,p)
  let f := warpedRadius b
  obtain ⟨mom,hmom,hOblique,hRange'⟩ := momentum_in_connector_range (f := f) (a := a) (m := m) hb hf hRange
  obtain ⟨obs,hObs,hObs₀,hObserved⟩ := smooth_prefix_connector_coordinates ha₀ hSlope
    hDirection hSlope₀ hDir₀ hDiff
  have hAt : obs (0,p) = (0,kernel b f a mom,a) := hObs₀.trans (by rw [hmom])
  obtain ⟨M,N,F,Q,hF,hQ,hF₀,hQ₀,hMatched⟩ := parameterized_warped_round_spin
    hb hf hOblique hOff hCap hRange' hObs hAt hSlope hAxis (hObserved.mono fun _ hz => hz.1)
  have hCoeff := warped_round_coefficient_ne_zero hb hf hOblique hOff hCap hRange'
  have hNonzero : F (0,p) ≠ 0 := by
    rw [hF₀]
    exact mul_ne_zero (pow_ne_zero 3 hSlope₀) hCoeff
  refine ⟨M,N,F,Q,hF,hQ,hNonzero,hQ₀,?_⟩
  filter_upwards [hObserved,hMatched] with z hZ hM hPos
  obtain ⟨hSpan,hMean⟩ := hZ.2.2 hPos
  have hEnd : a₀ z+(obs z).1 = a₁ z := by rw [hSpan]; ring
  simp only [hEnd,hZ.2.1,hMean] at hM
  exact hM

open Quaternion Filter
open scoped Quaternion Interval Topology


noncomputable def latitudeNormal (a : ℝ) (w : ℍ[ℝ]) : ℍ[ℝ] :=
  Real.sin a • (1:ℍ[ℝ]) + Real.cos a • w

private theorem latitudeNormal_re {a : ℝ} {w : ℍ[ℝ]} (hw : w.re = 0) :
    (latitudeNormal a w).re = Real.sin a := by simp [latitudeNormal, hw]

private theorem latitudeNormal_unit {a : ℝ} {w : ℍ[ℝ]} (hw : w.re = 0)
    (hUnit : normSq w = 1) : normSq (latitudeNormal a w) = 1 := by
  rw [normSq_def'] at hUnit ⊢
  simp only [latitudeNormal,re_add,imI_add,imJ_add,imK_add,re_smul,imI_smul,imJ_smul,imK_smul,
    re_one,imI_one,imJ_one,imK_one,hw,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero] at hUnit ⊢
  linear_combination Real.sin_sq_add_cos_sq a + (Real.cos a)^2*hUnit

private theorem latitudeNormal_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P → ℝ} {w : P → ℍ[ℝ]} {p : P} {n : ℕ}
    (ha : ContDiffAt ℝ n a p) (hw : ContDiffAt ℝ n w p) :
    ContDiffAt ℝ n (fun z => latitudeNormal (a z) (w z)) p :=
  ((Real.contDiff_sin.contDiffAt.comp p ha).smul contDiffAt_const).add
    ((Real.contDiff_cos.contDiffAt.comp p ha).smul hw)

/-- The signed short connector of the actual unit normal marks has a smooth
divided angle and lift, with a nonvanishing limit in the oblique connector range. -/
theorem actual_gauss_prefix_connector
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {a₀ a₁ span : ℝ × E → ℝ} {w₀ w₁ direction : ℝ × E → ℍ[ℝ]}
    {b : ℝ} {p : E} {n : ℕ} (hn : 0 < n)
    (hb : 0 < b) (hf : 0 < warpedRadius b (a₀ (0,p)))
    (hOff : Real.sin (a₀ (0,p)) ≠ 0) (hCap : b*Real.cos (a₀ (0,p)) ≤ 1)
    (ha₀ : ContDiffAt ℝ (n+1 : ℕ) a₀ (0,p)) (ha₁ : ContDiffAt ℝ (n+1 : ℕ) a₁ (0,p))
    (hw₀ : ContDiffAt ℝ (n+1 : ℕ) w₀ (0,p)) (hw₁ : ContDiffAt ℝ (n+1 : ℕ) w₁ (0,p))
    (hSpan : ContDiffAt ℝ n span (0,p)) (hDir : ContDiffAt ℝ n direction (0,p))
    (hSpan₀ : span (0,p) ≠ 0) (hDir₀ : direction (0,p) ≠ 0)
    (hRange : (b/warpedRadius b (a₀ (0,p)))^2 < (‖direction (0,p)‖/span (0,p))^2)
    (hMarks : ∀ᶠ z in 𝓝 (0,p),
      (w₀ z).re = 0 ∧ (w₁ z).re = 0 ∧ normSq (w₀ z) = 1 ∧ normSq (w₁ z) = 1 ∧
      a₁ z-a₀ z = z.1*span z ∧ w₁ z-w₀ z = z.1 • direction z) :
    let N₀ := fun z => latitudeNormal (a₀ z) (w₀ z)
    let N₁ := fun z => latitudeNormal (a₁ z) (w₁ z)
    ∃ P R F : ℝ × E → ℝ, ∃ A Q : ℝ × E → ℍ[ℝ],
      ContDiffAt ℝ n F (0,p) ∧ ContDiffAt ℝ n A (0,p) ∧ ContDiffAt ℝ n Q (0,p) ∧
      F (0,p) ≠ 0 ∧ Q (0,p) = (F (0,p)/2) • A (0,p) ∧
      ∀ᶠ z in 𝓝 (0,p), 0 < z.1 →
        let azimuth := 2 * Real.arcsin (‖w₁ z-w₀ z‖/2)
        let angle := ∫ t in a₀ z..a₁ z, Real.sin t *
          (kernel b (warpedRadius b) t (P z)-kernel 1 Real.cos t (R z))
        A z = ‖(star (N₀ z) * N₁ z).im‖⁻¹ • (star (N₀ z) * N₁ z).im ∧
        (∫ t in a₀ z..a₁ z, kernel b (warpedRadius b) t (P z)) = azimuth ∧
        (∫ t in a₀ z..a₁ z, kernel 1 Real.cos t (R z)) = azimuth ∧
        angle = z.1^3 * F z ∧
        Real.cos (angle/2) • (1:ℍ[ℝ]) + Real.sin (angle/2) • A z = 1 + z.1^3 • Q z := by
  let N₀ (z : ℝ × E) := latitudeNormal (a₀ z) (w₀ z)
  let N₁ (z : ℝ × E) := latitudeNormal (a₁ z) (w₁ z)
  have hN₀ := latitudeNormal_smooth ha₀ hw₀
  have hN₁ := latitudeNormal_smooth ha₁ hw₁
  have hSlice : Tendsto (fun q : E => ((0:ℝ),q)) (𝓝 p) (𝓝 (0,p)) :=
    continuousAt_const.prodMk continuousAt_id |>.tendsto
  have hFace : ∀ᶠ q in 𝓝 p, N₁ (0,q) = N₀ (0,q) := (hSlice.eventually hMarks).mono fun q h => by
    have ha : a₁ (0,q) = a₀ (0,q) := sub_eq_zero.mp (by simpa using h.2.2.2.2.1)
    have hw : w₁ (0,q) = w₀ (0,q) := sub_eq_zero.mp (by simpa using h.2.2.2.2.2)
    simp [N₀,N₁,ha,hw]
  have hNormals : ∀ᶠ z in 𝓝 (0,p),
      normSq (N₀ z) = 1 ∧ normSq (N₁ z) = 1 ∧
      (N₀ z).re = Real.sin (a₀ z) ∧ (N₁ z).re = Real.sin (a₁ z) ∧
      a₁ z-a₀ z = z.1*span z :=
    hMarks.mono fun z ⟨h0,h1,n0,n1,hSpan',_⟩ =>
      ⟨latitudeNormal_unit h0 n0,latitudeNormal_unit h1 n1,
        latitudeNormal_re h0,latitudeNormal_re h1,hSpan'⟩
  have hCos : Real.cos (a₀ (0,p)) ≠ 0 := by
    have hProduct : 0 < b*Real.cos (a₀ (0,p)) := by unfold warpedRadius at hf; linarith
    exact (pos_of_mul_pos_right hProduct hb.le).ne'
  have hLower : (1:WithTop ENat) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  obtain ⟨A,hA,hAxis⟩ := smooth_axis_of_prefix_normal_marks hn hN₀ hN₁ (ha₀.of_le hLower)
    (ha₁.of_le hLower) (hSpan.of_le (by exact_mod_cast hn)) hFace hCos hSpan₀ hNormals
  have ha0 : ContDiffAt ℝ n a₀ (0,p) := ha₀.of_le (by exact_mod_cast Nat.le_succ n)
  obtain ⟨P,R,F,Q,hF,hQ,hF₀,hQ₀,hConnect⟩ := prefix_marks_clairaut_connection
    hb hf hOff hCap ha0 hSpan hDir hA hSpan₀ hDir₀ hRange
    (hMarks.mono fun _ h => h.2.2.2.2)
  refine ⟨P,R,F,A,Q,hF,hA,hQ,hF₀,hQ₀,?_⟩
  filter_upwards [hAxis,hConnect] with z hZ hC hPos
  exact ⟨hZ hPos,hC hPos⟩

end D5.S3.Geometry.Clairaut
