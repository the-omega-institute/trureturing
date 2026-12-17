/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/RotatedChart
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Second-order coefficient formulas for the actual rotated spatial averages. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.StationaryProfile
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.SpatialAverage

open Filter Asymptotics
open scoped Topology ContDiff Nat Interval
open Finsupp MvPowerSeries
namespace NymanTaylor

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactProfile
open private P from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open private anchorSeparation_zero_pos from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

noncomputable section

variable {ι : Type*}

private theorem eval_capDataExpression (rho : ℝ) (t w r q : Expression ι) (y : ι → ℝ) :
    let E := capDataExpression rho t w r q
    let ev := TaylorExpression.eval y
    (ev E.1, ev E.2.1, ev E.2.2.1, ev E.2.2.2.1, ev E.2.2.2.2.1, ev E.2.2.2.2.2) =
      scalarCapData rho (ev t) (ev w) (ev r) (ev q) := by
  simp [capDataExpression, regularizedOuter, radial, gapCoefficient, separation, scaledMixed,
    scalarCapData, scalarRegularizedOuter, CubicDepthInfima.gapSquareCoefficient,
    radialCoefficient, P, U, anchorSeparation, meanDiagonal, gapDiagonal, D, meanEntry, gapEntry,
    movingScaledMixed, TaylorExpression.eval]

private theorem capDataExpression_defined {rho k : ℝ}
    (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k)
    {t w r q : Expression ι}
    (ht : t.DefinedAtZero) (hw : w.DefinedAtZero) (hr : r.DefinedAtZero) (hq : q.DefinedAtZero)
    (ht₀ : TaylorExpression.eval 0 t = 0) (hw₀ : TaylorExpression.eval 0 w = k)
    (hr₀ : TaylorExpression.eval 0 r = k) (hq₀ : TaylorExpression.eval 0 q = k) :
    let E := capDataExpression rho t w r q
    E.1.DefinedAtZero ∧ E.2.1.DefinedAtZero ∧ E.2.2.1.DefinedAtZero ∧ E.2.2.2.1.DefinedAtZero ∧
      E.2.2.2.2.1.DefinedAtZero ∧ E.2.2.2.2.2.DefinedAtZero := by
  have h1 : 0 < 1-rho := sub_pos.mpr hRho.2
  have h2 : 0 < 2-rho := by linarith [hRho.2]
  have h3 : 0 < 2-rho-rho := by linarith [hRho.2]
  have hSep := anchorSeparation_zero_pos (r := k) (q := k) hRho.2
  simp [anchorSeparation, meanDiagonal, gapDiagonal, D, meanEntry, gapEntry] at hSep
  have hPos := sub_pos.mpr hSep
  have hPosSq := pow_pos hPos 2
  simp [capDataExpression, regularizedOuter, radial, gapCoefficient, separation, scaledMixed,
    TaylorExpression.eval, ht, hw, hr, hq, ht₀, hw₀, hr₀, hq₀,
    hRho.1.ne', h1.ne', h2.ne', h3.ne', hk.ne', hPosSq, hPos.ne', Real.sqrt_sq hPos.le]
  repeat' first | apply And.intro | exact trivial

private def rotatedDataExpression (rho : ℝ) (t w r q a b : Expression ι) :
    Expression ι × Expression ι × Expression ι :=
  let ref := capDataExpression rho t w r q
  let sample := capDataExpression rho t w a b
  let (p, mixed, sep, eig, u, v) := sample
  let ix := ref.2.2.2.2.1
  let iy := ref.2.2.2.2.2
  let contrast := u*iy-v*ix
  (p-ref.1+t^2*eig*contrast^2, -sep*ix*iy+mixed*((t^2*ix)^2-iy^2),
    sep*(iy^2-(t^2*ix)^2)-4*t^4*mixed*ix*iy)

private theorem eval_rotatedDataExpression (rho : ℝ) (t w r q a b : Expression ι) (y : ι → ℝ) :
    let E := rotatedDataExpression rho t w r q a b
    let ev := TaylorExpression.eval y
    (ev E.1, ev E.2.1, ev E.2.2) =
      scalarRotatedData rho (ev t) (ev w) (ev r, ev q) (ev a, ev b) := by
  have href := eval_capDataExpression rho t w r q y
  have hsample := eval_capDataExpression rho t w a b y
  simp only at href hsample
  simp only [rotatedDataExpression, scalarRotatedData, eval_add, eval_sub, eval_mul, eval_neg,
    eval_pow, eval_nat]
  rw [← href, ← hsample]
  simp [TaylorExpression.eval]

private theorem rotatedDataExpression_defined {rho k : ℝ}
    (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k)
    {t w r q a b : Expression ι}
    (ht : t.DefinedAtZero) (hw : w.DefinedAtZero) (hr : r.DefinedAtZero) (hq : q.DefinedAtZero)
    (ha : a.DefinedAtZero) (hb : b.DefinedAtZero)
    (ht₀ : TaylorExpression.eval 0 t = 0) (hw₀ : TaylorExpression.eval 0 w = k)
    (hr₀ : TaylorExpression.eval 0 r = k) (hq₀ : TaylorExpression.eval 0 q = k)
    (ha₀ : TaylorExpression.eval 0 a = k) (hb₀ : TaylorExpression.eval 0 b = k) :
    let E := rotatedDataExpression rho t w r q a b
    E.1.DefinedAtZero ∧ E.2.1.DefinedAtZero ∧ E.2.2.DefinedAtZero := by
  obtain ⟨hr₁,hr₂,hr₃,hr₄,hr₅,hr₆⟩ := capDataExpression_defined hRho hk ht hw hr hq ht₀ hw₀ hr₀ hq₀
  obtain ⟨hs₁,hs₂,hs₃,hs₄,hs₅,hs₆⟩ := capDataExpression_defined hRho hk ht hw ha hb ht₀ hw₀ ha₀ hb₀
  simp [rotatedDataExpression, ht, hr₁, hr₅, hr₆, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆]
  repeat' first | apply And.intro | exact trivial


open MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.UpperFaceMinimum

def spatialExpression (rho k : ℝ) (v : ℝ × ℝ) :
    Expression (Fin 7) × Expression (Fin 7) × Expression (Fin 7) :=
  let ke : Expression (Fin 7) := .const k
  let t := TaylorExpression.coord 0
  let w := ke + .coord 1
  let x := ke + .coord 2
  let y := ke + .coord 3
  let u := TaylorExpression.const v.1 + .coord 4
  let z := TaylorExpression.const v.2 + .coord 5
  let offset := TaylorExpression.coord 6
  rotatedDataExpression rho t w x y (x + offset*u) (y + offset*z)

def spatialInput (k : ℝ) (v : ℝ × ℝ) (x : Fin 7 → ℝ) : CapRotation :=
  (x 0,k+x 1,(k+x 2,k+x 3),
    (k+x 2+x 6*(v.1+x 4),k+x 3+x 6*(v.2+x 5)))

private theorem spatialExpression_defined {rho k : ℝ} (v : ℝ × ℝ)
    (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k) :
    let E := spatialExpression rho k v
    E.1.DefinedAtZero ∧ E.2.1.DefinedAtZero ∧ E.2.2.DefinedAtZero := by
  unfold spatialExpression
  apply rotatedDataExpression_defined hRho hk
  all_goals simp

private theorem spatialExpression_matches_source {rho k : ℝ} (v : ℝ × ℝ)
    (hRho : rho ∈ Set.Ioo 0 1) :
    let E := spatialExpression rho k v
    (fun x : Fin 7 → ℝ =>
      (TaylorExpression.eval x E.1,TaylorExpression.eval x E.2.1,TaylorExpression.eval x E.2.2))
      =ᶠ[𝓝 0]
    (fun x =>
      (referenceEnergy rho (spatialInput k v x), capRotationMixed rho (spatialInput k v x),
        capRotationSeparation rho (spatialInput k v x))) := by
  let S (x : Fin 7 → ℝ) := spatialInput k v x
  let c (x : Fin 7 → ℝ) := rho/(1-(S x).1*(S x).2.1)
  let low (x : Fin 7 → ℝ) (z : ℝ × ℝ) := 1-(S x).1*z.2-(S x).1*z.1
  let high (x : Fin 7 → ℝ) (z : ℝ × ℝ) := 1-(S x).1*z.2+(S x).1*z.1
  let Good (x : Fin 7 → ℝ) (z : ℝ × ℝ) :=
    0 < high x z ∧ 0 < 2-c x*high x z ∧ 0 < 2-c x*low x z-c x*high x z
  have hSafe {f : (Fin 7 → ℝ) → ℝ × ℝ} (hf : ContinuousAt f 0) :
      ∀ᶠ x in 𝓝 0, Good x (f x) := by
    have hc : ContinuousAt c 0 := by unfold c S spatialInput; fun_prop (disch := simp)
    have ht : ContinuousAt (fun x : Fin 7 → ℝ => x 0) 0 := (continuous_apply 0).continuousAt
    have hl : ContinuousAt (fun x => low x (f x)) 0 :=
      (continuousAt_const.sub (ht.mul hf.snd)).sub (ht.mul hf.fst)
    have hh : ContinuousAt (fun x => high x (f x)) 0 :=
      (continuousAt_const.sub (ht.mul hf.snd)).add (ht.mul hf.fst)
    have h1 : 0 < high 0 (f 0) := by simp [high,S,spatialInput]
    have h2 : 0 < 2-c 0*high 0 (f 0) := by simp [high,c,S,spatialInput]; linarith [hRho.2]
    have h3 : 0 < 2-c 0*low 0 (f 0)-c 0*high 0 (f 0) := by
      simp [low,high,c,S,spatialInput]
      linarith [hRho.2]
    exact (hh.eventually_const_lt h1).and
      (((continuousAt_const.sub (hc.mul hh)).eventually_const_lt h2).and
        (((continuousAt_const.sub (hc.mul hl)).sub (hc.mul hh)).eventually_const_lt h3))
  have hRef : ContinuousAt (fun x => (S x).2.2.1) 0 := by unfold S spatialInput; fun_prop
  have hSample : ContinuousAt (fun x => (S x).2.2.2) 0 := by unfold S spatialInput; fun_prop
  intro E
  filter_upwards [hSafe hRef, hSafe hSample] with x hx hy
  have hEq :
      (TaylorExpression.eval x E.1,TaylorExpression.eval x E.2.1,TaylorExpression.eval x E.2.2) =
        scalarRotatedData rho (S x).1 (S x).2.1 (S x).2.2.1 (S x).2.2.2 := by
    unfold E spatialExpression S spatialInput
    rw [eval_rotatedDataExpression]
    simp
  rw [hEq]
  apply scalar_rotated_data_eq
  intro z hz
  rcases (Set.mem_insert_iff.mp hz) with h | h
  · subst z
    exact ⟨hx.1.ne', hx.2.1.ne', hx.2.2.ne'⟩
  · have h' := Set.mem_singleton_iff.mp h
    subst z
    exact ⟨hy.1.ne', hy.2.1.ne', hy.2.2.ne'⟩

theorem spatial_source_taylor {rho k : ℝ} (v : ℝ × ℝ)
    (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k) :
    let E := spatialExpression rho k v
    let U := spatialInput k v
    let A (x : Fin 7 → ℝ) := referenceEnergy rho (U x)
    let C (x : Fin 7 → ℝ) := capRotationMixed rho (U x)
    let S (x : Fin 7 → ℝ) := capRotationSeparation rho (U x)
    AnalyticAt ℝ A 0 ∧ HasTruncatedTaylor 4 A E.1.series ∧
    AnalyticAt ℝ C 0 ∧ HasTruncatedTaylor 4 C E.2.1.series ∧
    AnalyticAt ℝ S 0 ∧ HasTruncatedTaylor 4 S E.2.2.series := by
  intro E U A C S
  obtain ⟨ha,hc,hs⟩ := spatialExpression_defined v hRho hk
  have hA := E.1.checkedTaylor ha 4 (by decide)
  have hC := E.2.1.checkedTaylor hc 4 (by decide)
  have hS := E.2.2.checkedTaylor hs 4 (by decide)
  have hEq := spatialExpression_matches_source (k := k) v hRho
  have hEqA := hEq.mono (fun _ h => congrArg Prod.fst h)
  have hEqC := hEq.mono (fun _ h => congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h)
  have hEqS := hEq.mono (fun _ h => congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h)
  exact ⟨hA.1.congr hEqA,hA.2.congr hEqA,hC.1.congr hEqC,hC.2.congr hEqC,
    hS.1.congr hEqS,hS.2.congr hEqS⟩

private theorem affine_line_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (x e : V) (hf : ContDiffAt ℝ 2 f x) :
    let g (s : ℝ) := f (x+s • e)
    deriv g 0 = fderiv ℝ f x e ∧
      iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ f) x e e := by
  intro g
  let line (s : ℝ) := x+s • e
  have hline : ContDiffAt ℝ 2 line 0 := by unfold line; fun_prop
  have hzero : line 0 = x := by simp [line]
  have hD (s : ℝ) : HasDerivAt line e s := by
    simpa [line] using ((hasDerivAt_id s).smul_const e).const_add x
  have hDf : deriv line = fun _ => e := funext fun s => (hD s).deriv
  have hD₂ : iteratedDeriv 2 line 0 = 0 := by
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hDf, deriv_const]
  change deriv (f ∘ line) 0 = _ ∧ iteratedDeriv 2 (f ∘ line) 0 = _
  have h := (hzero.symm ▸ hf).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  constructor
  · simpa only [hzero] using (h.hasFDerivAt.comp_hasDerivAt 0 (hD 0)).deriv
  · rw [iteratedDeriv_vcomp_two (hzero.symm ▸ hf) hline, hzero, hDf, hD₂, map_zero, add_zero]
    rw [iteratedFDeriv_two_apply]

def displacedDirection (v : ℝ × ℝ) (x : Fin 7 → ℝ) : ℝ × ℝ :=
  (v.1+x 4,v.2+x 5)

private theorem spatialInput_shift (k : ℝ) (v : ℝ × ℝ) (x : Fin 7 → ℝ) (s : ℝ) :
    spatialInput k v (x + s • Pi.single (6 : Fin 7) 1) =
      spatialInput k v x + s • sampleInclusion (displacedDirection v x) := by
  norm_num [spatialInput, sampleInclusion, displacedDirection, Pi.single_apply]
  constructor <;> ring

private theorem spatial_partials_match {f : CapRotation → ℝ} {k : ℝ} {v : ℝ × ℝ}
    {x : Fin 7 → ℝ} (h : ContDiffAt ℝ 2 f (spatialInput k v x)) :
    let e : Fin 7 → ℝ := Pi.single 6 1
    let F := f ∘ spatialInput k v
    let q := sampleInclusion (displacedDirection v x)
    fderiv ℝ F x e = fderiv ℝ f (spatialInput k v x) q ∧
      fderiv ℝ (fun y => fderiv ℝ F y e) x e =
        fderiv ℝ (fderiv ℝ f) (spatialInput k v x) q q := by
  intro e F q
  have hS : ContDiff ℝ 2 (spatialInput k v) := by unfold spatialInput; fun_prop
  have hF : ContDiffAt ℝ 2 F x := h.comp x hS.contDiffAt
  have hSource := affine_line_derivatives (spatialInput k v x) q h
  have hRaw := affine_line_derivatives x e hF
  dsimp only at hSource hRaw
  have hPath : (fun s : ℝ => F (x+s • e)) = fun s => f (spatialInput k v x+s • q) := by
    funext s
    exact congrArg f (spatialInput_shift k v x s)
  rw [hPath] at hRaw
  refine ⟨hRaw.1.symm.trans hSource.1, ?_⟩
  let evaluation := ContinuousLinearMap.apply ℝ ℝ e
  have hE : HasFDerivAt (fun y => fderiv ℝ F y e)
      (evaluation.comp (fderiv ℝ (fderiv ℝ F) x)) x := by
    have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact evaluation.hasFDerivAt.comp x hD.hasFDerivAt
  rw [hE.fderiv]
  exact hRaw.2.symm.trans hSource.2


open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

def chartInput (k : ℝ) (v : ℝ × ℝ) (x : Fin 7 → ℝ) : ChartParameter :=
  ((x 0,k+x 1,k+x 2,k+x 3),x 6,displacedDirection v x)

private theorem sampleSegment_formula (k : ℝ) (v : ℝ × ℝ) (x : Fin 7 → ℝ) (u : ℝ) :
    sampleSegment (chartInput k v x,u) = spatialInput k v (scaleCoordinate 6 u x) := by
  norm_num [sampleSegment,sampleBase,chartInput,spatialInput,scaleCoordinate,displacedDirection,
    sampleInclusion]
  constructor <;> ring

private theorem sampleDisplacement_formula (k : ℝ) (v : ℝ × ℝ) (x : Fin 7 → ℝ) (u : ℝ) :
    sampleDisplacement (chartInput k v x,u) =
      sampleInclusion (displacedDirection v (scaleCoordinate 6 u x)) := by
  norm_num [sampleDisplacement,chartInput,displacedDirection,scaleCoordinate]

private def spatialPartial {n : ℕ} [NeZero n] (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  fderiv ℝ f x (Pi.single i 1)

private theorem spatialPartial_analyticAt {n : ℕ} [NeZero n]
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : AnalyticAt ℝ f x) (i : Fin n) :
    AnalyticAt ℝ (spatialPartial i f) x := by
  let A := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin n → ℝ)
  exact (A.analyticAt _).comp h.fderiv

private theorem spatial_smooth_near {rho k : ℝ} (v : ℝ × ℝ) (hRho : rho ∈ Set.Ioo 0 1)
    (hk : 0 < k) {κ : Type*} [Fintype κ] {Y : (κ → ℝ) → Fin 7 → ℝ}
    (hY : Y =O[𝓝 0] (id : (κ → ℝ) → κ → ℝ)) :
    ∀ᶠ x in 𝓝 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (referenceEnergy rho) (spatialInput k v (scaleCoordinate 6 u (Y x))) ∧
        ContDiffAt ℝ 2 (capRotationMixed rho) (spatialInput k v (scaleCoordinate 6 u (Y x))) := by
  let base : CapRotation := (0,k,(k,k),(k,k))
  let S := spatialInput k v
  have hS : Tendsto S (𝓝 0) (𝓝 base) := by
    have h : Continuous S := by unfold S spatialInput; fun_prop
    simpa [S, base, spatialInput] using (h.continuousAt (x := 0)).tendsto
  have hE : ContDiffAt ℝ 3 (referenceEnergy rho) base := referenceSmooth hRho hk.ne'
  have hM : ContDiffAt ℝ 3 (capRotationMixed rho) base := cap_rotation_smooth hRho hk.ne'
  have hE₂ : ContDiffAt ℝ 2 (referenceEnergy rho) base := hE.of_le (by norm_num)
  have hM₂ : ContDiffAt ℝ 2 (capRotationMixed rho) base := hM.of_le (by norm_num)
  have hLocal := hS.eventually ((hE₂.eventually (by norm_num)).and (hM₂.eventually (by norm_num)))
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hLocal
  obtain ⟨C,hC,hNear⟩ := hY.exists_pos
  filter_upwards [hNear.bound, Metric.ball_mem_nhds (0 : κ → ℝ) (div_pos hr hC)] with x hx hx' u hu
  have hNorm : ‖x‖ < r/C := by simpa [Metric.mem_ball,dist_zero_right] using hx'
  apply hBall (a := scaleCoordinate 6 u (Y x))
  apply Metric.mem_ball.mpr
  rw [dist_zero_right]
  exact ((scaleCoordinate_norm_le 6 hu _).trans hx).trans_lt
    (by simpa [mul_comm C] using (lt_div_iff₀ hC).mp hNorm)

theorem actual_chart_averages_taylor
    {rho k : ℝ} (v : ℝ × ℝ) (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k)
    {κ : Type*} [Fintype κ] {Y : (κ → ℝ) → Fin 7 → ℝ}
    (hY : Y =O[𝓝 0] (id : (κ → ℝ) → κ → ℝ)) (Q : Fin 7 → MvPolynomial κ ℝ)
    (hQ₀ : ∀ i, (Q i).eval 0 = 0)
    (hApprox : (fun x => Y x - fun i => (Q i).eval x) =o[𝓝 0] (fun x => ‖x‖ ^ (2 : ℕ))) :
    let E := spatialExpression rho k v
    let P := MvPowerSeries.pderiv 6 (MvPowerSeries.pderiv 6 E.1.series)
    let M := MvPowerSeries.pderiv 6 E.2.1.series
    let avgA := spatialAveragePolynomial 6 1 (-1) (P.truncTotal 3) Q
    let avgC := spatialAveragePolynomial 6 1 0 (M.truncTotal 3) Q
    ((fun x => energyAverage rho (chartInput k v (Y x)) - avgA.eval x)
        =o[𝓝 0] (fun x => ‖x‖ ^ (2 : ℕ))) ∧
      (fun x => mixedAverage rho (chartInput k v (Y x)) - avgC.eval x)
        =o[𝓝 0] (fun x => ‖x‖ ^ (2 : ℕ)) := by
  intro E P M avgA avgC
  let A := referenceEnergy rho ∘ spatialInput k v
  let C := capRotationMixed rho ∘ spatialInput k v
  obtain ⟨ha,hAtay,hc,hCtay,_,_⟩ := spatial_source_taylor v hRho hk
  have hA₁ := spatialPartial_analyticAt ha (6 : Fin 7)
  have hA₂ := spatialPartial_analyticAt hA₁ (6 : Fin 7)
  have hC₁ := spatialPartial_analyticAt hc (6 : Fin 7)
  have hAP : HasTruncatedTaylor 2 (spatialPartial 6 (spatialPartial 6 A)) P :=
    HasTruncatedTaylor.pderiv hA₁ (HasTruncatedTaylor.pderiv ha hAtay 6) 6
  have hCP : HasTruncatedTaylor 2 (spatialPartial 6 C) M :=
    HasTruncatedTaylor.lower (HasTruncatedTaylor.pderiv hc hCtay 6) (by decide)
  have hW₁ (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : ‖1+(-1)*u‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by linarith [hu.2])]
    linarith [hu.1]
  have hW₂ (u : ℝ) (_ : u ∈ Set.Icc (0:ℝ) 1) : ‖1+0*u‖ ≤ 1 := by simp
  have hAvgA := averaged_polynomial_remainder hA₂ hAP 6 1 (-1) hW₁ Q hY hQ₀ hApprox
  have hAvgC := averaged_polynomial_remainder hC₁ hCP 6 1 0 hW₂ Q hY hQ₀ hApprox
  have hNear := spatial_smooth_near v hRho hk hY
  constructor
  · refine hAvgA.congr' ?_ .rfl
    filter_upwards [hNear] with x hx
    change (∫ u in (0:ℝ)..1, (1+(-1)*u)*spatialPartial 6 (spatialPartial 6 A)
        (scaleCoordinate 6 u (Y x))) - avgA.eval x =
      energyAverage rho (chartInput k v (Y x)) - avgA.eval x
    congr 1
    unfold energyAverage
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [sampleSegment_formula,sampleDisplacement_formula]
    have hs := (hx u (by simpa only [Set.uIcc_of_le zero_le_one] using hu)).1
    have h := (spatial_partials_match hs).2
    change spatialPartial 6 (spatialPartial 6 A) (scaleCoordinate 6 u (Y x)) = _ at h
    rw [h]
    simp only [neg_one_mul, sub_eq_add_neg]
  · refine hAvgC.congr' ?_ .rfl
    filter_upwards [hNear] with x hx
    change (∫ u in (0:ℝ)..1, (1+0*u)*spatialPartial 6 C
        (scaleCoordinate 6 u (Y x))) - avgC.eval x =
      mixedAverage rho (chartInput k v (Y x)) - avgC.eval x
    congr 1
    unfold mixedAverage
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [sampleSegment_formula,sampleDisplacement_formula]
    have hs := (hx u (by simpa only [Set.uIcc_of_le zero_le_one] using hu)).2
    have h := (spatial_partials_match hs).1
    change spatialPartial 6 C (scaleCoordinate 6 u (Y x)) = _ at h
    simp [h]


end
end NymanTaylor
