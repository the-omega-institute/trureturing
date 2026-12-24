/- GID: D5/S3/Geometry/Symplectic/ProjectiveQuarticFlow
   generality: G
   mirror-B: D5/B/S3/Geometry/Symplectic/ProjectiveQuarticFlow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A normalized quartic Hamiltonian trajectory satisfies an integrated transverse Lyapunov estimate and asymptotic vanishing. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow

open Set Filter MeasureTheory

/-- Coefficients of a homogeneous binary quartic. -/
public structure Quartic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

@[expose] public noncomputable def Quartic.value (q : Quartic) (x y : ℝ) : ℝ :=
  q.a*x^4 + q.b*x^3*y + q.c*x^2*y^2 + q.d*x*y^3 + q.e*y^4

@[expose] public noncomputable def Quartic.dx (q : Quartic) (x y : ℝ) : ℝ :=
  4*q.a*x^3 + 3*q.b*x^2*y + 2*q.c*x*y^2 + q.d*y^3

@[expose] public noncomputable def Quartic.dy (q : Quartic) (x y : ℝ) : ℝ :=
  q.b*x^3 + 2*q.c*x^2*y + 3*q.d*x*y^2 + 4*q.e*y^3

/-- Coefficients of a homogeneous binary quadratic. -/
public structure Quadratic where
  a : ℝ
  b : ℝ
  c : ℝ

@[expose] public noncomputable def Quadratic.value (q : Quadratic) (x y : ℝ) : ℝ :=
  q.a*x^2 + q.b*x*y + q.c*y^2

@[expose] public noncomputable def Quadratic.dx (q : Quadratic) (x y : ℝ) : ℝ :=
  2*q.a*x + q.b*y

@[expose] public noncomputable def Quadratic.dy (q : Quadratic) (x y : ℝ) : ℝ :=
  q.b*x + 2*q.c*y

/-- Polynomial coefficients and a trajectory in projective time. -/
public structure Problem where
  pureFirst : Quartic
  pureSecond : Quartic
  mixedXX : Quadratic
  mixedXY : Quadratic
  mixedYY : Quadratic
  gamma : ℝ
  kappa : ℝ
  A : ℝ → ℝ
  W : ℝ → ℝ
  R : ℝ → ℝ
  P : ℝ → ℝ

@[expose] public noncomputable def mixed (p : Problem) (a w r s : ℝ) : ℝ :=
  p.mixedXX.value r s*a^2 + p.mixedXY.value r s*a*w + p.mixedYY.value r s*w^2

@[expose] public noncomputable def hamiltonian (p : Problem) (a w r s : ℝ) : ℝ :=
  p.pureFirst.value a w + p.pureSecond.value r s + mixed p a w r s

@[expose] public noncomputable def x (p : Problem) (t : ℝ) : ℝ := p.A t / p.R t
@[expose] public noncomputable def y (p : Problem) (t : ℝ) : ℝ := p.W t / p.R t
@[expose] public noncomputable def slope (p : Problem) (t : ℝ) : ℝ := p.P t / p.R t

@[expose] public noncomputable def chart (p : Problem) (t : ℝ) : ℝ :=
  hamiltonian p (x p t) (y p t) 1 (slope p t)

@[expose] public noncomputable def gradA (p : Problem) (a w r s : ℝ) : ℝ :=
  p.pureFirst.dx a w +
     2*p.mixedXX.value r s*a + p.mixedXY.value r s*w

@[expose] public noncomputable def gradW (p : Problem) (a w r s : ℝ) : ℝ :=
  p.pureFirst.dy a w +
     p.mixedXY.value r s*a + 2*p.mixedYY.value r s*w

@[expose] public noncomputable def gradR (p : Problem) (a w r s : ℝ) : ℝ :=
  p.pureSecond.dx r s + p.mixedXX.dx r s*a^2 +
    p.mixedXY.dx r s*a*w + p.mixedYY.dx r s*w^2

@[expose] public noncomputable def gradP (p : Problem) (a w r s : ℝ) : ℝ :=
  p.pureSecond.dy r s + p.mixedXX.dy r s*a^2 +
    p.mixedXY.dy r s*a*w + p.mixedYY.dy r s*w^2

@[expose] public noncomputable def chartX (p : Problem) (t : ℝ) : ℝ :=
  gradA p (x p t) (y p t) 1 (slope p t)

@[expose] public noncomputable def chartY (p : Problem) (t : ℝ) : ℝ :=
  gradW p (x p t) (y p t) 1 (slope p t)

@[expose] public noncomputable def chartSlope (p : Problem) (t : ℝ) : ℝ :=
  gradP p (x p t) (y p t) 1 (slope p t)

@[expose] public noncomputable def radialVelocity (p : Problem) (t : ℝ) : ℝ :=
  p.R t * chartSlope p t

@[expose] public noncomputable def transverseSquare (p : Problem) (t : ℝ) : ℝ :=
  x p t ^ 2 + y p t ^ 2

@[expose] public noncomputable def slopeVelocity (p : Problem) (t : ℝ) : ℝ :=
  2*mixed p (x p t) (y p t) 1 (slope p t) +
    4*p.pureFirst.value (x p t) (y p t)

/-- Physical Hamiltonian equations divided by the common rate gamma R². -/
@[expose] public noncomputable def normalizedFlow (p : Problem) : Prop :=
  ∀ t, HasDerivAt p.A
    (p.gamma * deriv (fun w => hamiltonian p (p.A t) w (p.R t) (p.P t)) (p.W t) /
      (p.gamma * p.R t^2)) t ∧
    HasDerivAt p.W
    (-p.gamma * deriv (fun a => hamiltonian p a (p.W t) (p.R t) (p.P t)) (p.A t) /
      (p.gamma * p.R t^2)) t ∧
    HasDerivAt p.R
    (p.gamma * deriv (fun s => hamiltonian p (p.A t) (p.W t) (p.R t) s) (p.P t) /
      (p.gamma * p.R t^2)) t ∧
    HasDerivAt p.P
    (-p.gamma * deriv (fun r => hamiltonian p (p.A t) (p.W t) r (p.P t)) (p.R t) /
      (p.gamma * p.R t^2)) t

private theorem quartic_path (q : Quartic) {u v : ℝ → ℝ} {du dv t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun r => q.value (u r) (v r))
      (q.dx (u t) (v t)*du + q.dy (u t) (v t)*dv) t := by
  unfold Quartic.value Quartic.dx Quartic.dy
  convert (((((hu.pow 4).const_mul q.a).add
    (((hu.pow 3).mul hv).const_mul q.b)).add
    (((hu.pow 2).mul (hv.pow 2)).const_mul q.c)).add
    ((hu.mul (hv.pow 3)).const_mul q.d)).add ((hv.pow 4).const_mul q.e) using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · simp only [Pi.pow_apply]
    norm_num
    ring

private theorem quadratic_path (q : Quadratic) {u v : ℝ → ℝ} {du dv t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun r => q.value (u r) (v r))
      (q.dx (u t) (v t)*du + q.dy (u t) (v t)*dv) t := by
  unfold Quadratic.value Quadratic.dx Quadratic.dy
  convert ((((hu.pow 2).const_mul q.a).add ((hu.mul hv).const_mul q.b)).add
    ((hv.pow 2).const_mul q.c)) using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · norm_num
    ring

private theorem hamiltonian_path (p : Problem) {a w r s : ℝ → ℝ} {da dw dr ds t : ℝ}
    (ha : HasDerivAt a da t) (hw : HasDerivAt w dw t)
    (hr : HasDerivAt r dr t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun v => hamiltonian p (a v) (w v) (r v) (s v))
      (gradA p (a t) (w t) (r t) (s t)*da +
        gradW p (a t) (w t) (r t) (s t)*dw +
        gradR p (a t) (w t) (r t) (s t)*dr +
        gradP p (a t) (w t) (r t) (s t)*ds) t := by
  unfold hamiltonian mixed gradA gradW gradR gradP
  convert ((quartic_path p.pureFirst ha hw).add (quartic_path p.pureSecond hr hs)).add
    ((((quadratic_path p.mixedXX hr hs).mul (ha.pow 2)).add
      (((quadratic_path p.mixedXY hr hs).mul ha).mul hw)).add
      ((quadratic_path p.mixedYY hr hs).mul (hw.pow 2))) using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  norm_num
  ring

private theorem physical_deriv (p : Problem) (a w r s : ℝ) :
    deriv (fun v => hamiltonian p v w r s) a = gradA p a w r s ∧
    deriv (fun v => hamiltonian p a v r s) w = gradW p a w r s ∧
    deriv (fun v => hamiltonian p a w v s) r = gradR p a w r s ∧
    deriv (fun v => hamiltonian p a w r v) s = gradP p a w r s := by
  constructor
  · simpa using (hamiltonian_path p (hasDerivAt_id a) (hasDerivAt_const a w)
      (hasDerivAt_const a r) (hasDerivAt_const a s)).deriv
  constructor
  · simpa using (hamiltonian_path p (hasDerivAt_const w a) (hasDerivAt_id w)
      (hasDerivAt_const w r) (hasDerivAt_const w s)).deriv
  constructor
  · simpa using (hamiltonian_path p (hasDerivAt_const r a) (hasDerivAt_const r w)
      (hasDerivAt_id r) (hasDerivAt_const r s)).deriv
  · simpa using (hamiltonian_path p (hasDerivAt_const s a) (hasDerivAt_const s w)
      (hasDerivAt_const s r) (hasDerivAt_id s)).deriv

private theorem scaling (p : Problem) (t : ℝ) (hR : p.R t ≠ 0) :
    gradA p (p.A t) (p.W t) (p.R t) (p.P t) = p.R t^3*chartX p t ∧
    gradW p (p.A t) (p.W t) (p.R t) (p.P t) = p.R t^3*chartY p t ∧
    gradR p (p.A t) (p.W t) (p.R t) (p.P t) = p.R t^3*
      (4*chart p t - x p t*chartX p t - y p t*chartY p t - slope p t*chartSlope p t) ∧
    gradP p (p.A t) (p.W t) (p.R t) (p.P t) = p.R t^3*chartSlope p t := by
  unfold chartX chartY chartSlope chart x y slope hamiltonian mixed gradA gradW gradR gradP
  unfold Quartic.value Quartic.dx Quartic.dy Quadratic.value Quadratic.dx Quadratic.dy
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · field_simp
    ring
  · field_simp

private theorem chart_derivatives (p : Problem) (t : ℝ)
    (hg : p.gamma ≠ 0) (hR : p.R t ≠ 0) (hf : normalizedFlow p) :
    HasDerivAt (x p) (chartY p t - x p t*chartSlope p t) t ∧
    HasDerivAt (y p) (-chartX p t - y p t*chartSlope p t) t ∧
    HasDerivAt p.R (radialVelocity p t) t ∧
    HasDerivAt (slope p)
      (-4*chart p t + x p t*chartX p t + y p t*chartY p t) t := by
  obtain ⟨da,dw,dr,ds⟩ := physical_deriv p (p.A t) (p.W t) (p.R t) (p.P t)
  obtain ⟨sa,sw,sr,ss⟩ := scaling p t hR
  obtain ⟨ha,hw,hr,hp⟩ := hf t
  rw [dw,sw] at ha
  rw [da,sa] at hw
  rw [ds,ss] at hr
  rw [dr,sr] at hp
  have ha' : HasDerivAt p.A (p.R t*chartY p t) t := ha.congr_deriv (by field_simp)
  have hw' : HasDerivAt p.W (-p.R t*chartX p t) t := hw.congr_deriv (by field_simp)
  have hr' : HasDerivAt p.R (radialVelocity p t) t := hr.congr_deriv (by unfold radialVelocity; field_simp)
  have hp' : HasDerivAt p.P
      (-p.R t*(4*chart p t - x p t*chartX p t - y p t*chartY p t -
        slope p t*chartSlope p t)) t := hp.congr_deriv (by field_simp)
  refine ⟨?_,?_,hr',?_⟩
  · have h := ha'.div hr' hR
    apply h.congr_deriv
    unfold x radialVelocity
    field_simp
  · have h := hw'.div hr' hR
    apply h.congr_deriv
    unfold y radialVelocity
    field_simp
  · have h := hp'.div hr' hR
    apply h.congr_deriv
    unfold slope radialVelocity
    field_simp
    ring

private theorem slope_identity (p : Problem) (t : ℝ) :
    x p t*chartX p t + y p t*chartY p t = slopeVelocity p t := by
  unfold chartX chartY slopeVelocity gradA gradW mixed
  unfold Quartic.value Quartic.dx Quartic.dy
  ring


private theorem tendsto_zero_of_lyapunov (v r : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hv : ∀ t, 0 ≤ v t) (hvd : Differentiable ℝ v)
    (hbound : ∃ B, ∀ t ≥ 0, B ≤ r t)
    (hderiv : ∃ C, ∀ t ≥ 0, ‖deriv v t‖ ≤ C)
    (hineq : ∀ a b, a ≤ b → 2*k*(∫ t in a..b, v t) ≤ r a - r b) :
    Tendsto v atTop (nhds 0) := by
  obtain ⟨B,hB⟩ := hbound
  obtain ⟨C,hC⟩ := hderiv
  let L := max C 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hlip (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      |v b-v a| ≤ L*|b-a| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (𝕜 := ℝ) (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hvd t) (fun t ht => (hC t ht).trans (le_max_left _ _)) ha hb
  let S := r '' Ici (0:ℝ)
  have hS : S.Nonempty := ⟨r 0, ⟨0,le_rfl,rfl⟩⟩
  have hSb : BddBelow S := ⟨B, by rintro _ ⟨t,ht,rfl⟩; exact hB t ht⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  let h := ε/(2*L)
  have hh : 0 < h := by dsimp [h]; positivity
  have heta : 0 < k*ε*h := by positivity
  obtain ⟨_, ⟨a,ha,rfl⟩, has⟩ := exists_lt_of_csInf_lt hS
      (show sInf S < sInf S + k*ε*h by linarith)
  refine ⟨a, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv t)]
  by_contra! hbad
  have ht0 : 0 ≤ t := ha.trans ht
  have hlow (s : ℝ) (hs : s ∈ Icc t (t+h)) : ε/2 ≤ v s := by
    have hab := (abs_le.mp (hlip t s ht0 (ht0.trans hs.1))).1
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hab
    have hmul : L*(s-t) ≤ L*h := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL.le
    have hEq : L*h = ε/2 := by dsimp [h]; field_simp
    linarith
  have hint : (∫ s in t..(t+h), (ε/2)) ≤ ∫ s in t..(t+h), v s := by
    apply intervalIntegral.integral_mono_on (by linarith : t ≤ t+h)
      (continuous_const.intervalIntegrable _ _) (hvd.continuous.intervalIntegrable _ _) hlow
  rw [intervalIntegral.integral_const] at hint
  simp only [smul_eq_mul] at hint
  have hslope : r t ≤ r a := by
    have hi : 0 ≤ ∫ s in a..t, v s :=
      intervalIntegral.integral_nonneg ht (fun s _ => hv s)
    have hi' := mul_nonneg (show 0 ≤ 2*k by positivity) hi
    linarith [hineq a t ht]
  have hmin : sInf S ≤ r (t+h) :=
    csInf_le hSb ⟨t+h, add_nonneg ht0 hh.le, rfl⟩
  have hlower : k*ε*h ≤ 2*k*(∫ s in t..(t+h), v s) := by
    have he : h*(ε/2) ≤ ∫ s in t..(t+h), v s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*k by positivity)]
  linarith [hineq t (t+h) (by linarith)]

/-- The quartic characteristic chart has the exact normalized Hamiltonian
equations, strict transverse Lyapunov sign, a cumulative square bound and
vanishing transverse amplitude on a bounded-slope forward path with bounded
square-amplitude derivative. -/
public theorem projective_flow_lyapunov :
    ∀ p : Problem,
      let observe : ℝ → ℝ := radialVelocity p
      0 < p.gamma → 0 < p.kappa → (∀ t, 0 < p.R t) →
      normalizedFlow p → (∀ t, chart p t = 0) →
      (∀ t, mixed p (x p t) (y p t) 1 (slope p t) ≤
        -p.kappa*transverseSquare p t) →
      (∀ t, p.pureFirst.value (x p t) (y p t) ≤ 0) →
      (∀ t, HasDerivAt (x p) (chartY p t-x p t*chartSlope p t) t ∧
        HasDerivAt (y p) (-chartX p t-y p t*chartSlope p t) t ∧
        HasDerivAt p.R (observe t) t ∧
        HasDerivAt (slope p) (slopeVelocity p t) t) ∧
      (∀ t, slopeVelocity p t ≤ -2*p.kappa*transverseSquare p t ∧
        (slopeVelocity p t < 0 ↔ x p t ≠ 0 ∨ y p t ≠ 0)) ∧
      (∀ a b, a ≤ b → 2*p.kappa*(∫ t in a..b, transverseSquare p t) ≤
        slope p a-slope p b) ∧
      ((∃ B, ∀ t ≥ 0, B ≤ slope p t) →
        (∃ C, ∀ t ≥ 0, ‖deriv (transverseSquare p) t‖ ≤ C) →
        Tendsto (transverseSquare p) atTop (nhds 0)) := by
  intro p observe hg hk hR hf hz hm hp
  have hprojective (t : ℝ) :
      HasDerivAt (x p) (chartY p t-x p t*chartSlope p t) t ∧
      HasDerivAt (y p) (-chartX p t-y p t*chartSlope p t) t ∧
      HasDerivAt p.R (radialVelocity p t) t ∧
      HasDerivAt (slope p) (slopeVelocity p t) t := by
    obtain ⟨ha,hw,hr,hp'⟩ := chart_derivatives p t hg.ne' (hR t).ne' hf
    refine ⟨ha,hw,hr,?_⟩
    apply hp'.congr_deriv
    rw [hz t, mul_zero, zero_add, slope_identity p t]
  have hnonneg (t : ℝ) : 0 ≤ transverseSquare p t := by
    unfold transverseSquare
    positivity
  have hsign (t : ℝ) : slopeVelocity p t ≤ -2*p.kappa*transverseSquare p t := by
    unfold slopeVelocity
    linarith [hm t,hp t]
  have hstrict (t : ℝ) : slopeVelocity p t < 0 ↔ x p t ≠ 0 ∨ y p t ≠ 0 := by
    constructor
    · intro hn
      by_contra! h
      have he : slopeVelocity p t = 0 := by
        unfold slopeVelocity mixed Quartic.value
        simp [h.1,h.2]
      linarith
    · intro h
      have hpos : 0 < transverseSquare p t := by
        unfold transverseSquare
        rcases h with hx | hy
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
      exact (hsign t).trans_lt (by nlinarith)
  have hx : Continuous (x p) := continuous_iff_continuousAt.2
    (fun t => (hprojective t).1.continuousAt)
  have hy : Continuous (y p) := continuous_iff_continuousAt.2
    (fun t => (hprojective t).2.1.continuousAt)
  have hs : Continuous (slope p) := continuous_iff_continuousAt.2
    (fun t => (hprojective t).2.2.2.continuousAt)
  have hv : Continuous (transverseSquare p) := by
    unfold transverseSquare
    fun_prop
  have hd : Continuous (slopeVelocity p) := by
    unfold slopeVelocity mixed Quadratic.value Quartic.value
    fun_prop
  have hint (a b : ℝ) (hab : a ≤ b) :
      2*p.kappa*(∫ t in a..b, transverseSquare p t) ≤ slope p a-slope p b := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hprojective t).2.2.2) (hd.intervalIntegrable (μ := volume) a b)
    have hm := intervalIntegral.integral_mono_on hab (hd.intervalIntegrable (μ := volume) a b)
      ((hv.const_mul (-2*p.kappa)).intervalIntegrable (μ := volume) a b) (fun t _ => hsign t)
    rw [hi, intervalIntegral.integral_const_mul] at hm
    linarith
  refine ⟨hprojective, fun t => ⟨hsign t,hstrict t⟩,hint,?_⟩
  have hvd : Differentiable ℝ (transverseSquare p) := by
    intro t
    exact (((hprojective t).1.pow 2).add ((hprojective t).2.1.pow 2)).differentiableAt
  intro hl hb
  exact tendsto_zero_of_lyapunov _ _ _ hk hnonneg hvd hl hb hint

end D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow
