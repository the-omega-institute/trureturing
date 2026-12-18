/- GID: D5/S3/Geometry/Clairaut/ParameterIntegration
   generality: G
   mirror-B: D5/B/S3/Geometry/Clairaut/ParameterIntegration
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Smooth parameter integrals, division through a zero scale, and scalar inversion. -/

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace D5.S3.Geometry.Clairaut

universe u

open Set Filter Function Metric MeasureTheory
open scoped Topology


section

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set H} {K : Set ℝ} {F : H → ℝ → E}
variable {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ H] [NormedSpace ℝ E] in
private theorem compact_parameter_bound (hK : IsCompact K) {r : ℝ} {x : H}
    (h : ContinuousOn (uncurry F) (s ×ˢ K)) (hBall : closedBall x r ⊆ s) :
    ∃ M : ℝ, ∀ y ∈ closedBall x r, ∀ t ∈ K, ‖F y t‖ ≤ M := by
  have hc := (isCompact_closedBall x r).prod hK
  obtain ⟨M,hM⟩ := (hc.image_of_continuousOn (h.mono (prod_mono hBall Subset.rfl))).isBounded.exists_norm_le
  exact ⟨M,fun y hy t ht => hM (uncurry F (y,t)) ⟨(y,t),⟨hy,ht⟩,rfl⟩⟩

omit [NormedSpace ℝ H] [ProperSpace H] [NormedSpace ℝ E] in
private theorem compact_parameter_slice_integrable
    (hK : IsCompact K) (hF : ContinuousOn (uncurry F) (s ×ˢ K)) {x : H} (hx : x ∈ s) :
    Integrable (F x) (μ.restrict K) := by
  have hp : ContinuousOn (fun t : ℝ => (x,t)) K := by fun_prop
  exact (hF.comp hp (fun _ ht => ⟨hx,ht⟩)).integrableOn_compact hK

omit [NormedSpace ℝ H] in
private theorem continuousOn_integral_of_compact_parameters
    (hs : IsOpen s) (hK : IsCompact K) (hF : ContinuousOn (uncurry F) (s ×ˢ K)) :
    ContinuousOn (fun x => ∫ t in K, F x t ∂μ) s := by
  intro x hx
  suffices hk : ContinuousAt (fun x => ∫ t in K, F x t ∂μ) x from hk.continuousWithinAt
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  have hClosed : closedBall x (r / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr)).trans hBall
  obtain ⟨M,hM⟩ := compact_parameter_bound hK hF hClosed
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hK.measure_lt_top (μ := μ)⟩
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ closedBall x (r/2) := closedBall_mem_nhds x (half_pos hr)
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M)
  · exact (show ∀ᶠ y in 𝓝 x, y ∈ closedBall x (r/2) from hNear).mono fun y hy =>
      (compact_parameter_slice_integrable hK hF (hClosed hy)).aestronglyMeasurable
  · exact (show ∀ᶠ y in 𝓝 x, y ∈ closedBall x (r/2) from hNear).mono fun y hy => (ae_restrict_mem hK.measurableSet).mono (hM y hy)
  · exact integrable_const M
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    have hCont : ContinuousOn (fun y : H => F y t) s := by
      exact hF.comp (f := fun y : H => (y,t)) (by fun_prop) (fun y hy => ⟨hy,ht⟩)
    exact (hCont.continuousAt (hs.mem_nhds hx)).tendsto

private theorem hasFDerivAt_integral_compact_parameters
    {D : H → ℝ → H →L[ℝ] E}
    (hs : IsOpen s) (hK : IsCompact K)
    (hF : ContinuousOn (uncurry F) (s ×ˢ K)) (hD : ContinuousOn (uncurry D) (s ×ˢ K))
    (hDiff : ∀ x ∈ s, ∀ t ∈ K, HasFDerivAt (fun y => F y t) (D x t) x)
    {x : H} (hx : x ∈ s) :
    HasFDerivAt (fun x => ∫ t in K, F x t ∂μ) (∫ t in K, D x t ∂μ) x := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  have hClosed : closedBall x (r / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr)).trans hBall
  obtain ⟨M,hM⟩ := compact_parameter_bound hK hD hClosed
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hK.measure_lt_top (μ := μ)⟩
  have hNear : closedBall x (r/2) ∈ 𝓝 x := closedBall_mem_nhds x (half_pos hr)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M) hNear
  · exact (show ∀ᶠ y in 𝓝 x, y ∈ closedBall x (r/2) from hNear).mono fun y hy =>
      (compact_parameter_slice_integrable hK hF (hClosed hy)).aestronglyMeasurable
  · exact compact_parameter_slice_integrable hK hF hx
  · exact (compact_parameter_slice_integrable hK hD hx).aestronglyMeasurable
  · exact (ae_restrict_mem hK.measurableSet).mono fun t ht y hy => hM y hy t ht
  · exact integrable_const M
  · exact (ae_restrict_mem hK.measurableSet).mono fun t ht y hy => hDiff y (hClosed hy) t ht

theorem contDiffOn_integral_of_compact_parameters {v : Set ℝ} (hs : IsOpen s)
    (hv : IsOpen v) (hK : IsCompact K) (hKv : K ⊆ v) {n : ℕ}
    (hF : ContDiffOn ℝ n (uncurry F) (s ×ˢ v)) :
    ContDiffOn ℝ n (fun x => ∫ t in K, F x t ∂μ) s := by
  induction n generalizing E with
  | zero =>
    exact contDiffOn_zero.mpr
      (continuousOn_integral_of_compact_parameters hs hK (hF.continuousOn.mono (prod_mono Subset.rfl hKv)))
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    let D (x : H) (t : ℝ) := fderiv ℝ (fun y => F y t) x
    have hD : ContDiffOn ℝ n (uncurry D) (s ×ˢ v) := by
      intro p hp
      have hSmooth := hF.contDiffAt ((hs.prod hv).mem_nhds hp)
      have hU : ContDiffAt ℝ (n+1 : ℕ) (uncurry (fun p : H × ℝ => fun x : H => F x p.2)) (p,p.1) :=
        hSmooth.comp (f := fun z : (H × ℝ) × H => (z.2,z.1.2)) (p,p.1) (by fun_prop)
      exact (hU.fderiv_succ (g := Prod.fst) contDiffAt_fst).contDiffWithinAt
    have hDF (x : H) (hx : x ∈ s) (t : ℝ) (ht : t ∈ K) :
        HasFDerivAt (fun y => F y t) (D x t) x := by
      have hSmooth := hF.contDiffAt ((hs.prod hv).mem_nhds (show (x,t) ∈ s ×ˢ v from ⟨hx,hKv ht⟩))
      exact ((hSmooth.comp (f := fun y : H => (y,t)) x (by fun_prop)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hI (x : H) (hx : x ∈ s) :
        HasFDerivAt (fun x => ∫ t in K, F x t ∂μ) (∫ t in K, D x t ∂μ) x :=
      hasFDerivAt_integral_compact_parameters hs hK
        (hF.continuousOn.mono (prod_mono Subset.rfl hKv))
        (hD.continuousOn.mono (prod_mono Subset.rfl hKv)) hDF hx
    refine ⟨fun x hx => (hI x hx).differentiableAt.differentiableWithinAt,fun h => ?_,?_⟩
    · exact absurd h (by simp)
    · exact (ih (F := D) hD).congr (fun x hx => (hI x hx).fderiv)

end

open Set Filter Function MeasureTheory
open scoped Topology Interval


section

variable {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def scaleDerivative (f : ℝ → H → E) (z : ℝ × H) : E :=
  deriv (fun scale => f scale z.2) z.1

omit [ProperSpace H] [CompleteSpace E] in
private theorem scaleDerivative_contDiffAt {f : ℝ → H → E} {z : ℝ × H} {n : ℕ}
    (hf : ContDiffAt ℝ (n+1 : ℕ) (uncurry f) z) :
    ContDiffAt ℝ n (scaleDerivative f) z := by
  have hl : ContDiffAt ℝ (n+1 : ℕ)
      (uncurry (fun (p : ℝ × H) (scale : ℝ) => f scale p.2)) (z,z.1) :=
    hf.comp (f := fun p : (ℝ × H) × ℝ => (p.2,p.1.2)) (z,z.1) (by fun_prop)
  rw [Nat.cast_succ] at hl
  have hr := hl.fderiv_succ (g := Prod.fst) contDiffAt_fst
  exact hr.clm_apply
    (contDiffAt_const : ContDiffAt ℝ n (fun _ : ℝ × H => (1 : ℝ)) z)

/-- Smooth division of a parameterized germ by the scale, after subtracting its value at zero. -/
theorem exists_scale_factor {f : ℝ → H → E} {s : Set H} {r : ℝ} {n : ℕ}
    (hs : IsOpen s) (hr : 0 < r)
    (hf : ContDiffOn ℝ (n+1 : ℕ) (uncurry f) (Ioo (-r) r ×ˢ s)) :
    ∃ q : ℝ × H → E, ContDiffOn ℝ n q (Ioo (-(r/2)) (r/2) ×ˢ s) ∧
      (∀ x ∈ s, q (0,x) = deriv (fun scale => f scale x) 0) ∧
      ∀ scale ∈ Ioo (-(r/2)) (r/2), ∀ x ∈ s, f scale x - f 0 x = scale • q (scale,x) := by
  let F (z : ℝ × H) (t : ℝ) := scaleDerivative f (t*z.1,z.2)
  let q (z : ℝ × H) := ∫ t in Icc (0:ℝ) 1, F z t
  have hD : ContDiffOn ℝ n (scaleDerivative f) (Ioo (-r) r ×ˢ s) := by
    intro z hz
    exact (scaleDerivative_contDiffAt (hf.contDiffAt ((isOpen_Ioo.prod hs).mem_nhds hz))).contDiffWithinAt
  have hF : ContDiffOn ℝ n (uncurry F)
      ((Ioo (-(r/2)) (r/2) ×ˢ s) ×ˢ Ioo (-2 : ℝ) 2) := by
    apply hD.comp (f := fun p : (ℝ × H) × ℝ => (p.2*p.1.1,p.1.2)) (by fun_prop)
    rintro ⟨⟨l,x⟩,t⟩ ⟨⟨hl,hx⟩,ht⟩
    refine ⟨?_,hx⟩
    change -r < t*l ∧ t*l < r
    have hL : |l| < r/2 := abs_lt.mpr hl
    have hT : |t| < 2 := abs_lt.mpr ht
    apply abs_lt.mp
    rw [abs_mul]
    calc
      |t| * |l| ≤ 2 * |l| := mul_le_mul_of_nonneg_right hT.le (abs_nonneg _)
      _ < r := by linarith
  refine ⟨q,contDiffOn_integral_of_compact_parameters (isOpen_Ioo.prod hs) isOpen_Ioo
    isCompact_Icc (Icc_subset_Ioo (by norm_num) (by norm_num)) hF,?_,?_⟩
  · intro x hx
    simp [q,F,scaleDerivative]
  · intro l hl x hx
    have hNear : uIcc (0:ℝ) l ⊆ Ioo (-r) r := by
      intro t ht
      have habs : |l| < r/2 := abs_lt.mpr hl
      have hBounds : uIcc (0:ℝ) l ⊆ Icc (-(r/2)) (r/2) :=
        uIcc_subset_Icc ⟨by linarith,by linarith⟩ ⟨hl.1.le,hl.2.le⟩
      exact ⟨by linarith [(hBounds ht).1],by linarith [(hBounds ht).2]⟩
    have hDiff : ∀ t ∈ uIcc (0:ℝ) l, DifferentiableAt ℝ (fun v => f v x) t := by
      intro t ht
      have hLocal := hf.contDiffAt ((isOpen_Ioo.prod hs).mem_nhds (show (t,x) ∈ Ioo (-r) r ×ˢ s from ⟨hNear ht,hx⟩))
      exact (hLocal.comp (f := fun v : ℝ => (v,x)) t (by fun_prop)).differentiableAt
        (by exact_mod_cast Nat.succ_ne_zero n)
    have hDeriv : ContinuousOn (deriv (fun v => f v x)) (uIcc (0:ℝ) l) := by
      apply hD.continuousOn.comp (f := fun v : ℝ => (v,x)) (by fun_prop)
      exact fun t ht => ⟨hNear ht,hx⟩
    calc
      f l x - f 0 x = ∫ t in (0:ℝ)..l, deriv (fun v => f v x) t :=
        (intervalIntegral.integral_deriv_eq_sub hDiff hDeriv.intervalIntegrable).symm
      _ = l • ∫ t in (0:ℝ)..1, F (l,x) t := by
        rw [show (∫ t in (0:ℝ)..1, F (l,x) t) =
            ∫ t in (0:ℝ)..1, deriv (fun v => f v x) (t*l) from rfl]
        simp [intervalIntegral.smul_integral_comp_mul_right]
      _ = l • q (l,x) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
        simp only [q,integral_Icc_eq_integral_Ioc]


end

/-- A jointly smooth local family anchored on the whole zero-scale face has a
jointly smooth divided profile. Its collapse value is the scale derivative. -/
theorem exists_divided_germ {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × P → E} {p : P} {n : ℕ}
    (hF : ContDiffAt ℝ (n+1 : ℕ) F (0,p))
    (hZero : ∀ᶠ q in 𝓝 p, F (0,q) = 0) :
    ∃ G : ℝ × P → E, ContDiffAt ℝ n G (0,p) ∧
      G (0,p) = deriv (fun l => F (l,p)) 0 ∧
      ∀ᶠ z in 𝓝 (0,p), F z = z.1 • G z := by
  let f (l : ℝ) (q : P) := F (l,q)
  have hLocal := hF.eventually (by simp)
  obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp hLocal
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨s,hSV,hOpen,hP⟩ := mem_nhds_iff.mp (inter_mem hv hZero)
  have hWin : Ioo (-r) r ⊆ u := by
    intro l hl
    apply hR
    simpa [Real.dist_eq,abs_lt] using hl
  have hD : ContDiffOn ℝ (n+1 : ℕ) (Function.uncurry f) (Ioo (-r) r ×ˢ s) := by
    intro z hz
    have he : ContDiffAt ℝ (n+1 : ℕ) F z := hs ⟨hWin hz.1,(hSV hz.2).1⟩
    exact he.contDiffWithinAt
  obtain ⟨G,hG,hC,hExact⟩ := exists_scale_factor hOpen hr hD
  have here : (0,p) ∈ Ioo (-(r/2)) (r/2) ×ˢ s := ⟨⟨by linarith,by linarith⟩,hP⟩
  have hNear := (isOpen_Ioo.prod hOpen).mem_nhds here
  refine ⟨G,hG.contDiffAt hNear,hC _ hP,?_⟩
  filter_upwards [hNear] with z hz
  have he := hExact _ hz.1 _ hz.2
  change F (z.1,z.2) - F (0,z.2) = z.1 • G (z.1,z.2) at he
  have h0 : F (0,z.2) = 0 := (hSV hz.2).2
  rw [h0,sub_zero] at he
  exact he

open Filter Function MeasureTheory Metric Set
open scoped Interval Topology

/-- A smooth germ averaged over a fixed unit segment stays smooth when the
segment shrinks along the scale coordinate. -/
theorem scale_weighted_average_contDiffAt
    {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × P → E} {weight : ℝ → ℝ} {p : P} {n : ℕ}
    (hF : ContDiffAt ℝ n F (0,p)) (hW : ContDiff ℝ n weight) :
    ContDiffAt ℝ n (fun z : ℝ × P => ∫ t in (0:ℝ)..1, weight t • F (t*z.1,z.2)) (0,p) := by
  have hLocal := hF.eventually (by simp)
  obtain ⟨r, hr, hNear⟩ := Metric.eventually_nhds_iff.mp hLocal
  let s := Metric.ball ((0,p) : ℝ × P) (r/2)
  let K (z : ℝ × P) (t : ℝ) := weight t • F (t*z.1,z.2)
  have hK : ContDiffOn ℝ n (uncurry K) (s ×ˢ Ioo (-2 : ℝ) 2) := by
    rintro ⟨⟨l,q⟩,t⟩ ⟨hz,ht⟩
    have hState : |l| < r/2 ∧ dist q p < r/2 := by
      simpa only [s, mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using hz
    have hTime : |t| < 2 := abs_lt.mpr ht
    have hInput : dist (t*l,q) (0,p) < r := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_mul]
      exact ⟨(mul_le_mul_of_nonneg_right hTime.le (abs_nonneg _)).trans_lt (by linarith [hState.1]),
        hState.2.trans (by linarith)⟩
    have hGerm := (hNear hInput).comp
      (f := fun z : (ℝ × P) × ℝ => (z.2*z.1.1,z.1.2)) ((l,q),t) (by fun_prop)
    exact (((hW.contDiffAt).comp (f := Prod.snd) ((l,q),t) contDiffAt_snd).smul hGerm).contDiffWithinAt
  have hInterval : Icc (0 : ℝ) 1 ⊆ Ioo (-2) 2 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hAverage := contDiffOn_integral_of_compact_parameters (μ := volume)
    isOpen_ball isOpen_Ioo isCompact_Icc hInterval hK
  have hAt : (0,p) ∈ s := mem_ball_self (by positivity)
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  exact hAverage.contDiffAt (isOpen_ball.mem_nhds hAt)

open Set Filter Function MeasureTheory Metric
open scoped Topology Interval


section

variable {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Joint smoothness of the averaged kernel at coalescing endpoints. -/
theorem intervalIntegral_factor_coalescing {F : ℝ → H → E} {a : ℝ} {p : H} {n : ℕ}
    (hF : ContDiffAt ℝ n (uncurry F) (a,p)) :
    ∃ Q : ℝ × ℝ × H → E, ContDiffAt ℝ n Q (a,a,p) ∧ (∀ x y, Q (x,x,y) = F x y) ∧
      ∀ z, (∫ t in z.1..z.2.1, F t z.2.2) = (z.2.1-z.1) • Q z := by
  have hSmooth : ∀ᶠ q in 𝓝 (a,p), ContDiffAt ℝ n (uncurry F) q :=
    hF.eventually (by simp)
  obtain ⟨r,hr,hNear⟩ := Metric.eventually_nhds_iff.mp hSmooth
  let s := ball (a,a,p) (r/6)
  let K (z : ℝ × ℝ × H) (t : ℝ) := F (z.1 + t * (z.2.1-z.1)) z.2.2
  have hs : IsOpen s := isOpen_ball
  have hs0 : (a,a,p) ∈ s := mem_ball_self (by positivity)
  have hK : ContDiffOn ℝ n (uncurry K) (s ×ˢ Ioo (-2 : ℝ) 2) := by
    intro q hq
    rcases q with ⟨⟨x,y,w⟩,t⟩
    rcases hq with ⟨hq,ht⟩
    have hDistances : dist x a < r/6 ∧ dist y a < r/6 ∧ dist w p < r/6 := by
      simpa only [s,mem_ball,Prod.dist_eq,max_lt_iff] using hq
    have hx : |x-a| < r/6 := by simpa [Real.dist_eq] using hDistances.1
    have hy : |y-a| < r/6 := by simpa [Real.dist_eq] using hDistances.2.1
    have hW : |y-x| < r/3 := by
      calc
        |y-x| = |(y-a)-(x-a)| := by congr 1; ring
        _ ≤ |y-a| + |x-a| := abs_sub _ _
        _ < r/3 := by linarith
    have hT : |t| < 2 := abs_lt.mpr ht
    have hQ : dist (x+t*(y-x),w) (a,p) < r := by
      rw [Prod.dist_eq,max_lt_iff]
      refine ⟨?_,hDistances.2.2.trans (by linarith)⟩
      change dist (x+t*(y-x)) a < r
      rw [Real.dist_eq,show x+t*(y-x)-a = (x-a)+t*(y-x) by ring]
      apply (abs_add_le _ _).trans_lt
      rw [abs_mul]
      have ht' := mul_le_mul_of_nonneg_right hT.le (abs_nonneg (y-x))
      linarith
    apply (hNear hQ).comp (f := fun q : (ℝ × ℝ × H) × ℝ =>
      (q.1.1+q.2*(q.1.2.1-q.1.1),q.1.2.2)) ((x,y,w),t) (by fun_prop)
      |>.contDiffWithinAt
  have integralSmooth : ContDiffAt ℝ n (fun z => ∫ t in Icc (0:ℝ) 1, K z t) (a,a,p) :=
    (contDiffOn_integral_of_compact_parameters hs isOpen_Ioo isCompact_Icc
      (Icc_subset_Ioo (by norm_num) (by norm_num)) hK).contDiffAt (hs.mem_nhds hs0)
  have hEq : (fun z : ℝ × ℝ × H => ∫ t in z.1..z.2.1, F t z.2.2) =
      fun z => (z.2.1-z.1) • ∫ t in Icc (0:ℝ) 1, K z t := by
    funext z
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have hShift :
        (∫ t in z.1..z.2.1, F t z.2.2) =
          ∫ t in (0:ℝ)..(z.2.1-z.1), F (t+z.1) z.2.2 := by
      simpa only [zero_add,sub_add_cancel] using
        (intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := z.2.1-z.1)
          (fun t => F t z.2.2) z.1).symm
    rw [hShift]
    simpa only [zero_mul,one_mul,K,add_comm] using
      (intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1)
        (f := fun t => F (t+z.1) z.2.2) (z.2.1-z.1)).symm
  refine ⟨fun z => ∫ t in Icc (0:ℝ) 1, K z t,integralSmooth,?_,congrFun hEq⟩
  intro x y
  simp [K]

theorem contDiffAt_intervalIntegral_coalescing {F : ℝ → H → E} {a : ℝ} {p : H} {n : ℕ}
    (hF : ContDiffAt ℝ n (uncurry F) (a,p)) :
    ContDiffAt ℝ n (fun z : ℝ × ℝ × H => ∫ t in z.1..z.2.1, F t z.2.2) (a,a,p) := by
  obtain ⟨Q,hQ,_,heq⟩ := intervalIntegral_factor_coalescing hF
  rw [funext heq]
  exact (by fun_prop : ContDiffAt ℝ n (fun z : ℝ × ℝ × H => z.2.1-z.1) (a,a,p)).smul hQ

end

open Set Filter
open scoped Topology

section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private noncomputable def coordinateChange (L : (ℝ × H) →L[ℝ] ℝ)
    (hL : L (1,0) ≠ 0) : (ℝ × H) ≃L[ℝ] (ℝ × H) where
  toFun z := (L z,z.2)
  invFun z := ((z.1-L (0,z.2))/L (1,0),z.2)
  map_add' x y := by simp
  map_smul' c x := by simp
  left_inv z := by
    have h : z = z.1 • ((1:ℝ),(0:H)) + (0,z.2) := by simp
    apply Prod.ext
    · change (L z - L (0,z.2))/L (1,0) = z.1
      have hMap := congrArg (fun z => L z) h
      simp only [map_add,map_smul,smul_eq_mul] at hMap
      rw [hMap,add_sub_cancel_right,mul_div_cancel_right₀ _ hL]
    · rfl
  right_inv z := by
    apply Prod.ext
    · change L ((z.1-L (0,z.2))/L (1,0),z.2) = z.1
      have heq : ((z.1-L (0,z.2))/L (1,0),z.2) =
          ((z.1-L (0,z.2))/L (1,0)) • ((1:ℝ),(0:H)) + (0,z.2) := by simp
      rw [heq, map_add, map_smul]
      simp [hL]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Keep all parameters fixed and invert one scalar readout in the distinguished coordinate. -/
theorem scalar_readout_inverse {F : ℝ × H → ℝ} {a : ℝ} {p : H} {n : ℕ}
    (hn : 0 < n) (hF : ContDiffAt ℝ n F (a,p))
    (hDerivative : deriv (fun x => F (x,p)) a ≠ 0) :
    ∃ solve : ℝ × H → ℝ, ContDiffAt ℝ n solve (F (a,p),p) ∧ solve (F (a,p),p) = a ∧
      ∀ᶠ q in 𝓝 (F (a,p),p), F (solve q,q.2) = q.1 := by
  have hn' : (n : WithTop ENat) ≠ 0 := by exact_mod_cast hn.ne'
  let L := fderiv ℝ F (a,p)
  have hL : HasFDerivAt F L (a,p) := (hF.differentiableAt hn').hasFDerivAt
  have hSlice : HasDerivAt (fun x => F (x,p)) (L (1,0)) a := by
    have hd := hL.comp (f := fun x : ℝ => (x,p)) a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a p)
    exact hd.hasDerivAt
  let D := coordinateChange L (hSlice.deriv ▸ hDerivative)
  let J (z : ℝ × H) := (F z,z.2)
  have hSmooth : ContDiffAt ℝ n J (a,p) := hF.prodMk contDiffAt_snd
  have hD : HasFDerivAt J D.toContinuousLinearMap (a,p) :=
    hL.prodMk (ContinuousLinearMap.snd ℝ ℝ H).hasFDerivAt
  let T := hSmooth.toOpenPartialHomeomorph J hD hn'
  have h0 : T.symm (F (a,p),p) = (a,p) :=
    hSmooth.localInverse_apply_image hD hn'
  have hT : ContDiffAt ℝ n T.symm (F (a,p),p) := hSmooth.to_localInverse hD hn'
  have hMem : (F (a,p),p) ∈ T.target :=
    hSmooth.image_mem_toOpenPartialHomeomorph_target hD hn'
  refine ⟨fun q => (T.symm q).1,contDiffAt_fst.comp _ hT,congrArg Prod.fst h0,?_⟩
  filter_upwards [T.open_target.mem_nhds hMem] with q hq
  have hEq : J (T.symm q) = q := T.right_inv hq
  have hSecond := congrArg (fun z : ℝ × H => z.2) hEq
  have hq₂ : (T.symm q).2 = q.2 := hSecond
  have hFirst := congrArg (fun z : ℝ × H => z.1) hEq
  change F (T.symm q) = q.1 at hFirst
  calc
    F (((T.symm q).1),q.2) = F (T.symm q) := by rw [← hq₂]
    _ = q.1 := hFirst

end

end D5.S3.Geometry.Clairaut
