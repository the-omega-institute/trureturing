/- GID: D5/S3/Geometry/Nijenhuis/ReverseAttachment
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/ReverseAttachment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reverse attachment and uniqueness in original physical time. -/

import D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Function Polynomial
open scoped Topology Interval
open D5.S3.Geometry.Nijenhuis.SimpleWallRegularization

namespace D5.S3.Geometry.Nijenhuis.ReverseAttachment

noncomputable section

def Φ : Phase → Phase := companionPhase ∘ foldPhase

/-- Ordered real roots and their cotangent coordinates on the companion chart. -/
def orderedRoots (z : Phase) : Phase :=
  let d := Real.sqrt (z.1.1^2 - 4*z.1.2)
  let x := (-z.1.1+d)/2
  let y := (-z.1.1-d)/2
  ((x,y), (-z.2.1+y*z.2.2, -z.2.1+x*z.2.2))

private theorem roots_base (z : Phase) (hd : 0 < z.1.1^2-4*z.1.2) :
    (orderedRoots z).1.2 < (orderedRoots z).1.1 ∧
    -(orderedRoots z).1.1-(orderedRoots z).1.2 = z.1.1 ∧ (orderedRoots z).1.1*(orderedRoots z).1.2 = z.1.2 := by
  have h := Real.sq_sqrt hd.le
  have hp := Real.sqrt_pos.2 hd
  dsimp [orderedRoots]
  refine ⟨by linarith, by ring, ?_⟩
  nlinarith only [h]

private theorem companion_roots (z : Phase) (hd : 0 < z.1.1^2-4*z.1.2) :
    companionPhase (orderedRoots z) = z := by
  obtain ⟨hxy, hw, hz⟩ := roots_base z hd
  refine Prod.ext (Prod.ext hw hz) (Prod.ext ?_ ?_)
  · dsimp [companionPhase]
    apply (div_eq_iff (sub_ne_zero.mpr hxy.ne')).2
    change (orderedRoots z).1.2 * (-z.2.1 + (orderedRoots z).1.1*z.2.2) -
      (orderedRoots z).1.1 * (-z.2.1 + (orderedRoots z).1.2*z.2.2) = _
    ring
  · dsimp [companionPhase]
    apply (div_eq_iff (sub_ne_zero.mpr hxy.ne')).2
    change (-z.2.1 + (orderedRoots z).1.1*z.2.2) -
      (-z.2.1 + (orderedRoots z).1.2*z.2.2) = _
    ring

/-- The ordered separated chart reconstructs the original cotangent state. -/
theorem roots_chart (z : Phase) (hd : 0 < z.1.1^2-4*z.1.2) :
    (orderedRoots z).1.2 < (orderedRoots z).1.1 ∧
    -(orderedRoots z).1.1-(orderedRoots z).1.2 = z.1.1 ∧ (orderedRoots z).1.1*(orderedRoots z).1.2 = z.1.2 ∧
    companionPhase (orderedRoots z) = z :=
  ⟨(roots_base z hd).1, (roots_base z hd).2.1, (roots_base z hd).2.2, companion_roots z hd⟩

theorem roots_companion (s : Phase) (hxy : s.1.2 < s.1.1) :
    orderedRoots (companionPhase s) = s := by
  rcases s with ⟨⟨x,y⟩,p,r⟩
  change y < x at hxy
  have hd : Real.sqrt ((-x-y)^2-4*(x*y)) = x-y := by
    rw [show (-x-y)^2-4*(x*y) = (x-y)^2 by ring, Real.sqrt_sq (sub_nonneg.mpr hxy.le)]
  have hx : (-(-x-y)+(x-y))/2 = x := by ring
  have hy : (-(-x-y)-(x-y))/2 = y := by ring
  simp only [orderedRoots, companionPhase, hd, hx, hy]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp <;> field_simp [sub_ne_zero.mpr hxy.ne'] <;> ring

/-- Choose the sheet whose regularized normal covector is negative. -/
private def lift (s : Phase) : Phase :=
  let u := if 0 < s.2.2 then Real.sqrt (-s.1.2) else -Real.sqrt (-s.1.2)
  ((s.1.1,u), (s.2.1,-2*u*s.2.2))

private theorem fold_lift (s : Phase) (hy : s.1.2 < 0) :
    foldPhase (lift s) = s := by
  have hs := Real.sq_sqrt (neg_nonneg.mpr hy.le)
  have hp := Real.sqrt_pos.2 (neg_pos.mpr hy)
  have hu : (lift s).1.2 ≠ 0 := by unfold lift; split <;> linarith
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · change -(lift s).1.2^2 = s.1.2
    unfold lift
    split <;> nlinarith only [hs]
  · change (-2*(lift s).1.2*s.2.2)/(-2*(lift s).1.2) = _
    field_simp [hu]

private theorem lift_fold (s : Phase) (hu : s.1.2 ≠ 0) (hP : s.2.2 < 0) :
    lift (foldPhase s) = s := by
  have hs : Real.sqrt (-(-s.1.2^2)) = |s.1.2| := by rw [neg_neg, Real.sqrt_sq_eq_abs]
  have huv : (lift (foldPhase s)).1.2 = s.1.2 := by
    dsimp only [lift, foldPhase]
    rw [hs]
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · rw [ite_eq_right (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hP.le (by linarith))),
        abs_of_neg hneg, neg_neg]
    · rw [ite_eq_left (div_pos_of_neg_of_neg hP (by linarith)), abs_of_pos hpos]
  refine Prod.ext (Prod.ext rfl huv) (Prod.ext rfl ?_)
  change -2*(lift (foldPhase s)).1.2*(s.2.2/(-2*s.1.2)) = _
  rw [huv]
  field_simp [hu]

private theorem lift_diff (s : Phase) (hy : s.1.2 < 0) (hr : s.2.2 ≠ 0) :
    DifferentiableAt ℝ lift s := by
  have hcont : ContinuousAt (fun s : Phase => s.2.2) s := by fun_prop
  by_cases h : 0 < s.2.2
  · have he := hcont.eventually (Ioi_mem_nhds h)
    apply DifferentiableAt.congr_of_eventuallyEq
      (f := fun q : Phase =>
        ((q.1.1, Real.sqrt (-q.1.2)), (q.2.1, -2*Real.sqrt (-q.1.2)*q.2.2)))
    · fun_prop (disch := exact (neg_pos.mpr hy).ne')
    · filter_upwards [he] with q hq
      simp [lift, show 0 < q.2.2 from hq]
  · have hn : s.2.2 < 0 := lt_of_le_of_ne (le_of_not_gt h) hr
    have he := hcont.eventually (Iio_mem_nhds hn)
    apply DifferentiableAt.congr_of_eventuallyEq
      (f := fun q : Phase =>
        ((q.1.1, -Real.sqrt (-q.1.2)), (q.2.1, -2*(-Real.sqrt (-q.1.2))*q.2.2)))
    · fun_prop (disch := exact (neg_pos.mpr hy).ne')
    · filter_upwards [he] with q hq
      simp [lift, show ¬ 0 < q.2.2 from not_lt.mpr (le_of_lt hq)]

private theorem Φ_diff (s : Phase) (hu : s.1.2 ≠ 0) (hd : s.1.1+s.1.2^2 ≠ 0) :
    DifferentiableAt ℝ Φ s := by
  have hden : -2*s.1.2 ≠ 0 := mul_ne_zero (by norm_num) hu
  have hf : DifferentiableAt ℝ foldPhase s := by
    unfold foldPhase
    fun_prop (disch := exact hden)
  have hc : DifferentiableAt ℝ companionPhase (foldPhase s) := by
    have hd' : (foldPhase s).1.1-(foldPhase s).1.2 ≠ 0 := by simpa [foldPhase] using hd
    unfold companionPhase
    fun_prop (disch := exact hd')
  exact hc.comp _ hf

private theorem Φ_derivative_injective (s : Phase) (hx : 0 < s.1.1)
    (hu : s.1.2 ≠ 0) (hP : s.2.2 < 0) :
    Injective (fderiv ℝ Φ s) := by
  have hd : 0 < s.1.1+s.1.2^2 := by positivity
  have hy : (foldPhase s).1.2 < 0 := neg_neg_of_pos (sq_pos_of_ne_zero hu)
  have hr : (foldPhase s).2.2 ≠ 0 :=
    div_ne_zero hP.ne (mul_ne_zero (by norm_num) hu)
  have hxy : (foldPhase s).1.2 < (foldPhase s).1.1 := hy.trans hx
  have hrΦ := roots_companion (foldPhase s) hxy
  change orderedRoots (Φ s) = foldPhase s at hrΦ
  have hdisc : 0 < (Φ s).1.1^2 - 4*(Φ s).1.2 := by
    change 0 < (-s.1.1 - -(s.1.2^2))^2 - 4*(s.1.1 * -(s.1.2^2))
    rw [show (-s.1.1 - -(s.1.2^2))^2 - 4*(s.1.1 * -(s.1.2^2)) =
      (s.1.1+s.1.2^2)^2 by ring]
    positivity
  have hR : DifferentiableAt ℝ orderedRoots (Φ s) := by
    unfold orderedRoots
    fun_prop (disch := exact hdisc.ne')
  have hL : DifferentiableAt ℝ lift (orderedRoots (Φ s)) := by
    rw [hrΦ]
    exact lift_diff _ hy hr
  let Ψ := lift ∘ orderedRoots
  have hΨ : DifferentiableAt ℝ Ψ (Φ s) := hL.comp _ hR
  have h1 : ContinuousAt (fun q : Phase => q.1.1) s := by fun_prop
  have h2 : ContinuousAt (fun q : Phase => q.1.2) s := by fun_prop
  have h3 : ContinuousAt (fun q : Phase => q.2.2) s := by fun_prop
  have hId : Ψ ∘ Φ =ᶠ[𝓝 s] id := by
    filter_upwards [h1.eventually (Ioi_mem_nhds hx),
      h2.eventually (isOpen_ne.mem_nhds hu), h3.eventually (Iio_mem_nhds hP)]
      with q hqx hqu hqP
    have hlt : (foldPhase q).1.2 < (foldPhase q).1.1 :=
      (neg_neg_of_pos (sq_pos_of_ne_zero hqu)).trans hqx
    change lift (orderedRoots (companionPhase (foldPhase q))) = q
    rw [roots_companion _ hlt, lift_fold _ hqu hqP]
  have hcomp := hΨ.hasFDerivAt.comp s (Φ_diff s hu hd.ne').hasFDerivAt
  have hi : (fderiv ℝ Ψ (Φ s)).comp (fderiv ℝ Φ s) = ContinuousLinearMap.id ℝ Phase := by
    rw [← (hcomp.congr_of_eventuallyEq hId.symm).fderiv, fderiv_id]
  intro v w hvw
  have h := congrArg (fun A : Phase →L[ℝ] Phase => A v = A w) hi
  exact Eq.mp h (congrArg (fderiv ℝ Ψ (Φ s)) hvw)

private theorem normal_field (c : ℝ[X]) (E : ℝ) (s : Phase)
    (hx : 0 < s.1.1) :
    (hamiltonianField (liftedHamiltonian c E) s).1.2 =
      -s.2.2/(4*(s.1.1+s.1.2^2)) := by
  let v : Phase := ((0,0),(0,1))
  let d := s.1.1+s.1.2^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hG := (analytic_liftedHamiltonian c E s hx.ne' hd.ne').differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s
  have h := hG.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hp := (((hasDerivAt_id (0 : ℝ)).const_add s.2.2).pow 2).div_const 8
  have hp' := (hp.const_sub
    (s.1.2^2*(separatedEnergy c s.1.1 s.2.1-E*d)+c.eval (-s.1.2^2))).div_const d
  have hp'' : HasDerivAt (fun t : ℝ => liftedHamiltonian c E (s+t • v))
      (-s.2.2/(4*d)) 0 := by
    convert hp' using 1
    · ext t
      simp [liftedHamiltonian, K, Prod.smul_mk, smul_eq_mul, v, d]
    · simp only [id_eq, add_zero]
      ring_nf
  exact h.deriv.symm.trans hp''.deriv


private def firstIntegral (c : ℝ[X]) (z : Phase) : ℝ :=
  F c z.1.1 z.1.2 z.2.1 z.2.2

private def normalSquare (c : ℝ[X]) (E J y : ℝ) : ℝ :=
  8*(c.eval y + J*y - E*y^2)

private theorem normal_energy (c : ℝ[X]) (E J : ℝ) (z : Phase)
    (hd : 0 < z.1.1^2-4*z.1.2) (hx : 0 < (orderedRoots z).1.1) (hz : z.1.2 ≠ 0)
    (hE : originalHamiltonian c z = E) (hJ : firstIntegral c z = J) :
    -4*(orderedRoots z).1.2*(orderedRoots z).2.2^2 = normalSquare c E J (orderedRoots z).1.2 := by
  obtain ⟨hlt, _, hp⟩ := roots_base z hd
  have hy : (orderedRoots z).1.2 ≠ 0 := fun h => hz (by simp [h] at hp; exact hp.symm)
  have hlevels := (separated_integrals c hlt.ne' hx.ne' hy (orderedRoots z).2.1 (orderedRoots z).2.2).2.2
  change firstIntegral c (companionPhase (orderedRoots z)) =
    (orderedRoots z).1.2 * originalHamiltonian c (companionPhase (orderedRoots z)) -
      separatedEnergy c (orderedRoots z).1.2 (orderedRoots z).2.2 at hlevels
  rw [companion_roots z hd, hE, hJ, separatedEnergy] at hlevels
  have hh := congrArg (fun w : ℝ => w * (orderedRoots z).1.2) hlevels
  have hcancel : c.eval (orderedRoots z).1.2 / (orderedRoots z).1.2 * (orderedRoots z).1.2 =
      c.eval (orderedRoots z).1.2 := div_mul_cancel₀ _ hy
  rw [sub_mul, add_mul, hcancel] at hh
  unfold normalSquare
  linear_combination -8*hh

private theorem lift_normal (s : Phase) (hy : s.1.2 < 0) (hr : s.2.2 ≠ 0) :
    (lift s).2.2 < 0 ∧ (lift s).2.2^2 = -4*s.1.2*s.2.2^2 ∧
      (lift s).1.2^2 = -s.1.2 ∧ s.1.2*s.2.2 = (lift s).1.2*(lift s).2.2/2 := by
  have hs := Real.sq_sqrt (neg_nonneg.mpr hy.le)
  have hp := Real.sqrt_pos.2 (neg_pos.mpr hy)
  have hu : (lift s).1.2^2 = -s.1.2 := by unfold lift; split <;> nlinarith only [hs]
  have hP : (lift s).2.2 = -2*(lift s).1.2*s.2.2 := rfl
  refine ⟨?_, ?_, hu, ?_⟩
  · unfold lift
    split
    · exact mul_neg_of_neg_of_pos (by linarith) (by assumption)
    · rename_i h
      exact mul_neg_of_pos_of_neg (by linarith) (lt_of_le_of_ne (le_of_not_gt h) hr)
  · rw [hP]
    linear_combination 4*s.2.2^2*hu
  · rw [hP]
    linear_combination s.2.2*hu

def liftedField (c : ℝ[X]) (E : ℝ) : Phase → Phase :=
  hamiltonianField (liftedHamiltonian c E)

theorem liftedField_smooth (c : ℝ[X]) (E : ℝ) (s : Phase) (hx : 0 < s.1.1) :
    ContDiffAt ℝ 1 (liftedField c E) s := by
  have hd : 0 < s.1.1+s.1.2^2 := by positivity
  have h0 : ContDiffAt ℝ 1 (fderiv ℝ (liftedHamiltonian c E)) s :=
    (analytic_liftedHamiltonian c E s hx.ne' hd.ne').fderiv.contDiffAt
  have h (e : Phase) : ContDiffAt ℝ 1 (fun s => fderiv ℝ (liftedHamiltonian c E) s e) s :=
    h0.clm_apply contDiffAt_const
  exact ((h _).prodMk (h _)).prodMk ((h _).neg.prodMk (h _).neg)

private theorem reverse_field (c : ℝ[X]) (E : ℝ) {η γ : ℝ → Phase} {t σ : ℝ} {v : Phase}
    (hη : HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t)
    (hγ : HasDerivAt γ v t) (hproj : Φ ∘ γ =ᶠ[𝓝 t] η)
    (hx : 0 < (γ t).1.1) (hu : (γ t).1.2 ≠ 0) (hP : (γ t).2.2 < 0)
    (hE : originalHamiltonian c (η t) = E) :
    HasDerivAt γ ((σ / (γ t).1.2^2) • liftedField c E (γ t)) t := by
  have hd : 0 < (γ t).1.1+(γ t).1.2^2 := by positivity
  have heq : Φ (γ t) = η t := hproj.eq_of_nhds
  have hlevel : liftedHamiltonian c E (γ t) = 0 := by
    have he := (canonical_regularization c E hx.ne' hu hd.ne' (γ t).2.1 (γ t).2.2).2.1
    change liftedHamiltonian c E (γ t) =
      (γ t).1.2^2*(originalHamiltonian c (Φ (γ t)) - E) at he
    rwa [heq, hE, sub_self, mul_zero] at he
  have hpush := original_field_transport c E (γ t) hx.ne' hu hd.ne' hlevel
  change fderiv ℝ Φ (γ t) (liftedField c E (γ t)) =
    (γ t).1.2^2 • hamiltonianField (originalHamiltonian c) (Φ (γ t)) at hpush
  have hder := (Φ_diff (γ t) hu hd.ne').hasFDerivAt.comp_hasDerivAt t hγ
  have hvel := (hder.congr_of_eventuallyEq hproj.symm).unique hη
  have hEq : v = (σ / (γ t).1.2^2) • liftedField c E (γ t) := by
    apply Φ_derivative_injective (γ t) hx hu hP
    rw [map_smul, hpush, heq, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hu)]
    exact hvel
  rwa [← hEq]


/-- The original solution in an outward parameter. The paper's physical time
is recovered as `t = σ*q`, where `σ = 1` on the right and `σ = -1` on the left. -/
def OriginalSide (c : ℝ[X]) (E J a p σ : ℝ) (η : ℝ → Phase) : Prop :=
  (∀ᶠ q in 𝓝[>] (0 : ℝ), (η q).1.2 ≠ 0 ∧
    HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η q)) q ∧
    originalHamiltonian c (η q) = E ∧ F c (η q).1.1 (η q).1.2 (η q).2.1 (η q).2.2 = J) ∧
  Tendsto (fun q => ((η q).1, (η q).2.1)) (𝓝[>] (0 : ℝ)) (𝓝 ((-a,0),-p))

section
variable (c : ℝ[X]) (E J : ℝ)

private theorem originalSide_lift {a p σ : ℝ} {η : ℝ → Phase}
    (ha : 0 < a) (hc : 0 < c.eval 0) (hη : OriginalSide c E J a p σ η) :
    let P₀ := -Real.sqrt (8*c.eval 0)
    let β := lift ∘ orderedRoots ∘ η
    Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 ((a,0),(p,P₀))) ∧
    ∀ᶠ q in 𝓝[>] (0 : ℝ),
      0 < (β q).1.1 ∧ (β q).1.2 ≠ 0 ∧ (β q).2.2 < 0 ∧
      Φ (β q) = η q ∧
      HasDerivAt β ((σ / (β q).1.2^2) • liftedField c E (β q)) q := by
  dsimp only
  let l := 𝓝[>] (0 : ℝ)
  let β := lift ∘ orderedRoots ∘ η
  let x := fun q => (orderedRoots (η q)).1.1
  let y := fun q => (orderedRoots (η q)).1.2
  let r := fun q => (orderedRoots (η q)).2.2
  let d := fun q => (η q).1.1^2-4*(η q).1.2
  have hwlim : Tendsto (fun q => (η q).1.1) l (𝓝 (-a)) :=
    (show Continuous (fun s : (ℝ × ℝ) × ℝ => s.1.1) by fun_prop).continuousAt.tendsto.comp hη.2
  have hzlim : Tendsto (fun q => (η q).1.2) l (𝓝 0) :=
    (show Continuous (fun s : (ℝ × ℝ) × ℝ => s.1.2) by fun_prop).continuousAt.tendsto.comp hη.2
  have hpwlim : Tendsto (fun q => (η q).2.1) l (𝓝 (-p)) :=
    (show Continuous (fun s : (ℝ × ℝ) × ℝ => s.2) by fun_prop).continuousAt.tendsto.comp hη.2
  have hdlim : Tendsto d l (𝓝 (a^2)) := by
    simpa only [d, neg_sq, mul_zero, sub_zero] using
      (hwlim.pow 2).sub (tendsto_const_nhds.mul hzlim (a := (4 : ℝ)))
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdlim
  rw [Real.sqrt_sq ha.le] at hsqrt
  have hxlim : Tendsto x l (𝓝 a) := by
    simpa only [x, orderedRoots, d, comp_apply, show (- -a + a) / 2 = a by ring] using (hwlim.neg.add hsqrt).div_const 2
  have hylim : Tendsto y l (𝓝 0) := by
    simpa only [y, orderedRoots, d, comp_apply, show (- -a - a) / 2 = 0 by ring] using (hwlim.neg.sub hsqrt).div_const 2
  have hNlim : Tendsto (normalSquare c E J ∘ y) l (𝓝 (8*c.eval 0)) := by
    have hn : Continuous (normalSquare c E J) := by
      unfold normalSquare
      exact continuous_const.mul ((c.continuous.add (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_id.pow 2)))
    simpa [normalSquare] using hn.continuousAt.tendsto.comp hylim
  have hnormal : ∀ᶠ q in l, 0 < d q ∧ 0 < x q ∧ y q < 0 ∧ r q ≠ 0 ∧
      (β q).2.2 = -Real.sqrt (normalSquare c E J (y q)) ∧
      (β q).1.2^2 = -y q ∧ y q*r q = (β q).1.2*(β q).2.2/2 := by
    filter_upwards [hdlim.eventually (Ioi_mem_nhds (sq_pos_of_pos ha)),
      hxlim.eventually (Ioi_mem_nhds ha), hNlim.eventually (Ioi_mem_nhds (by positivity)), hη.1]
      with q hd hx hn hq
    have he := normal_energy c E J (η q) hd hx hq.1 hq.2.2.1 hq.2.2.2
    have hpos : 0 < -4*y q*(r q)^2 := he.symm ▸ hn
    have hy : y q < 0 := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg (r q)))) hpos
    have hr : r q ≠ 0 := by
      intro h
      simp [h] at hpos
    obtain ⟨hP, hsq, hu, hyr⟩ := lift_normal (orderedRoots (η q)) hy hr
    change (β q).2.2 < 0 at hP
    change (β q).2.2^2 = _ at hsq
    have hsq' := hsq.trans he
    have hP' : (β q).2.2 = -Real.sqrt (normalSquare c E J (y q)) := by
      rw [← hsq', Real.sqrt_sq_eq_abs, abs_of_neg hP, neg_neg]
    exact ⟨hd, hx, hy, hr, hP', hu, hyr⟩
  have hPlim : Tendsto (fun q => (β q).2.2) l (𝓝 (-Real.sqrt (8*c.eval 0))) :=
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hNlim).neg).congr'
      (hnormal.mono fun _ h => h.2.2.2.2.1.symm)
  have hulim : Tendsto (fun q => (β q).1.2) l (𝓝 0) := by
    have h : Tendsto (fun q => |(β q).1.2|) l (𝓝 0) := by
      have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hylim.neg
      rw [neg_zero, Real.sqrt_zero] at ht
      apply ht.congr'
      filter_upwards [hnormal] with q hq
      change Real.sqrt (-y q) = _
      rw [← hq.2.2.2.2.2.1, Real.sqrt_sq_eq_abs]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h)
  have hplim : Tendsto (fun q => (β q).2.1) l (𝓝 p) := by
    have hnum := (hulim.mul hPlim).div_const 2 |>.sub ((hxlim.sub hylim).mul hpwlim)
    have hlim := hnum.div hxlim ha.ne'
    have heq : (0 * (-Real.sqrt (8*c.eval 0)) / 2 - (a - 0) * -p)/a = p := by
      field_simp
      ring
    rw [heq] at hlim
    apply hlim.congr'
    filter_upwards [hnormal] with q hq
    change ((β q).1.2*(β q).2.2/2-(x q-y q)*(η q).2.1)/x q = (orderedRoots (η q)).2.1
    rw [← hq.2.2.2.2.2.2]
    have hrq : r q = -(η q).2.1+x q*(η q).2.2 := rfl
    rw [hrq]
    apply (div_eq_iff hq.2.1.ne').2
    change _ = (-(η q).2.1+y q*(η q).2.2)*x q
    ring
  refine ⟨(hxlim.prodMk_nhds hulim).prodMk_nhds (hplim.prodMk_nhds hPlim), ?_⟩
  have hchart : ∀ᶠ q in l, 0 < d q ∧ 0 < x q ∧ y q < 0 ∧ r q ≠ 0 ∧
      Φ (β q) = η q := hnormal.mono fun q hq => by
    refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, ?_⟩
    change companionPhase (foldPhase (lift (orderedRoots (η q)))) = η q
    rw [fold_lift _ hq.2.2.1, companion_roots _ hq.1]
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hchart.and hnormal).and hη.1)
  filter_upwards [Ioo_mem_nhdsGT hb] with q hq
  obtain ⟨⟨⟨hd, hx, hy, hr, hproj⟩, _, _, _, _, hP, hu, _⟩, _, hderiv, hE, _⟩ := hsub hq
  have hp : (β q).2.2 < 0 := by
    rw [hP]
    have hm := normal_energy c E J (η q) hd hx (hsub hq).2.1 hE (hsub hq).2.2.2.2
    rw [← hm]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (mul_pos (by linarith) (sq_pos_of_ne_zero hr)))
  have hne : (β q).1.2 ≠ 0 := fun hz => by simp [hz] at hu; linarith
  refine ⟨hx, hne, hp, hproj, ?_⟩
  have hR : DifferentiableAt ℝ orderedRoots (η q) := by
    unfold orderedRoots
    fun_prop (disch := exact hd.ne')
  have hL := ((lift_diff _ hy hr).comp _ hR).hasFDerivAt.comp_hasDerivAt q hderiv
  have he : Φ ∘ β =ᶠ[𝓝 q] η := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with v hv
    exact (hsub hv).1.1.2.2.2.2
  exact reverse_field c E hderiv hL he hx hne hp hE

private theorem positive_coordinate_inverse {v v' : ℝ → ℝ}
    (hv0 : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hv : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < v' q ∧ HasDerivAt v (v' q) q) :
    ∃ b > 0, ∃ d > 0, ∃ Q : ℝ → ℝ, Q 0 = 0 ∧ ContinuousOn Q (Icc 0 d) ∧
      (∀ q ∈ Ioo 0 b, v q ∈ Ioo 0 d ∧ Q (v q) = q) ∧
      (∀ w ∈ Ioo 0 d, Q w ∈ Ioo 0 b ∧ v (Q w) = w ∧
        HasDerivAt Q (v' (Q w))⁻¹ w) := by
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  let b := b₀/2
  have hb : 0 < b := half_pos hb₀
  have hbb : b < b₀ := half_lt_self hb₀
  let V : ℝ → ℝ := fun q => if q = 0 then 0 else v q
  have hV0 : V 0 = 0 := by simp [V]
  have hcon : ContinuousOn V (Icc 0 b) := by
    intro q hq
    by_cases hq0 : q = 0
    · subst q
      have hlim : ContinuousWithinAt V (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hV0]
        apply hv0.congr'
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with w hw
        simp [V, (show 0 < w from hw).ne']
      simpa only [Ioi_insert] using hlim.insert.mono
        (show Icc (0 : ℝ) b ⊆ insert 0 (Ioi 0) by rw [Ioi_insert]; exact fun _ h => h.1)
    · have hD := (hsub ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), hq.2.trans_lt hbb⟩).2
      have he : V =ᶠ[𝓝 q] v := by
        filter_upwards [isOpen_ne.mem_nhds hq0] with w hw
        simp [V, hw]
      exact (hD.congr_of_eventuallyEq he).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn V (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcon
    rw [interior_Icc]
    intro q hq
    have hD := hsub ⟨hq.1, hq.2.trans hbb⟩
    have he : V =ᶠ[𝓝 q] v := by
      filter_upwards [Ioi_mem_nhds hq.1] with w hw
      simp [V, (show 0 < w from hw).ne']
    rw [(hD.2.congr_of_eventuallyEq he).deriv]
    exact hD.1
  let d := V b
  have hd : 0 < d := by
    have hh := hmono (show 0 ∈ Icc 0 b from ⟨le_rfl,hb.le⟩) ⟨hb.le,le_rfl⟩ hb
    simpa only [hV0] using hh
  have himage : V '' Icc 0 b = Icc 0 d := by
    rw [hcon.image_Icc_of_monotoneOn hb.le hmono.monotoneOn, hV0]
  let e : Icc 0 b ≃o Icc 0 d :=
    (hmono.orderIso V (Icc 0 b)).trans (Set.orderIsoOfEq _ _ himage)
  have he (q : Icc 0 b) : (e q).val = V q := rfl
  let Q : ℝ → ℝ := fun w => if hw : w ∈ Icc 0 d then (e.symm ⟨w,hw⟩).val else 0
  have hQ (w : ℝ) (hw : w ∈ Icc 0 d) : Q w = (e.symm ⟨w,hw⟩).val := dite_eq_left hw
  have hleft (q : ℝ) (hq : q ∈ Icc 0 b) : Q (V q) = q := by
    have hm : V q ∈ Icc 0 d := (e ⟨q,hq⟩).2
    rw [hQ _ hm]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨q,hq⟩)
  have hright (w : ℝ) (hw : w ∈ Icc 0 d) : Q w ∈ Icc 0 b ∧ V (Q w) = w := by
    rw [hQ w hw]
    exact ⟨(e.symm ⟨w,hw⟩).2, congrArg Subtype.val (e.apply_symm_apply ⟨w,hw⟩)⟩
  have hQ0 : Q 0 = 0 := by simpa only [hV0] using hleft 0 ⟨le_rfl,hb.le⟩
  have hQc : ContinuousOn Q (Icc 0 d) := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp e.symm.continuous).congr fun w => (hQ w w.2).symm)
  have hmap (q : ℝ) (hq : q ∈ Ioo 0 b) : v q ∈ Ioo 0 d := by
    have hvq : V q = v q := by simp [V, hq.1.ne']
    refine ⟨?_, ?_⟩
    · simpa only [hV0, hvq] using hmono ⟨le_rfl,hb.le⟩ (Ioo_subset_Icc_self hq) hq.1
    · simpa only [hvq] using hmono (Ioo_subset_Icc_self hq) ⟨hb.le,le_rfl⟩ hq.2
  have hmapQ (w : ℝ) (hw : w ∈ Ioo 0 d) : Q w ∈ Ioo 0 b ∧ v (Q w) = w := by
    obtain ⟨hm, he⟩ := hright w (Ioo_subset_Icc_self hw)
    have h₁ : 0 < Q w := by
      refine lt_of_le_of_ne hm.1 ?_
      intro h
      rw [← h, hV0] at he
      exact hw.1.ne' he.symm
    have h₂ : Q w < b := by
      refine lt_of_le_of_ne hm.2 ?_
      intro h
      rw [h] at he
      exact hw.2.ne he.symm
    exact ⟨⟨h₁,h₂⟩, by simpa [V,h₁.ne'] using he⟩
  refine ⟨b,hb,d,hd,Q,hQ0,hQc, ?_, ?_⟩
  · intro q hq
    exact ⟨hmap q hq, by simpa [V,hq.1.ne'] using hleft q (Ioo_subset_Icc_self hq)⟩
  · intro w hw
    obtain ⟨hm, he⟩ := hmapQ w hw
    have hnh : Ioo 0 d ∈ 𝓝 w := Ioo_mem_nhds hw.1 hw.2
    have hD := hsub ⟨hm.1,hm.2.trans hbb⟩
    exact ⟨hm, he, HasDerivAt.of_local_left_inverse
      (hQc.continuousAt (Filter.mem_of_superset hnh Ioo_subset_Icc_self))
      hD.2 hD.1.ne' ((show ∀ᶠ w in 𝓝 _, w ∈ Ioo 0 d from hnh).mono fun w hw => (hmapQ w hw).2)⟩

private def normalSpeed (c : ℝ[X]) (E : ℝ) (s : Phase) : ℝ :=
  (liftedField c E s).1.2

private def coordinateField (σ : ℝ) (s : Phase × ℝ) : Phase × ℝ :=
  ((σ / normalSpeed c E s.1) • liftedField c E s.1, s.1.1.2^2 / normalSpeed c E s.1)

private theorem coordinateField_smooth (σ : ℝ) (s : Phase × ℝ)
    (hx : 0 < s.1.1.1) (hv : normalSpeed c E s.1 ≠ 0) :
    ContDiffAt ℝ 1 (coordinateField c E σ) s := by
  have hX : ContDiffAt ℝ 1 (fun w : Phase × ℝ => liftedField c E w.1) s :=
    (liftedField_smooth c E s.1 hx).comp s contDiffAt_fst
  have hN : ContDiffAt ℝ 1 (fun w : Phase × ℝ => normalSpeed c E w.1) s := hX.fst.snd
  have h1 : ContDiffAt ℝ 1 (fun w : Phase × ℝ => σ / normalSpeed c E w.1) s :=
    contDiffAt_const.div hN hv
  have h2 : ContDiffAt ℝ 1 (fun w : Phase × ℝ => w.1.1.2^2) s := by fun_prop
  exact (h1.smul hX).prodMk (h2.div hN hv)

private theorem lift_by_coordinate {a p σ : ℝ} {η : ℝ → Phase}
    (ha : 0 < a) (hc : 0 < c.eval 0) (hσ : σ^2 = 1) (hη : OriginalSide c E J a p σ η) :
    let A : Phase × ℝ := (((a,0),(p,-Real.sqrt (8*c.eval 0))),0)
    ∃ b > 0, ∃ d > 0, ∃ v : ℝ → ℝ, ∃ Γ : ℝ → Phase × ℝ,
      Γ 0 = A ∧ HasDerivWithinAt Γ (coordinateField c E σ A) (Ici 0) 0 ∧
      (∀ w ∈ Ioo 0 d, HasDerivAt Γ (coordinateField c E σ (Γ w)) w ∧
        0 < (Γ w).2 ∧ Φ (Γ w).1 = η (Γ w).2) ∧
      (∀ q ∈ Ioo 0 b, v q ∈ Ioo 0 d ∧ (Γ (v q)).2 = q) ∧
      Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  dsimp only
  let A : Phase := ((a,0),(p,-Real.sqrt (8*c.eval 0)))
  let β := lift ∘ orderedRoots ∘ η
  let u := fun q => (β q).1.2
  let v := fun q => σ*u q
  obtain ⟨hβ, hder⟩ := originalSide_lift c E J ha hc hη
  have hulim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (show Continuous (fun s : Phase => s.1.2) by fun_prop).continuousAt.tendsto.comp hβ
  have hvlim : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hulim (a := σ)
  let v' := fun q => normalSpeed c E (β q) / u q^2
  have hvel : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < v' q ∧ HasDerivAt v (v' q) q := by
    filter_upwards [hder] with q hq
    obtain ⟨hx, hu, hP, _, hd⟩ := hq
    have hvel : 0 < normalSpeed c E (β q) := by
      unfold normalSpeed liftedField
      rw [normal_field c E _ hx]
      exact div_pos (neg_pos.mpr hP) (by positivity)
    refine ⟨div_pos hvel (sq_pos_of_ne_zero hu), ?_⟩
    let pr : Phase →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    have h := (pr.hasFDerivAt.comp_hasDerivAt q hd).const_mul σ
    change HasDerivAt v (σ * ((σ/u q^2)*normalSpeed c E (β q))) q at h
    convert h using 1
    change normalSpeed c E (β q)/u q^2 = _
    calc
      _ = σ^2 * (normalSpeed c E (β q)/u q^2) := by rw [hσ, one_mul]
      _ = _ := by ring
  obtain ⟨b,hb,d,hd,Q,hQ0,hQc,hBQ,hDQ⟩ := positive_coordinate_inverse hvlim hvel
  have hQlim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := hQc 0 (show (0 : ℝ) ∈ Icc 0 d from ⟨le_rfl,hd.le⟩)
      rw [ContinuousWithinAt, hQ0] at h
      exact h.mono_left (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioc_mem_nhdsGT hd) Ioc_subset_Icc_self))
    · filter_upwards [Ioo_mem_nhdsGT hd] with w hw
      exact (hDQ w hw).1.1
  have hnear : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < (β (Q w)).1.1 ∧
      (β (Q w)).1.2 ≠ 0 ∧ (β (Q w)).2.2 < 0 ∧ Φ (β (Q w)) = η (Q w) ∧
      HasDerivAt β ((σ / (β (Q w)).1.2^2) • liftedField c E (β (Q w))) (Q w) :=
    hQlim.eventually hder
  obtain ⟨d₁, hd₁, hsub₁⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hnear.and (Ioo_mem_nhdsGT hd))
  let Γ : ℝ → Phase × ℝ := fun w => if w = 0 then (A,0) else (β (Q w),Q w)
  have hΓ0 : Γ 0 = (A,0) := by simp [Γ]
  have hΓlim : ContinuousWithinAt Γ (Ioi 0) 0 := by
    rw [ContinuousWithinAt,hΓ0]
    have hlim := (hβ.comp hQlim).prodMk_nhds (tendsto_nhdsWithin_iff.mp hQlim).1
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with w hw
    simp [Γ, β, (show 0 < w from hw).ne']
  have hΓw (w : ℝ) (hw : w ∈ Ioo 0 d₁) :
      HasDerivAt Γ (coordinateField c E σ (Γ w)) w ∧
        0 < (Γ w).2 ∧ Φ (Γ w).1 = η (Γ w).2 := by
    obtain ⟨⟨hx, hu, hP, hproj, hβd⟩, hwd⟩ := hsub₁ hw
    obtain ⟨hqw, _, hQd⟩ := hDQ w hwd
    have he : Γ =ᶠ[𝓝 w] (fun w => (β (Q w),Q w)) := by
      filter_upwards [Ioi_mem_nhds hw.1] with z hz
      simp [Γ, (show 0 < z from hz).ne']
    have hval : Γ w = (β (Q w),Q w) := he.eq_of_nhds
    refine ⟨?_, by simpa only [hval] using hqw.1, by simpa only [hval] using hproj⟩
    rw [hval]
    have hs0 : 0 < normalSpeed c E (β (Q w)) := by
      unfold normalSpeed liftedField
      rw [normal_field c E _ hx]
      exact div_pos (neg_pos.mpr hP) (by positivity)
    have hh := ((hβd.scomp w hQd).prodMk hQd).congr_of_eventuallyEq he
    convert hh using 1
    rw [smul_smul]
    change ((σ / normalSpeed c E (β (Q w))) • liftedField c E (β (Q w)),
        u (Q w)^2 / normalSpeed c E (β (Q w))) =
      (((normalSpeed c E (β (Q w)) / u (Q w)^2)⁻¹ * (σ/u (Q w)^2)) •
          liftedField c E (β (Q w)), (normalSpeed c E (β (Q w)) / u (Q w)^2)⁻¹)
    have hun : u (Q w) ≠ 0 := hu
    congr 1
    · congr 1
      field_simp [hun, hs0.ne']
    · field_simp [hun, hs0.ne']
  have hspd : normalSpeed c E A ≠ 0 := by
    unfold normalSpeed liftedField
    rw [normal_field c E A ha]
    dsimp [A]
    rw [neg_neg, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact ne_of_gt (div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity))
  have hX := (coordinateField_smooth c E σ (A,0) ha hspd).continuousAt
  have hl : Tendsto (fun w => deriv Γ w) (𝓝[>] (0 : ℝ)) (𝓝 (coordinateField c E σ (A,0))) := by
    have ht := hX.tendsto.comp (show Tendsto Γ (𝓝[>] (0 : ℝ)) (𝓝 (A,0)) from hΓ0 ▸ hΓlim)
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsGT hd₁] with w hw
    exact (hΓw w hw).1.deriv.symm
  have hder0 := hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioo 0 d₁) (e := coordinateField c E σ (A,0))
    (fun w hw => (hΓw w hw).1.differentiableAt.differentiableWithinAt)
    (hΓlim.mono Ioo_subset_Ioi_self) (Ioo_mem_nhdsGT hd₁) hl
  have hsmall : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ Ioo 0 b ∧ v q < d₁ :=
    (show ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ Ioo 0 b from Ioo_mem_nhdsGT hb).and (hvlim.eventually (Iio_mem_nhds hd₁))
  obtain ⟨b₁,hb₁,hB₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨b₁,hb₁,d₁,hd₁,v,Γ,hΓ0,hder0,hΓw,?_,hvlim⟩
  intro q hq
  obtain ⟨hqb,hqd⟩ := hB₁ hq
  obtain ⟨hqv,hqQ⟩ := hBQ q hqb
  exact ⟨⟨hqv.1,hqd⟩, by simpa [Γ,hqv.1.ne'] using hqQ⟩

private theorem right_ode_unique {V : Phase × ℝ → Phase × ℝ} {A : Phase × ℝ}
    (hV : ContDiffAt ℝ 1 V A) {g₁ g₂ : ℝ → Phase × ℝ} (h₁ : g₁ 0 = A) (h₂ : g₂ 0 = A)
    (h₁₀ : HasDerivWithinAt g₁ (V A) (Ici 0) 0)
    (h₂₀ : HasDerivWithinAt g₂ (V A) (Ici 0) 0)
    (h₁d : ∀ᶠ w in 𝓝[>] (0 : ℝ), HasDerivAt g₁ (V (g₁ w)) w)
    (h₂d : ∀ᶠ w in 𝓝[>] (0 : ℝ), HasDerivAt g₂ (V (g₂ w)) w) :
    g₁ =ᶠ[𝓝[>] (0 : ℝ)] g₂ := by
  obtain ⟨K,U,hU,hLip⟩ := hV.exists_lipschitzOnWith
  have h₁U : ∀ᶠ w in 𝓝[>] (0 : ℝ), g₁ w ∈ U := by
    apply (h₁₀.continuousWithinAt.mono Ioi_subset_Ici_self).eventually
    rwa [h₁]
  have h₂U : ∀ᶠ w in 𝓝[>] (0 : ℝ), g₂ w ∈ U := by
    apply (h₂₀.continuousWithinAt.mono Ioi_subset_Ici_self).eventually
    rwa [h₂]
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((h₁d.and h₂d).and (h₁U.and h₂U))
  have hA : A ∈ U := mem_of_mem_nhds hU
  have hcont {g : ℝ → Phase × ℝ} (h₀ : HasDerivWithinAt g (V A) (Ici 0) 0)
      (hd : ∀ w ∈ Ioc 0 δ, HasDerivAt g (V (g w)) w) :
      ContinuousOn g (Icc 0 δ) := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with he | hp
    · subst w
      exact h₀.continuousWithinAt.mono Icc_subset_Ici_self
    · exact (hd w ⟨hp,hw.2⟩).continuousAt.continuousWithinAt
  have hder {g : ℝ → Phase × ℝ} (hval : g 0 = A)
      (h₀ : HasDerivWithinAt g (V A) (Ici 0) 0)
      (hd : ∀ w ∈ Ioc 0 δ, HasDerivAt g (V (g w)) w) :
      ∀ w ∈ Ico 0 δ, HasDerivWithinAt g (V (g w)) (Ici w) w := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with he | hp
    · subst w
      rwa [hval]
    · exact (hd w ⟨hp,hw.2.le⟩).hasDerivWithinAt
  have hmem {g : ℝ → Phase × ℝ} (hval : g 0 = A)
      (hh : ∀ w ∈ Ioc 0 δ, g w ∈ U) : ∀ w ∈ Ico 0 δ, g w ∈ U := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with he | hp
    · subst w
      rwa [hval]
    · exact hh w ⟨hp,hw.2.le⟩
  have hd₁ : ∀ w ∈ Ioc 0 δ, HasDerivAt g₁ (V (g₁ w)) w := fun _ hw => (hsub hw).1.1
  have hd₂ : ∀ w ∈ Ioc 0 δ, HasDerivAt g₂ (V (g₂ w)) w := fun _ hw => (hsub hw).1.2
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => V) (s := fun _ => U) (fun _ _ => hLip)
    (hcont h₁₀ hd₁) (hder h₁ h₁₀ hd₁) (hmem h₁ fun _ hw => (hsub hw).2.1)
    (hcont h₂₀ hd₂) (hder h₂ h₂₀ hd₂) (hmem h₂ fun _ hw => (hsub hw).2.2)
    (h₁.trans h₂.symm)
  filter_upwards [Ioc_mem_nhdsGT hδ] with w hw
  exact heq (Ioc_subset_Icc_self hw)

/-- A fixed physical side and matched finite wall data determine a unique
germ in the original companion cotangent chart. -/
theorem originalSide_unique {a p σ : ℝ} {η₁ η₂ : ℝ → Phase}
    (ha : 0 < a) (hc : 0 < c.eval 0) (hσ : σ^2 = 1)
    (h₁ : OriginalSide c E J a p σ η₁) (h₂ : OriginalSide c E J a p σ η₂) :
    η₁ =ᶠ[𝓝[>] (0 : ℝ)] η₂ := by
  let A : Phase := ((a,0),(p,-Real.sqrt (8*c.eval 0)))
  obtain ⟨b₁,hb₁,d₁,hd₁,v₁,Γ₁,hΓ₁,h₁₀,hw₁,hq₁,hlim₁⟩ :=
    lift_by_coordinate c E J ha hc hσ h₁
  obtain ⟨b₂,hb₂,d₂,hd₂,v₂,Γ₂,hΓ₂,h₂₀,hw₂,_,_⟩ :=
    lift_by_coordinate c E J ha hc hσ h₂
  have hspd : normalSpeed c E A ≠ 0 := by
    unfold normalSpeed liftedField
    rw [normal_field c E A ha]
    dsimp [A]
    rw [neg_neg, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact ne_of_gt (div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity))
  have heq := right_ode_unique (coordinateField_smooth c E σ (A,0) ha hspd) hΓ₁ hΓ₂ h₁₀ h₂₀
    ((show ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioo 0 d₁ from Ioo_mem_nhdsGT hd₁).mono
      fun w hw => (hw₁ w hw).1)
    ((show ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioo 0 d₂ from Ioo_mem_nhdsGT hd₂).mono
      fun w hw => (hw₂ w hw).1)
  have hv : Tendsto v₁ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hlim₁, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hb₁] with q hq
    exact (hq₁ q hq).1.1
  filter_upwards [Ioo_mem_nhdsGT hb₁, hv.eventually (Ioo_mem_nhdsGT hd₂), hv.eventually heq]
    with q hq hq₂ he
  obtain ⟨hm,hval⟩ := hq₁ q hq
  have hproj₁ := (hw₁ _ hm).2.2
  have hproj₂ := (hw₂ _ hq₂).2.2
  rw [← he] at hproj₂
  rw [hval] at hproj₁ hproj₂
  exact hproj₁.symm.trans hproj₂

/-- The signed lifted solution and its physical clock, with their exact open
time domains. The original equations are imposed only at nonzero physical times. -/
structure PhysicalLift (a p P : ℝ) (γ : ℝ → Phase) (b : ℝ) (S : ℝ → ℝ) : Prop where
  wall : γ 0 = ((a,0),(p,P))
  normal : HasDerivAt (fun τ => (γ τ).1.2) (-P/(4*a)) 0
  transverse : -P/(4*a) ≠ 0
  radius : 0 < b
  lower : physicalClock (fun τ => (γ τ).1.2) (-b) < 0
  upper : 0 < physicalClock (fun τ => (γ τ).1.2) b
  clock_mono : StrictMonoOn (physicalClock (fun τ => (γ τ).1.2)) (Icc (-b) b)
  lifted : ∀ τ ∈ Ioo (-b) b,
    HasDerivAt (physicalClock (fun τ => (γ τ).1.2)) ((γ τ).1.2^2) τ ∧
    HasDerivAt γ (liftedField c E (γ τ)) τ ∧ 0 < (γ τ).1.1 ∧
    liftedHamiltonian c E (γ τ) = 0 ∧ liftedIntegral c E (γ τ).1.1 (γ τ).2.1 = J
  inverse_zero : S 0 = 0
  inverse_continuous : ContinuousOn S
    (Ioo (physicalClock (fun τ => (γ τ).1.2) (-b)) (physicalClock (fun τ => (γ τ).1.2) b))
  inverse_maps : MapsTo S
    (Ioo (physicalClock (fun τ => (γ τ).1.2) (-b)) (physicalClock (fun τ => (γ τ).1.2) b))
    (Ioo (-b) b)
  clock_inverse : ∀ t ∈
    Ioo (physicalClock (fun τ => (γ τ).1.2) (-b)) (physicalClock (fun τ => (γ τ).1.2) b),
    physicalClock (fun τ => (γ τ).1.2) (S t) = t
  inverse_clock : ∀ τ ∈ Ioo (-b) b, S (physicalClock (fun τ => (γ τ).1.2) τ) = τ
  original : ∀ t ∈
    Ioo (physicalClock (fun τ => (γ τ).1.2) (-b)) (physicalClock (fun τ => (γ τ).1.2) b),
    t ≠ 0 →
    let η := Φ ∘ γ ∘ S
    HasDerivAt η (hamiltonianField (originalHamiltonian c) (η t)) t ∧
    originalHamiltonian c (η t) = E ∧ F c (η t).1.1 (η t).1.2 (η t).2.1 (η t).2.2 = J
  wall_limit : Tendsto (fun t =>
    (((Φ ∘ γ ∘ S) t).1, ((Φ ∘ γ ∘ S) t).2.1)) (𝓝[≠] (0 : ℝ)) (𝓝 ((-a,0),-p))
  scaled_momentum : Tendsto (fun t => (γ (S t)).1.2 * ((Φ ∘ γ ∘ S) t).2.2)
    (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(2*a)))

private theorem physicalLift_exists {a p P : ℝ}
    (ha : 0 < a) (hc : 0 < c.eval 0) (hP : P^2 = 8*c.eval 0)
    (hp : separatedEnergy c a p = a*E-J) :
    ∃ γ b S, PhysicalLift c E J a p P γ b S := by
  obtain ⟨γ,hγ,hn,ht,b,hb,S,_,hl,hr,hm,hγd,hS0,hSc,hSm,hTS,hST,hphys,hlim,hmom⟩ :=
    exists_original_physical_branches c E J ha hc p P hP hp
  exact ⟨γ,b,S,hγ,hn,ht,hb,hl,hr,hm,hγd,hS0,hSc,hSm,hTS,hST,hphys,hlim,hmom⟩

private theorem PhysicalLift.eventually_offWall {a p P : ℝ} {γ : ℝ → Phase} {b : ℝ} {S : ℝ → ℝ}
    (h : PhysicalLift c E J a p P γ b S) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let u := fun τ => (γ τ).1.2
      t ∈ Ioo (physicalClock u (-b)) (physicalClock u b) ∧ t ≠ 0 ∧
      u (S t) ≠ 0 ∧ HasDerivAt S ((u (S t))^2)⁻¹ t := by
  let u := fun τ => (γ τ).1.2
  let T := physicalClock u
  let I := Ioo (T (-b)) (T b)
  have hI : I ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds h.lower h.upper
  have hSc : ContinuousAt S 0 := h.inverse_continuous.continuousAt hI
  have hu0 : (γ 0).1.2 = 0 := congrArg (fun s : Phase => s.1.2) h.wall
  have hsl : Tendsto (fun τ => u τ / τ) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(4*a))) := by
    simpa only [hu0, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul] using h.normal.tendsto_slope_zero
  have htS : Tendsto S (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    have hs0 : Tendsto S (𝓝[≠] (0 : ℝ)) (𝓝 (S 0)) := hSc.tendsto.mono_left nhdsWithin_le_nhds
    rw [h.inverse_zero] at hs0
    refine ⟨hs0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hI,
      self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t ht hn
    change S t ≠ 0
    intro hz
    have he := h.clock_inverse t ht
    rw [hz] at he
    exact hn (by simpa [T, physicalClock] using he.symm)
  have huS := htS.eventually (hsl.eventually (isOpen_ne.mem_nhds h.transverse))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hI,
    self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ), huS] with t ht hn hu
  change u (S t) / S t ≠ 0 at hu
  have huv : u (S t) ≠ 0 := fun hz => hu (by simp [hz])
  have hit : I ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hit' : ∀ᶠ v in 𝓝 t, v ∈ I := hit
  exact ⟨ht,hn,huv,HasDerivAt.of_local_left_inverse (h.inverse_continuous.continuousAt hit)
    (h.lifted _ (h.inverse_maps ht)).1 (pow_ne_zero _ huv)
    (hit'.mono fun v hv => h.clock_inverse v hv)⟩

theorem outward_tendsto {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun q : ℝ => σ*q) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun q : ℝ => q) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using tendsto_const_nhds.mul h (a := σ)
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hq
    exact mul_ne_zero hσ (show 0 < q from hq).ne'

private theorem PhysicalLift.originalSide {a p P : ℝ} {γ : ℝ → Phase} {b : ℝ} {S : ℝ → ℝ}
    (h : PhysicalLift c E J a p P γ b S) {σ : ℝ} (hσ : σ ≠ 0) :
    OriginalSide c E J a p σ (fun q => Φ (γ (S (σ*q)))) := by
  let η := Φ ∘ γ ∘ S
  let u := fun τ => (γ τ).1.2
  have hparam := outward_tendsto hσ
  refine ⟨?_, h.wall_limit.comp hparam⟩
  filter_upwards [hparam.eventually (h.eventually_offWall c E J)] with q hq
  obtain ⟨ht,ht0,hu,_⟩ := hq
  obtain ⟨hd,hE,hJ⟩ := h.original _ ht ht0
  have hx := (h.lifted _ (h.inverse_maps ht)).2.2.1
  refine ⟨?_, hd.scomp q ((hasDerivAt_id q).const_mul σ) |>.congr_deriv (by simp), hE,hJ⟩
  change (γ (S (σ*q))).1.1 * -(u (S (σ*q)))^2 ≠ 0
  exact mul_ne_zero hx.ne' (neg_ne_zero.mpr (pow_ne_zero _ hu))

private theorem PhysicalLift.inverse_sign {a p P : ℝ} {γ : ℝ → Phase} {b : ℝ} {S : ℝ → ℝ}
    (h : PhysicalLift c E J a p P γ b S) {t : ℝ}
    (ht : t ∈ Ioo (physicalClock (fun τ => (γ τ).1.2) (-b))
      (physicalClock (fun τ => (γ τ).1.2) b)) :
    (0 < S t ↔ 0 < t) ∧ (S t < 0 ↔ t < 0) := by
  let T := physicalClock (fun τ => (γ τ).1.2)
  have hT0 : T 0 = 0 := intervalIntegral.integral_same
  have h0 : (0 : ℝ) ∈ Icc (-b) b := ⟨(neg_lt_zero.mpr h.radius).le,h.radius.le⟩
  have hSt := Ioo_subset_Icc_self (h.inverse_maps ht)
  have hclock : T (S t) = t := h.clock_inverse t ht
  constructor
  · constructor
    · intro hlt
      have hh : T 0 < T (S t) := h.clock_mono h0 hSt hlt
      simpa only [hT0,hclock] using hh
    · intro hlt
      by_contra! hh
      have hle : T (S t) ≤ T 0 := h.clock_mono.monotoneOn hSt h0 hh
      exact hlt.not_ge (by simpa only [hT0,hclock] using hle)
  · constructor
    · intro hlt
      have hh : T (S t) < T 0 := h.clock_mono hSt h0 hlt
      simpa only [hT0,hclock] using hh
    · intro hlt
      by_contra! hh
      have hle : T 0 ≤ T (S t) := h.clock_mono.monotoneOn h0 hSt hh
      exact hlt.not_ge (by simpa only [hT0,hclock] using hle)


/-- Every original one-sided germ with the matched wall data attaches to the
two-sided regularized solution via the exact integral clock. The result permits
either signed lifted initial covector and both physical sides. -/
theorem reverse_attachment {a p P : ℝ}
    (ha : 0 < a) (hc : 0 < c.eval 0) (hP : P^2 = 8*c.eval 0)
    (hp : separatedEnergy c a p = a*E-J) :
    ∃ γ b S, PhysicalLift c E J a p P γ b S ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ),
        let u := fun τ => (γ τ).1.2
        t ∈ Ioo (physicalClock u (-b)) (physicalClock u b) ∧ S t ∈ Ioo (-b) b ∧
        (0 < S t ↔ 0 < t) ∧ (S t < 0 ↔ t < 0) ∧
        u (S t) ≠ 0 ∧ HasDerivAt S ((u (S t))^2)⁻¹ t) ∧
      ∀ σ : ℝ, σ^2 = 1 →
        let η := fun q : ℝ => Φ (γ (S (σ*q)))
        OriginalSide c E J a p σ η ∧
        ∀ ζ : ℝ → Phase, OriginalSide c E J a p σ ζ → ζ =ᶠ[𝓝[>] (0 : ℝ)] η := by
  obtain ⟨γ,b,S,h⟩ := physicalLift_exists c E J ha hc hP hp
  refine ⟨γ,b,S,h,?_,?_⟩
  · filter_upwards [h.eventually_offWall c E J] with t ht
    obtain ⟨ht,_,hu,hSd⟩ := ht
    exact ⟨ht,h.inverse_maps ht,(h.inverse_sign c E J ht).1,(h.inverse_sign c E J ht).2,hu,hSd⟩
  · intro σ hσ
    have hne : σ ≠ 0 := fun h => by simp [h] at hσ
    have ho := h.originalSide c E J hne
    exact ⟨ho, fun _ hζ => originalSide_unique c E J ha hc hσ hζ ho⟩

/-- The specified tangential limit of an original germ must satisfy the
wall energy equation, including when that limit is zero. -/
theorem originalSide_wall_energy {a p σ : ℝ} {η : ℝ → Phase}
    (ha : 0 < a) (hc : 0 < c.eval 0) (hη : OriginalSide c E J a p σ η) :
    separatedEnergy c a p = a*E-J := by
  let A : Phase := ((a,0),(p,-Real.sqrt (8*c.eval 0)))
  let β := lift ∘ orderedRoots ∘ η
  let L := fun s : Phase => liftedIntegral c E s.1.1 s.2.1
  obtain ⟨hβ, hnear⟩ := originalSide_lift c E J ha hc hη
  have hL : ContinuousAt L A := by
    have hev : Continuous (fun s : Phase => c.eval s.1.1) :=
      c.continuous.comp (by fun_prop)
    have hx : (A : Phase).1.1 ≠ 0 := ha.ne'
    unfold L liftedIntegral separatedEnergy
    fun_prop (disch := exact hx)
  have hj : L ∘ β =ᶠ[𝓝[>] (0 : ℝ)] fun _ => J := by
    filter_upwards [hnear, hη.1] with q hq hηq
    have hd : 0 < (β q).1.1+(β q).1.2^2 := add_pos_of_pos_of_nonneg hq.1 (sq_nonneg _)
    have hh : originalHamiltonian c (Φ (β q)) = E ∧ firstIntegral c (Φ (β q)) = J := by
      rw [hq.2.2.2.1]
      exact hηq.2.2
    exact ((folded_levels c E J hq.1.ne' hq.2.1 hd.ne' (β q).2.1 (β q).2.2).mp hh).1
  have hl : L A = J := tendsto_nhds_unique (hL.tendsto.comp hβ)
    (tendsto_const_nhds.congr' hj.symm)
  change a*E - separatedEnergy c a p = J at hl
  linarith



end

end

end D5.S3.Geometry.Nijenhuis.ReverseAttachment
