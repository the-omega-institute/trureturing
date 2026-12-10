/- GID: D5/S3/HilbertOperators/PositiveLaplaceSupport
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/PositiveLaplaceSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive operator-valued Laplace bounds on spanning records force nonnegative energy support. -/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace D5.S3.HilbertOperators.PositiveLaplaceSupport

universe u

/-- Continuous real test functions on the fixed compact energy interval. -/
public abbrev EnergyTest (C : ℝ) := C(Set.Icc (-C) C, ℝ)

/-- Exponential time-shift weight. -/
@[expose] public noncomputable def laplaceTest (C tau : ℝ) : EnergyTest C :=
  ⟨fun e => Real.exp (-2 * tau * (e : ℝ)), by fun_prop⟩

/-- A positive operator-valued functional, with generating record vectors. -/
public structure Problem where
  H : Type u
  [addH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  C : ℝ
  Φ : EnergyTest C →ₗ[ℝ] (H →L[ℂ] H)
  generators : Set H

attribute [instance] Problem.addH Problem.innerH

/-- Apply the operator-valued functional to one continuous energy test. -/
@[expose] public def readout (p : Problem.{u}) (f : EnergyTest p.C) :
    p.H →L[ℂ] p.H := p.Φ f

private noncomputable def quad (p : Problem.{u}) (f : EnergyTest p.C) (x : p.H) : ℝ :=
  RCLike.re (inner ℂ x (p.Φ f x))

private theorem quad_add (p : Problem.{u}) (f g : EnergyTest p.C) (x : p.H) :
    quad p (f+g) x = quad p f x + quad p g x := by
  simp [quad, map_add, inner_add_right]

private theorem quad_smul (p : Problem.{u}) (r : ℝ) (f : EnergyTest p.C) (x : p.H) :
    quad p (r • f) x = r * quad p f x := by
  simp [quad, map_smul, inner_smul_right_eq_smul]

private theorem quad_mono (p : Problem.{u})
    (pos : ∀ f : EnergyTest p.C, (∀ e, 0 ≤ f e) → (p.Φ f).IsPositive)
    (f g : EnergyTest p.C) (hfg : ∀ e, f e ≤ g e) (x : p.H) :
    quad p f x ≤ quad p g x := by
  have hn := (pos (g-f) (fun e => sub_nonneg.mpr (hfg e))).re_inner_nonneg_right x
  simpa [quad, map_sub, inner_sub_right] using hn

private theorem quad_one (p : Problem.{u}) (unital : p.Φ 1 = ContinuousLinearMap.id ℂ p.H)
    (x : p.H) : quad p 1 x = ‖x‖^2 := by
  rw [quad, unital, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq]

private theorem pos_kernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H)
    (hz : RCLike.re (inner ℂ x (T x)) = 0) : T x = 0 := by
  by_contra hne
  let a : ℝ := ‖T x‖^2
  let b : ℝ := RCLike.re (inner ℂ (T x) (T (T x)))
  have ha : 0 < a := pow_pos (norm_pos_iff.mpr hne) 2
  let r : ℝ := a / (1 + |b|)
  have hr : 0 < r := div_pos ha (by positivity)
  have hs : inner ℂ x (T (T x)) = inner ℂ (T x) (T x) :=
    (hT.inner_left_eq_inner_right x (T x)).symm
  have hq := hT.re_inner_nonneg_right (x - r • T x)
  have hq' : 0 ≤ -2*r*a + r^2*b := by
    simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, inner_sub_left, inner_sub_right,
      inner_smul_left_eq_smul, inner_smul_right_eq_smul, hs] at hq
    rw [← RCLike.reLm_coe] at hq
    simp only [map_sub, map_smul, RCLike.reLm_coe, smul_eq_mul,
      hz, inner_self_eq_norm_sq] at hq
    change 0 ≤ -2*r*‖T x‖^2 + r^2*RCLike.re (inner ℂ (T x) (T (T x)))
    linarith
  have hrb : r * (1 + |b|) = a := by
    exact div_mul_cancel₀ _ (by positivity)
  have hle : r * b ≤ a := by
    calc
      _ ≤ r * |b| := mul_le_mul_of_nonneg_left (le_abs_self _) hr.le
      _ ≤ r * (1 + |b|) := by gcongr; linarith
      _ = _ := hrb
  have hmul := mul_le_mul_of_nonneg_left hle hr.le
  nlinarith [mul_pos ha hr]

private theorem small_near_zero (p : Problem.{u})
    (hC : 0 ≤ p.C) (f : EnergyTest p.C)
    (vanish : ∀ e : Set.Icc (-p.C) p.C, 0 ≤ (e : ℝ) → f e = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ e : Set.Icc (-p.C) p.C, -η < (e : ℝ) → f e ≤ ε := by
  let zero : Set.Icc (-p.C) p.C := ⟨0, by constructor <;> linarith⟩
  have hz : f zero = 0 := vanish zero le_rfl
  obtain ⟨η, hη, hsmall⟩ := (Metric.continuousAt_iff.mp f.continuous.continuousAt) ε hε
  refine ⟨η,hη,fun e he => ?_⟩
  by_cases hpos : 0 ≤ (e : ℝ)
  · rw [vanish e hpos]; linarith
  · have hdist : dist e zero < η := by
      change dist (e : ℝ) 0 < η
      rw [Real.dist_eq, sub_zero, abs_of_neg (lt_of_not_ge hpos)]
      linarith
    have h := hsmall hdist
    rw [hz, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans (le_of_lt h)

private theorem nonnegative_test_killed (p : Problem.{u}) (hC : 0 ≤ p.C)
    (pos : ∀ f : EnergyTest p.C, (∀ e, 0 ≤ f e) → (p.Φ f).IsPositive)
    (unital : p.Φ 1 = ContinuousLinearMap.id ℂ p.H)
    (dense : (Submodule.span ℂ p.generators).topologicalClosure = ⊤)
    (laplaceBound : ∀ x ∈ p.generators, ∀ tau : ℝ, 0 ≤ tau →
      RCLike.re (inner ℂ x (p.Φ (laplaceTest p.C tau) x)) ≤ ‖x‖^2)
    (f : EnergyTest p.C) (hf : ∀ e, 0 ≤ f e)
    (vanish : ∀ e : Set.Icc (-p.C) p.C, 0 ≤ (e : ℝ) → f e = 0) :
    p.Φ f = 0 := by
  have hzero : ∀ x ∈ p.generators, quad p f x = 0 := by
    intro x hx
    have hnon := (pos f hf).re_inner_nonneg_right x
    apply le_antisymm _ hnon
    apply le_of_forall_pos_le_add
    intro ε hε
    let d : ℝ := ε / (‖x‖^2 + 1)
    have hd : 0 < d := div_pos hε (by positivity)
    obtain ⟨η,hη,hsmall⟩ := small_near_zero p hC f vanish hd
    have hdom (tau : ℝ) (htau : 0 ≤ tau) (e : Set.Icc (-p.C) p.C) :
        f e ≤ d + (‖f‖ * Real.exp (-2*tau*η)) * laplaceTest p.C tau e := by
      by_cases he : -η < (e : ℝ)
      · exact (hsmall e he).trans (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            (Real.exp_pos _).le))
      · have hExp : 1 ≤ Real.exp (-2*tau*η) * Real.exp (-2*tau*(e : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          have h := mul_nonneg htau (show 0 ≤ -η - (e : ℝ) by linarith)
          nlinarith
        have hval : f e ≤ ‖f‖ := ContinuousMap.apply_le_norm f e
        have hmul := mul_le_mul_of_nonneg_left hExp (norm_nonneg f)
        change f e ≤ d + (‖f‖ * Real.exp (-2*tau*η)) * Real.exp (-2*tau*(e : ℝ))
        nlinarith
    have hmono (tau : ℝ) (htau : 0 ≤ tau) :
        quad p f x ≤ d * ‖x‖^2 +
          (‖f‖ * Real.exp (-2*tau*η)) * ‖x‖^2 := by
      let g : EnergyTest p.C := (d) • 1 + (‖f‖ * Real.exp (-2*tau*η)) • laplaceTest p.C tau
      have hm := quad_mono p pos f g (by intro e; simpa [g] using hdom tau htau e) x
      rw [show g = (d) • 1 + (‖f‖ * Real.exp (-2*tau*η)) • laplaceTest p.C tau by rfl,
        quad_add, quad_smul, quad_one p unital, quad_smul] at hm
      have hcoef : 0 ≤ ‖f‖ * Real.exp (-2*tau*η) :=
        mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      apply hm.trans
      have hq : quad p (laplaceTest p.C tau) x ≤ ‖x‖ ^ 2 :=
        laplaceBound x hx tau htau
      gcongr
    have hlim : Tendsto (fun tau : ℝ => d * ‖x‖^2 +
        (‖f‖ * Real.exp (-2*tau*η)) * ‖x‖^2) atTop (𝓝 (d * ‖x‖^2)) := by
      have hexp : Tendsto (fun tau : ℝ => Real.exp (-2*tau*η)) atTop (𝓝 0) := by
        apply Real.tendsto_exp_atBot.comp
        have hlinear := tendsto_id.const_mul_atTop_of_neg (show -2*η < 0 by linarith)
        convert hlinear using 1
        funext tau
        simp only [id_eq]
        ring
      simpa using (((hexp.const_mul ‖f‖).mul_const (‖x‖^2)).const_add (d * ‖x‖^2))
    have hbound := ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with tau htau
      exact hmono tau htau)
    have hdx : d * (‖x‖^2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
    change quad p f x ≤ 0 + ε
    nlinarith
  have hgen : p.generators ⊆ LinearMap.ker (p.Φ f).toLinearMap := by
    intro x hx
    exact pos_kernel (pos f hf) x (hzero x hx)
  have hs := (Submodule.span ℂ p.generators).topologicalClosure_minimal
    (Submodule.span_le.mpr hgen) (p.Φ f).isClosed_ker
  rw [dense] at hs
  ext x
  exact hs trivial

private theorem signed_test_killed (p : Problem.{u}) (hC : 0 ≤ p.C)
    (pos : ∀ f : EnergyTest p.C, (∀ e, 0 ≤ f e) → (p.Φ f).IsPositive)
    (unital : p.Φ 1 = ContinuousLinearMap.id ℂ p.H)
    (dense : (Submodule.span ℂ p.generators).topologicalClosure = ⊤)
    (laplaceBound : ∀ x ∈ p.generators, ∀ tau : ℝ, 0 ≤ tau →
      RCLike.re (inner ℂ x (p.Φ (laplaceTest p.C tau) x)) ≤ ‖x‖^2)
    (f : EnergyTest p.C) (vanish : ∀ e : Set.Icc (-p.C) p.C, 0 ≤ (e : ℝ) → f e = 0) :
    p.Φ f = 0 := by
  let fp : EnergyTest p.C := ⟨fun e => max (f e) 0, by fun_prop⟩
  let fn : EnergyTest p.C := ⟨fun e => max (-f e) 0, by fun_prop⟩
  have hp := nonnegative_test_killed p hC pos unital dense laplaceBound fp
    (fun e => le_max_right _ _) (by intro e he; simp [fp, vanish e he])
  have hn := nonnegative_test_killed p hC pos unital dense laplaceBound fn
    (fun e => le_max_right _ _) (by intro e he; simp [fn, vanish e he])
  have heq : f = fp - fn := by
    ext e
    change f e = max (f e) 0 - max (-f e) 0
    rcases le_total 0 (f e) with hp | hn
    · rw [max_eq_left hp, max_eq_right (by linarith)]
      simp
    · rw [max_eq_right hn, max_eq_left (by linarith)]
      ring
  rw [heq, map_sub, hp, hn, sub_zero]

/-- Laplace bounds on a spanning family of records force every negative-side
test to vanish under the positive operator-valued functional. For arbitrary
record vectors the finite Laplace profiles satisfy both-sided norm bounds. -/
public theorem positive_laplace_support :
    ∀ p : Problem.{u},
      let observe : EnergyTest p.C → (p.H →L[ℂ] p.H) := readout p
      0 ≤ p.C →
      (∀ f : EnergyTest p.C, (∀ e, 0 ≤ f e) → (p.Φ f).IsPositive) →
      p.Φ 1 = ContinuousLinearMap.id ℂ p.H →
      (Submodule.span ℂ p.generators).topologicalClosure = ⊤ →
      (∀ x ∈ p.generators, ∀ tau : ℝ, 0 ≤ tau →
        RCLike.re (inner ℂ x (p.Φ (laplaceTest p.C tau) x)) ≤ ‖x‖^2) →
      (∀ f : EnergyTest p.C, (∀ e : Set.Icc (-p.C) p.C, 0 ≤ (e : ℝ) → f e = 0) →
        observe f = 0) ∧
      (∀ (tau : ℝ), 0 ≤ tau → ∀ x : p.H,
        Real.exp (-2*tau*p.C) * ‖x‖^2 ≤ RCLike.re (inner ℂ x (observe (laplaceTest p.C tau) x)) ∧
        RCLike.re (inner ℂ x (observe (laplaceTest p.C tau) x)) ≤ ‖x‖^2) := by
  intro p observe hC pos unital dense laplaceBound
  dsimp only [observe, readout]
  have hsupport := signed_test_killed p hC pos unital dense laplaceBound
  refine ⟨hsupport, ?_⟩
  intro tau htau x
  constructor
  · let g : EnergyTest p.C := Real.exp (-2*tau*p.C) • 1
    have h := quad_mono p pos g (laplaceTest p.C tau) (by
      intro e
      simp only [g, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, laplaceTest, ContinuousMap.coe_mk]
      apply Real.exp_le_exp.mpr
      have ht := mul_nonneg htau (sub_nonneg.mpr e.property.2)
      nlinarith) x
    rw [show g = Real.exp (-2*tau*p.C) • 1 by rfl, quad_smul, quad_one p unital] at h
    exact h
  · let g : EnergyTest p.C := ⟨fun e => Real.exp (-2*tau*max (e : ℝ) 0), by fun_prop⟩
    have hzero := hsupport (laplaceTest p.C tau - g) (by
      intro e he
      change Real.exp (-2*tau*(e : ℝ)) - Real.exp (-2*tau*max (e : ℝ) 0) = 0
      rw [max_eq_left he, sub_self])
    rw [map_sub, sub_eq_zero] at hzero
    have h := quad_mono p pos g 1 (by
      intro e
      change Real.exp (-2*tau*max (e : ℝ) 0) ≤ 1
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hnon := mul_nonneg htau (le_max_right (e : ℝ) 0)
      nlinarith) x
    rw [quad_one p unital] at h
    change RCLike.re (inner ℂ x (p.Φ (laplaceTest p.C tau) x)) ≤ ‖x‖^2
    rw [hzero]
    exact h

end D5.S3.HilbertOperators.PositiveLaplaceSupport
