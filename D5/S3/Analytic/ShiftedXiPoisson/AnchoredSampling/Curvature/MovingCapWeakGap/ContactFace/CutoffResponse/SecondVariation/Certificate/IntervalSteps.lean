/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/IntervalSteps
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Interval Steps for the cancelling-ray coefficient proof. -/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
open Set

structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Bounds.Holds (I : Bounds) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def Bounds.refines (I J : Bounds) : Bool := decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

def Bounds.add (I J : Bounds) : Bounds := ⟨I.lo+J.lo,I.hi+J.hi⟩
def Bounds.sub (I J : Bounds) : Bounds := ⟨I.lo-J.hi,I.hi-J.lo⟩
def Bounds.mul (I J : Bounds) : Bounds :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def Bounds.inv (I : Bounds) : Bounds := ⟨I.hi⁻¹,I.lo⁻¹⟩
def Bounds.avoidsZero (I : Bounds) : Bool := decide (0 < I.lo ∨ I.hi < 0)
def Bounds.sqrtCheck (I J : Bounds) : Bool := decide (0 ≤ J.lo ∧ J.lo^2 ≤ I.lo ∧ I.hi ≤ J.hi^2 ∧ 0 ≤ J.hi)

theorem Bounds.of_refines {I J : Bounds} {x : ℝ} (hx : I.Holds x) (h : I.refines J = true) :
    J.Holds x := by
  have h' := of_decide_eq_true h
  exact ⟨(by exact_mod_cast h'.1 : (J.lo : ℝ) ≤ (I.lo : ℝ)).trans hx.1,
    hx.2.trans (by exact_mod_cast h'.2 : (I.hi : ℝ) ≤ (J.hi : ℝ))⟩

theorem Bounds.add_sound {I J : Bounds} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (I.add J).Holds (x+y) := by
  unfold Bounds.Holds Bounds.add
  push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem Bounds.sub_sound {I J : Bounds} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (I.sub J).Holds (x-y) := by
  unfold Bounds.Holds Bounds.sub
  push_cast
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

private theorem linear_range {a b l u c x : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h₁ : l ≤ c*a) (h₂ : l ≤ c*b) (h₃ : c*a ≤ u) (h₄ : c*b ≤ u) :
    l ≤ c*x ∧ c*x ≤ u := by
  rcases le_total 0 c with hc | hc
  · exact ⟨h₁.trans (mul_le_mul_of_nonneg_left ha hc),(mul_le_mul_of_nonneg_left hb hc).trans h₄⟩
  · exact ⟨h₂.trans (mul_le_mul_of_nonpos_left hb hc),(mul_le_mul_of_nonpos_left ha hc).trans h₃⟩

theorem Bounds.mul_sound {I J : Bounds} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (I.mul J).Holds (x*y) := by
  unfold Bounds.Holds Bounds.mul
  push_cast
  let a := (I.lo : ℝ)*(J.lo : ℝ)
  let b := (I.lo : ℝ)*(J.hi : ℝ)
  let c := (I.hi : ℝ)*(J.lo : ℝ)
  let d := (I.hi : ℝ)*(J.hi : ℝ)
  let l := min (min a b) (min c d)
  let u := max (max a b) (max c d)
  have h₁ : l ≤ (I.lo : ℝ)*y ∧ (I.lo : ℝ)*y ≤ u :=
    linear_range hy.1 hy.2 ((min_le_left ..).trans (min_le_left a b))
      ((min_le_left ..).trans (min_le_right a b)) ((le_max_left a b).trans (le_max_left ..))
      ((le_max_right a b).trans (le_max_left ..))
  have h₂ : l ≤ (I.hi : ℝ)*y ∧ (I.hi : ℝ)*y ≤ u :=
    linear_range hy.1 hy.2 ((min_le_right ..).trans (min_le_left c d))
      ((min_le_right ..).trans (min_le_right c d)) ((le_max_left c d).trans (le_max_right ..))
      ((le_max_right c d).trans (le_max_right ..))
  change l ≤ x*y ∧ x*y ≤ u
  rw [mul_comm x y]
  exact linear_range (c := y) hx.1 hx.2 (by simpa only [mul_comm] using h₁.1)
    (by simpa only [mul_comm] using h₂.1) (by simpa only [mul_comm] using h₁.2)
    (by simpa only [mul_comm] using h₂.2)

theorem Bounds.inv_sound {I : Bounds} {x : ℝ} (hx : I.Holds x) (h : I.avoidsZero = true) :
    I.inv.Holds x⁻¹ := by
  have h' : 0 < I.lo ∨ I.hi < 0 := of_decide_eq_true h
  unfold Holds inv
  push_cast
  rcases h' with hp | hn
  · have hl : (0:ℝ) < I.lo := by exact_mod_cast hp
    have hx' := hl.trans_le hx.1
    have hh := hx'.trans_le hx.2
    exact ⟨(inv_le_inv₀ hh hx').2 hx.2,(inv_le_inv₀ hx' hl).2 hx.1⟩
  · have hh : (I.hi:ℝ) < 0 := by exact_mod_cast hn
    have hx' := hx.2.trans_lt hh
    have hl := hx.1.trans_lt hx'
    exact ⟨(inv_le_inv_of_neg hh hx').2 hx.2,(inv_le_inv_of_neg hx' hl).2 hx.1⟩

theorem Bounds.sqrt_sound {I J : Bounds} {x : ℝ} (hx : I.Holds x) (h : I.sqrtCheck J = true) :
    J.Holds √x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ :
      0 ≤ J.lo ∧ J.lo^2 ≤ I.lo ∧ I.hi ≤ J.hi^2 ∧ 0 ≤ J.hi := of_decide_eq_true h
  have hl : 0 ≤ (J.lo:ℝ) := by exact_mod_cast h₁
  have hu : 0 ≤ (J.hi:ℝ) := by exact_mod_cast h₄
  have hl' : (J.lo:ℝ)^2 ≤ (I.lo:ℝ) := by exact_mod_cast h₂
  have hu' : (I.hi:ℝ) ≤ (J.hi:ℝ)^2 := by exact_mod_cast h₃
  constructor
  · have hc := Real.sqrt_le_sqrt (hl'.trans hx.1)
    simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg hl] using hc
  · have hc := Real.sqrt_le_sqrt (hx.2.trans hu')
    simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg hu] using hc
