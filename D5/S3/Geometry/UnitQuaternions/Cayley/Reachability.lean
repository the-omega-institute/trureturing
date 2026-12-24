/- GID: D5/S3/Geometry/UnitQuaternions/Cayley/Reachability
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Cayley/Reachability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed quaternion Cayley trajectories meet exactly within their combined round-distance budget. -/

import D5.S3.Geometry.UnitQuaternions.UnitQuaternionMetric
import D5.S3.Quantum.AURICOmega.UnitQuaternionPolar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
The signed unit-quaternion cap product is treated in §6 of Farouki, Gentili,
Moon, and Stoppato, doi:10.1007/s10444-019-09687-9.

Round distance on signed unit quaternions yields the exact budget for two
independent lists of Cayley factors to reach a common point.
-/

open scoped Quaternion InnerProductSpace
open Real Omega.Geometry.UnitQuaternion
open D5.S3.Quantum.AURICOmega.UnitQuaternionPolar

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.Cayley

/-- The stereographic lift with scalar coordinate at the omitted south pole. -/
def chart {K : Type*} [Field K] (x y z : K) : ℍ[K] :=
  let s := x ^ 2 + y ^ 2 + z ^ 2
  ⟨(1 - s) / (1 + s), 2*x / (1+s), 2*y / (1+s), 2*z / (1+s)⟩

local notation "U" => unitary ℍ[ℝ]

/-- The imaginary subspace, represented by zero real coordinate. -/
abbrev Pure := {u : ℍ[ℝ] // u.re = 0}

private theorem normSq_pure (u : Pure) :
    Quaternion.normSq (u : ℍ[ℝ]) = u.val.imI^2 + u.val.imJ^2 + u.val.imK^2 := by
  rw [Quaternion.normSq_def', u.property]
  ring

/-- The sign-preserving Cayley step for an imaginary quaternion. -/
def lift (u : Pure) : U := by
  refine ofUnit (chart u.val.imI u.val.imJ u.val.imK) ?_
  have hN : Quaternion.normSq (chart u.val.imI u.val.imJ u.val.imK) = 1 := by
    rw [Quaternion.normSq_def']
    simp only [chart]
    have hp : 0 < 1 + u.val.imI ^ 2 + u.val.imJ ^ 2 + u.val.imK ^ 2 := by positivity
    have hp' : 0 < 1 + (u.val.imI ^ 2 + u.val.imJ ^ 2 + u.val.imK ^ 2) := by linarith
    field_simp
    ring
  rw [Quaternion.normSq_eq_norm_mul_self] at hN
  nlinarith [norm_nonneg (chart u.val.imI u.val.imJ u.val.imK)]

private theorem round_one (q : U) : roundDist 1 q = arccos (q : ℍ[ℝ]).re := by
  rw [roundDist, Quaternion.inner_def]
  change arccos (((1 : ℍ[ℝ]) * star (q : ℍ[ℝ])).re) = _
  rw [one_mul, Quaternion.re_star]

private theorem cos_two_arctan (t : ℝ) :
    cos (2 * arctan t) = (1 - t^2) / (1 + t^2) := by
  rw [cos_two_mul, cos_arctan, div_pow, sq_sqrt (by positivity)]
  field_simp
  ring

private theorem sin_two_arctan (t : ℝ) :
    sin (2 * arctan t) = 2 * t / (1 + t^2) := by
  rw [sin_two_mul, cos_arctan, sin_arctan]
  have h : (0 : ℝ) < √(1+t^2) := sqrt_pos.2 (by positivity)
  rw [show 2 * (t / √(1+t^2)) * (1 / √(1+t^2)) = 2*t / (√(1+t^2))^2 by
    field_simp]
  rw [sq_sqrt (by positivity)]

private theorem length_lift (u : Pure) : roundDist 1 (lift u) = 2 * arctan ‖u.val‖ := by
  rw [round_one]
  change arccos ((1 - (u.val.imI^2+u.val.imJ^2+u.val.imK^2)) /
    (1 + (u.val.imI^2+u.val.imJ^2+u.val.imK^2))) = _
  rw [← normSq_pure, Quaternion.normSq_eq_norm_mul_self, ← sq, ← cos_two_arctan]
  exact arccos_cos (by positivity [arctan_nonneg.mpr (norm_nonneg u.val)])
    (by linarith [arctan_lt_pi_div_two ‖u.val‖])

private theorem lift_axis (n : ℍ[ℝ]) (hn : n.re = 0) (hN : ‖n‖ = 1) (t : ℝ) :
    ((lift ⟨t • n, by simp [hn]⟩ : U) : ℍ[ℝ]) =
      ((cos (2 * arctan t) : ℝ) : ℍ[ℝ]) + sin (2 * arctan t) • n := by
  let u : Pure := ⟨t • n, by simp [hn]⟩
  have ht : u.val.imI^2+u.val.imJ^2+u.val.imK^2 = t^2 := by
    rw [← normSq_pure, Quaternion.normSq_eq_norm_mul_self, ← sq]
    change ‖t • n‖ ^ 2 = _
    rw [norm_smul, hN, mul_one, Real.norm_eq_abs, sq_abs]
  change chart u.val.imI u.val.imJ u.val.imK = _
  rw [cos_two_arctan, sin_two_arctan]
  apply Quaternion.ext <;>
    simp only [chart, ht, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe, hn, smul_eq_mul, mul_zero, add_zero, zero_add]
  all_goals
    dsimp [u]
    ring

private theorem lift_axis_inv (n : ℍ[ℝ]) (hn : n.re = 0) (hN : ‖n‖ = 1) (t : ℝ) :
    lift ⟨(-t) • n, by simp [hn]⟩ =
      (lift ⟨t • n, by simp [hn]⟩)⁻¹ := by
  apply Subtype.ext
  change (lift ⟨(-t) • n, _⟩ : U).val = star (lift ⟨t • n, _⟩ : U).val
  rw [lift_axis _ hn hN, lift_axis _ hn hN, arctan_neg, mul_neg, cos_neg, sin_neg]
  apply Quaternion.ext <;>
    simp [hn]

private theorem product_bound (l : List Pure) (r : ℝ) (h : ∀ u ∈ l, ‖u.val‖ ≤ r) :
    roundDist 1 (l.map lift).prod ≤ 2 * l.length * arctan r := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
    have ht := round_triangle (1 : U) (lift u) (lift u * (l.map lift).prod)
    have hmul : roundDist (lift u) (lift u * (l.map lift).prod) = roundDist 1 (l.map lift).prod := by
      simpa only [mul_one] using round_mul_left (lift u) 1 (l.map lift).prod
    rw [hmul] at ht
    have hu := arctan_le_arctan_iff.mpr (h u (by simp))
    have hs := ih (fun w hw => h w (by simp [hw]))
    rw [length_lift] at ht
    linarith

/-- Two independent lists of bounded Cayley steps admit a common endpoint exactly
when the sum of their angular budgets covers the signed round distance. -/
theorem reunion_iff (p q : U) (d : ℕ) (hd : 0 < d) (r : ℝ) :
    (∃ l m : List Pure, l.length = d ∧ m.length = d ∧
      (∀ u ∈ l, ‖u.val‖ ≤ r) ∧ (∀ u ∈ m, ‖u.val‖ ≤ r) ∧
      (l.map lift).prod * p = (m.map lift).prod * q) ↔
      roundDist p q ≤ 4 * d * arctan r := by
  constructor
  · rintro ⟨l,m,hl,hm,hL,hM,h⟩
    have h₁ : roundDist p ((l.map lift).prod*p) = roundDist 1 (l.map lift).prod := by
      simpa only [one_mul] using round_mul_right p (1 : U) (l.map lift).prod
    have h₂ : roundDist ((m.map lift).prod*q) q = roundDist 1 (m.map lift).prod := by
      rw [round_comm]
      simpa only [one_mul] using round_mul_right q (1 : U) (m.map lift).prod
    have ht := round_triangle p ((l.map lift).prod*p) q
    nth_rw 2 [h] at ht
    rw [h₁, h₂] at ht
    have hbl := product_bound _ _ hL
    have hbm := product_bound _ _ hM
    rw [hl] at hbl
    rw [hm] at hbm
    linarith
  · intro h
    let w := q * p⁻¹
    let θ := roundDist p q
    have hθ : θ = arccos (w : ℍ[ℝ]).re := by
      rw [← round_one, ← round_mul_right p]
      simp [w, θ, mul_assoc]
    have hdc : (0 : ℝ) < d := by exact_mod_cast hd
    let a := θ / (4*d)
    have ha₀ : 0 ≤ a := div_nonneg (round_nonneg p q) (by positivity)
    have haπ : a < π / 2 := by
      have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
      apply (div_lt_iff₀ (by positivity : 0 < (4:ℝ)*d)).mpr
      have hp := round_le_pi p q
      have hmul := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h₁)
      dsimp [θ] at *
      nlinarith only [hp, hmul, Real.pi_pos]
    have hat : arctan (tan a) = a := arctan_tan (by linarith [Real.pi_pos]) haπ
    have haR : a ≤ arctan r := (div_le_iff₀ (by positivity)).mpr (by
      dsimp [θ]
      linarith only [h])
    have htan : tan a ≤ r := arctan_le_arctan_iff.mp (by rw [hat]; exact haR)
    have htan₀ : 0 ≤ tan a := arctan_nonneg.mp (by rw [hat]; exact ha₀)
    obtain ⟨n, hn, hN, hw⟩ := exists_eq_cos_arccos_add_sin_smul (w : ℍ[ℝ]) (norm_coe w)
    let u : Pure := ⟨tan a • n, by simp [hn]⟩
    let v : Pure := ⟨(-tan a) • n, by simp [hn]⟩
    let g := lift u
    have hv : lift v = g⁻¹ := lift_axis_inv _ hn hN _
    have hg : (g : ℍ[ℝ]) = ((cos (2*a) : ℝ) : ℍ[ℝ]) + sin (2*a) • n := by
      change (lift ⟨tan a • n, _⟩ : U).val = _
      rw [lift_axis _ hn hN, hat]
    have hpow : g ^ (d+d) = w := by
      apply Subtype.ext
      change (g : ℍ[ℝ]) ^ (d+d) = (w : ℍ[ℝ])
      rw [hg, cos_add_sin_smul_pow _ hn hN]
      have hh : ((d+d : ℕ) : ℝ) * (2*a) = θ := by
        push_cast
        dsimp [a]
        field_simp
        ring
      rw [hh, hθ]
      exact hw.symm
    refine ⟨List.replicate d u, List.replicate d v, by simp, by simp, ?_, ?_, ?_⟩
    · intro z hz
      have hz' : z = u := List.eq_of_mem_replicate hz
      subst z
      change ‖tan a • n‖ ≤ r
      rwa [norm_smul, hN, mul_one, Real.norm_eq_abs, abs_of_nonneg htan₀]
    · intro z hz
      have hz' : z = v := List.eq_of_mem_replicate hz
      subst z
      change ‖(-tan a) • n‖ ≤ r
      rwa [norm_smul, hN, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg htan₀]
    · simp only [List.map_replicate, List.prod_replicate, hv, inv_pow]
      apply (eq_inv_mul_iff_mul_eq).2
      rw [← mul_assoc, ← pow_add, hpow]
      simp [w, mul_assoc]

end D5.S3.Geometry.UnitQuaternions.Cayley
