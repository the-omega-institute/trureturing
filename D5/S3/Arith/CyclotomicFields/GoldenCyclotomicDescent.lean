/- GID: D5/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenCyclotomicDescent
   mirror-E: none(waiver:cyclic-group-descent)
   anchors: []
   utility: none
   digest: Explicit tame torsion correction, cyclic norm descent, and commuting-automorphism radical obstruction for Kummer restriction. -/

import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent

variable {A : Type*} [CommGroup A]

/-- Multiplicative norm of a cyclic action, without requiring a field model. -/
def cyclicNorm (σ : A ≃* A) (n : ℕ) (x : A) : A :=
  match n with
  | 0 => 1
  | n+1 => σ (cyclicNorm σ n x) * x

theorem cyclicNorm_mul (σ : A ≃* A) (n : ℕ) (x y : A) :
    cyclicNorm σ n (x*y) = cyclicNorm σ n x * cyclicNorm σ n y := by
  induction n with
  | zero => simp [cyclicNorm]
  | succ n ih => simp only [cyclicNorm, ih, map_mul]; simp [ mul_assoc,mul_left_comm,mul_comm]

theorem cyclicNorm_div (σ : A ≃* A) (n : ℕ) (x y : A) :
    cyclicNorm σ n (x/y) = cyclicNorm σ n x / cyclicNorm σ n y := by
  induction n with
  | zero => simp [cyclicNorm]
  | succ n ih => simp only [cyclicNorm, ih, map_div]; simp [div_eq_mul_inv, mul_assoc,mul_left_comm,mul_comm]

theorem cyclicNorm_pow (σ : A ≃* A) (n m : ℕ) (x : A) :
    cyclicNorm σ n (x^m) = cyclicNorm σ n x ^ m := by
  induction n with
  | zero => simp [cyclicNorm]
  | succ n ih => simp only [cyclicNorm, ih, map_pow, mul_pow]

theorem cyclicNorm_commute (σ : A ≃* A) (n : ℕ) (x : A) :
    cyclicNorm σ n (σ x) = σ (cyclicNorm σ n x) := by
  induction n with
  | zero => simp [cyclicNorm]
  | succ n ih => simp [cyclicNorm, ih]

/-- Explicit telescoping of a multiplicative coboundary. -/
theorem cyclicNorm_ratio (σ : A ≃* A) (n : ℕ) (x : A) :
    cyclicNorm σ n (σ x / x) = (σ^[n]) x / x := by
  induction n with
  | zero => simp [cyclicNorm]
  | succ n ih =>
    rw [cyclicNorm, ih, map_div, Function.iterate_succ_apply']
    simp [div_eq_mul_inv, mul_assoc,mul_comm]

/-- Norm of any element is fixed once the action closes after n steps. -/
theorem cyclicNorm_fixed (σ : A ≃* A) (n : ℕ)
    (hperiod : ∀ x : A, (σ^[n]) x = x) (x : A) : σ (cyclicNorm σ n x) = cyclicNorm σ n x := by
  have h := cyclicNorm_ratio σ n x
  rw [cyclicNorm_div, cyclicNorm_commute, hperiod, div_self'] at h
  exact div_eq_one.mp h

/-- If the generator fixes no nontrivial m-torsion, an invariant Kummer class has
a norm-one correcting cocycle. -/
theorem ratio_norm_one (σ : A ≃* A) (n m : ℕ)
    (hperiod : ∀ x : A, (σ^[n]) x = x)
    (hfixed : ∀ u : A, σ u = u → u^m=1 → u=1)
    (x y : A) (hxy : σ x/x=y^m) : cyclicNorm σ n y=1 := by
  apply hfixed
  · exact cyclicNorm_fixed σ n hperiod y
  · have h := cyclicNorm_ratio σ n x
    rw [hxy, cyclicNorm_pow, hperiod, div_self'] at h
    exact h

/-- Direct descent of an invariant Kummer class along a cyclic extension.
The Hilbert-90 witness is the only field-specific input. -/
theorem invariant_class_descends (σ : A ≃* A) (n m : ℕ)
    (hperiod : ∀ x : A, (σ^[n]) x = x)
    (hfixed : ∀ u : A, σ u=u → u^m=1 → u=1)
    (h90 : ∀ y : A, cyclicNorm σ n y=1 → ∃ z : A, σ z/z=y)
    (x y : A) (hxy : σ x/x=y^m) :
    ∃ a z : A, σ a=a ∧ x=a*z^m := by
  obtain ⟨z,hz⟩ := h90 y (ratio_norm_one σ n m hperiod hfixed x y hxy)
  refine ⟨x/z^m,z,?_,?_⟩
  · have hx : σ x = y^m*x := (div_eq_iff_eq_mul).mp hxy
    rw [map_div, map_pow, hx, ← hz, div_pow]
    simp [div_eq_mul_inv, mul_assoc,mul_comm]
  · simp

/-- A tame exponent a with Bezout data (a−1)b=1+qm has no nontrivial
fixed m-torsion. This is the elementary tame descent obstruction. -/
theorem tame_fixed_torsion (σ : A ≃* A) (m : ℕ) (a b q : ℤ)
    (hbez : (a-1)*b=1+q*(m:ℤ))
    (htame : ∀ u : A, u^m=1 → σ u = u^a)
    (u : A) (hu : σ u=u) (hm : u^m=1) : u=1 := by
  have huv : u^a=u := (htame u hm).symm.trans hu
  have h1 : u^(a-1)=1 := by rw [zpow_sub, huv, zpow_one]; simp
  have hh : u^((a-1)*b)=1 := by rw [zpow_mul, h1, one_zpow]
  rw [hbez,zpow_add,zpow_mul', zpow_natCast,hm,one_zpow,zpow_one,mul_one] at hh
  exact hh

/-- Exact correction of a root by m-torsion. The Bezout identity gives an
explicit choice u^(−b), not merely an existential cohomology vanishing. -/
theorem tame_torsion_correction (σ : A ≃* A) (m : ℕ) (a b q : ℤ)
    (hbez : (a-1)*b=1+q*(m:ℤ))
    (htame : ∀ u : A, u^m=1 → σ u = u^a)
    (u : A) (hm : u^m=1) : ∃ v : A, v^m=1 ∧ σ v/v=u⁻¹ := by
  refine ⟨u^(-b),?_,?_⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,hm,one_zpow]
  · rw [map_zpow, htame u hm, ← zpow_mul, div_eq_mul_inv, ← zpow_sub]
    have h : a*(-b)-(-b) = -(1+q*(m:ℤ)) := by
      calc
        _ = -((a-1)*b) := by ring
        _ = _ := by rw [hbez]
    rw [h,zpow_neg,zpow_add,zpow_mul',zpow_natCast,hm,one_zpow,zpow_one,mul_one]

/-- Injectivity of Kummer restriction on the fixed group, via an explicit
torsion correction of a root in the overgroup. -/
theorem fixed_root_descends (σ : A ≃* A) (m : ℕ) (a b q : ℤ)
    (hbez : (a-1)*b=1+q*(m:ℤ))
    (htame : ∀ u : A, u^m=1 → σ u = u^a)
    (x z : A) (hx : σ x=x) (hz : z^m=x) :
    ∃ w : A, σ w=w ∧ w^m=x := by
  have hratio : (σ z/z)^m=1 := by rw [div_pow,← map_pow,hz,hx,div_self']
  obtain ⟨v,hv,hcorr⟩ := tame_torsion_correction σ m a b q hbez htame (σ z/z) hratio
  refine ⟨z*v,?_,?_⟩
  · have hc : σ v = (σ z/z)⁻¹*v := (div_eq_iff_eq_mul).mp hcorr
    rw [map_mul,hc]
    simp [div_eq_mul_inv,mul_left_comm,mul_comm]
  · rw [mul_pow,hz,hv,mul_one]

/-- Combined direct invariant Kummer descent with explicit tame exponent.
Only cyclic Hilbert 90 is assumed; no abstract cohomology group is imported. -/
theorem tame_invariant_class_descends (σ : A ≃* A) (n m : ℕ) (a b q : ℤ)
    (hperiod : ∀ x : A, (σ^[n]) x = x)
    (hbez : (a-1)*b=1+q*(m:ℤ))
    (htame : ∀ u : A, u^m=1 → σ u = u^a)
    (h90 : ∀ y : A, cyclicNorm σ n y=1 → ∃ z : A, σ z/z=y)
    (x y : A) (hxy : σ x/x=y^m) :
    ∃ t z : A, σ t=t ∧ x=t*z^m :=
  invariant_class_descends σ n m hperiod (tame_fixed_torsion σ m a b q hbez htame) h90 x y hxy

/-- Abelian radical obstruction. If both automorphisms fix x^m, σ fixes
m-torsion pointwise, and τ is tame on that torsion, commuting forces σ x=x.
This is the algebraic cancellation in an unramified extension of the
totally ramified cyclotomic local field. -/
theorem commuting_tame_forces_radical_fixed (σ τ : A ≃* A) (m : ℕ) (a b q : ℤ)
    (hbez : (a-1)*b=1+q*(m:ℤ))
    (htame : ∀ u : A, u^m=1 → τ u = u^a)
    (hσ : ∀ u : A, u^m=1 → σ u=u)
    (hcomm : ∀ x : A, τ (σ x)=σ (τ x))
    (x : A) (hxσ : σ (x^m)=x^m) (hxτ : τ (x^m)=x^m) : σ x=x := by
  have hu : (σ x/x)^m=1 := by rw [div_pow,← map_pow,hxσ,div_self']
  have hv : (τ x/x)^m=1 := by rw [div_pow,← map_pow,hxτ,div_self']
  have htv : σ (τ x/x) = τ x/x := hσ _ hv
  have hfix : τ (σ x/x)=σ x/x := by
    rw [map_div,hcomm]
    have hxx : τ x=(τ x/x)*x := by simp
    nth_rewrite 1 [hxx]
    rw [map_mul, htv]
    simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  exact div_eq_one.mp (tame_fixed_torsion τ m a b q hbez htame _ hfix hu)

#print axioms commuting_tame_forces_radical_fixed
#print axioms cyclicNorm_mul
#print axioms cyclicNorm_div
#print axioms cyclicNorm_pow
#print axioms cyclicNorm_commute
#print axioms cyclicNorm_ratio
#print axioms cyclicNorm_fixed
#print axioms ratio_norm_one
#print axioms invariant_class_descends
#print axioms tame_fixed_torsion
#print axioms tame_torsion_correction
#print axioms fixed_root_descends
#print axioms tame_invariant_class_descends

end D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent
