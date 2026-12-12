/- GID: D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionIdealDescent
   mirror-E: none(waiver:specified-first-layer-unit-norm)
   anchors: []
   utility: none
   digest: One first-jet-zero reflection candidate computes the golden norm exponent. -/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.CharP.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Algebra.Algebra.Hom
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Sqrt

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent

section Jets
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The zero-first-jet element obtained by eliminating the actual first digits
has second digit the determinant. -/
theorem normalized_generator (J₁ J₂ : V →ₗ[F] F) (x y : V)
    (h : J₁ x * J₂ y - J₁ y * J₂ x ≠ 0) :
    J₁ (J₁ x • y - J₁ y • x) = 0 ∧ J₂ (J₁ x • y - J₁ y • x) ≠ 0 := by
  constructor
  · simp only [map_sub, map_smul, smul_eq_mul]
    ring
  · simpa only [map_sub, map_smul, smul_eq_mul] using h

/-- On the zero-first-jet line, the nonzero second digit of the certified
candidate supplies the unique coefficient; anything left has both jets zero. -/
theorem zero_first_line (J₁ J₂ : V →ₗ[F] F) (g b : V)
    (hg₁ : J₁ g = 0) (hg₂ : J₂ g ≠ 0) (hb : J₁ b = 0) :
    ∃! k : F, J₁ (b - k • g) = 0 ∧ J₂ (b - k • g) = 0 := by
  refine ⟨J₂ b / J₂ g, ⟨?_,?_⟩, ?_⟩
  · simp [hb,hg₁]
  · simp only [map_sub,map_smul,smul_eq_mul]
    rw [div_mul_cancel₀ _ hg₂, sub_self]
  · intro k hk
    apply (eq_div_iff hg₂).mpr
    have h2 := hk.2
    exact (sub_eq_zero.mp (by simpa only [map_sub,map_smul,smul_eq_mul] using h2)).symm
end Jets

section RamifiedValuation

/-- A vanishing first jet forces the Hilbert–90 lift valuation to be a
multiple of p, since the uniformizer first digit is nonzero at break one.
Reflection couples the two valuations through a base element. -/
theorem ramified_pair_valuation (p : ℕ) [NoZeroDivisors (ZMod p)] (k₁ k₂ : ℤ)
    (κ : ZMod p) (hκ : κ ≠ 0)
    (hjet : (k₁ : ZMod p)*κ = 0)
    (hpair : (p : ℤ) ∣ k₁+k₂) :
    (p : ℤ) ∣ k₁ ∧ (p : ℤ) ∣ k₂ := by
  have h : (p : ℤ) ∣ k₁ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hjet).resolve_right hκ)
  exact ⟨h,(dvd_add_left h).mp (by simpa only [add_comm k₂ k₁] using hpair)⟩

end RamifiedValuation

section Descent
variable {U : Type*} [AddCommGroup U]

/-- Lifts of two reflection inputs that differ by an explicitly norm-zero
rotation difference give the same norm exponent modulo the base norm p. -/
theorem norm_exponent_unique_mod (p : ℤ) (δ : U →+ U) (N : U →+ ℤ)
    (hbase : ∀ x, δ x = 0 → p ∣ N x)
    (u v w : U) (k : ℤ) (hw : N w = 0)
    (h : δ u - k • δ v = δ w) :
    p ∣ N u - k * N v := by
  have hh : δ (u-k • v-w) = 0 := by simp only [map_sub,map_zsmul,h,sub_self]
  have hd := hbase _ hh
  simpa [hw] using hd

/-- If norms on all actual units are, modulo p, multiples of the one
certified lift, that lift detects whether the full norm exponent 1 occurs.
The backwards implication constructs a unit via integral Bézout. -/
theorem one_lift_detects_norm (p : ℤ) (hp : Nat.Prime p.natAbs)
    (N : U →+ ℤ) (gold v : U) (hgold : N gold = p)
    (hall : ∀ u, ∃ k : ℤ, p ∣ N u - k * N v) :
    (∃ u, N u = 1) ↔ ¬ p ∣ N v := by
  constructor
  · rintro ⟨u,hu⟩ hv
    obtain ⟨k,hk⟩ := hall u
    rw [hu] at hk
    have h1 : p ∣ 1 := by
      have hd := dvd_mul_of_dvd_right hv k
      have hx := dvd_add hk hd
      ring_nf at hx
      exact hx
    exact hp.not_dvd_one (by simpa using (Int.natAbs_dvd_natAbs.mpr h1))
  · intro h
    have hn : Nat.Coprime p.natAbs (N v).natAbs := by
      exact hp.coprime_iff_not_dvd.mpr (fun hn => h (Int.natAbs_dvd_natAbs.mp hn))
    let x := Int.gcdA p (N v)
    let y := Int.gcdB p (N v)
    have hxy : p*x + N v*y = 1 := by
      have h := Int.gcd_eq_gcd_ab p (N v)
      change (((p.natAbs.gcd (N v).natAbs):ℕ):ℤ) = _ at h
      rw [show p.natAbs.gcd (N v).natAbs = 1 from hn] at h
      simpa [x,y] using h.symm
    refine ⟨x • gold + y • v,?_⟩
    simpa [hgold, mul_comm] using hxy
end Descent

#print axioms ramified_pair_valuation
#print axioms normalized_generator
#print axioms zero_first_line
#print axioms norm_exponent_unique_mod
#print axioms one_lift_detects_norm

end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.AuxiliaryResidueNorm

/-- The residue Hilbert–90 equation has exactly the base multiples of a
reduced integral lift. Crucially the lift is only in the proof, not the algorithm. -/
theorem residue_solution_line {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (sigma : A →ₐ[F] A) (g : A) (u : Aˣ)
    (hu : sigma u = g * u)
    (fixed : ∀ z : A, sigma z = z → ∃ a : F, z = algebraMap F A a)
    (x : A) :
    sigma x = g * x ↔ ∃ a : F, x = algebraMap F A a * u := by
  constructor
  · intro hx
    have hh : sigma (x * ↑u⁻¹) * sigma u = (x * ↑u⁻¹) * sigma u := by
      calc
        sigma (x * ↑u⁻¹) * sigma u = sigma x := by
          rw [← map_mul, mul_assoc, Units.inv_mul, mul_one]
        _ = (x * ↑u⁻¹) * sigma u := by
          rw [hx, hu]
          calc
            g * x = g * (x * (↑u⁻¹ * (↑u : A))) := by rw [Units.inv_mul, mul_one]
            _ = (x * ↑u⁻¹) * (g * ↑u) := by ac_rfl
    have hz : sigma (x * ↑u⁻¹) = x * ↑u⁻¹ := by
      have h' := congrArg (fun z : A => z * sigma ↑u⁻¹) hh
      have hi : sigma u * sigma ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      simpa only [mul_assoc, hi, mul_one] using h'
    obtain ⟨a, ha⟩ := fixed _ hz
    refine ⟨a, ?_⟩
    have h' := congrArg (fun z : A => z * (↑u : A)) ha
    simpa only [mul_assoc, Units.inv_mul, mul_one] using h'
  · rintro ⟨a, rfl⟩
    rw [map_mul, AlgHom.commutes, hu]
    ac_rfl

/-- A residue character that kills p-th powers and the possible sign reads
the global exponent from any nonzero modular solution. -/
theorem residue_norm_reads_exponent {A B C : Type*}
    [CommGroup A] [CommGroup B] [CommGroup C]
    (base : B →* A) (N : A →* B) (chi : B →* C)
    (p : ℕ) (hn : ∀ a, N (base a) = a ^ p)
    (hc : ∀ a : B, chi (a ^ p) = 1)
    (x u : A) (a s phi : B) (j : ℤ)
    (hx : x = base a * u) (hu : N u = s * phi ^ j)
    (hs : chi s = 1) :
    chi (N x) = chi phi ^ j := by
  rw [hx, map_mul, hn, map_mul, hc, one_mul, hu, map_mul, hs, one_mul, map_zpow]


/-- Consequently solving ordinary residue linear algebra needs no unit search:
every nonzero solution is a unit in the entire residue algebra. -/
theorem nonzero_residue_solution_is_unit {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] (sigma : A →ₐ[F] A) (g : A) (u : Aˣ)
    (hu : sigma u = g * u)
    (fixed : ∀ z : A, sigma z = z → ∃ a : F, z = algebraMap F A a)
    (x : A) (hx : sigma x = g * x) (h0 : x ≠ 0) : IsUnit x := by
  obtain ⟨a, rfl⟩ := (residue_solution_line sigma g u hu fixed x).mp hx
  have ha : a ≠ 0 := by
    intro h
    exact h0 (by simp [h])
  exact ((isUnit_iff_ne_zero.mpr ha).map (algebraMap F A)).mul u.isUnit

/-- A single evaluation at a character value of exact order p decides
whether the recovered exponent vanishes mod p. -/
theorem order_test {C : Type*} [CommGroup C] (g t : C) (j : ℤ) (p : ℕ)
    (hg : orderOf g = p) (ht : t = g ^ j) :
    t = 1 ↔ (p : ℤ) ∣ j := by
  rw [ht, ← orderOf_dvd_iff_zpow_eq_one, hg]


section SplitCocycle
open Finset
open scoped BigOperators

variable {A : Type*} [CommGroup A]

/-- Multiplying the increasingly long prefixes gives the triangular
weighting. It can be evaluated with two running products in linear time. -/
def triangularProduct (g : ℕ → A) (n : ℕ) : A :=
  ∏ i ∈ range n, ∏ j ∈ range i, g j

/-- The first coordinate of the unknown lift contributes only its n-th
power, so a character annihilating p-th powers removes it. -/
theorem split_cocycle_product (g u : ℕ → A) (n : ℕ)
    (h : ∀ i, u (i+1) = g i * u i) :
    (∏ i ∈ range n, u i) = (u 0)^n * triangularProduct g n := by
  have hn (i : ℕ) : u i = u 0 * (∏ j ∈ range i, g j) := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [h i, hi, prod_range_succ]
      ac_rfl
  unfold triangularProduct
  calc
    (∏ i ∈ range n, u i) = ∏ i ∈ range n, u 0 * (∏ j ∈ range i, g j) :=
      prod_congr rfl (fun i _ => hn i)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

/-- The residue norm character consumes the computable cocycle prefix
products, not the entries of the Hilbert–90 lift. -/
theorem character_triangularProduct {C : Type*} [CommGroup C]
    (g u : ℕ → A) (p : ℕ) (h : ∀ i, u (i+1) = g i * u i)
    (chi : A →* C) (hp : ∀ a : A, chi (a ^ p) = 1) :
    chi (∏ i ∈ range p, u i) = chi (triangularProduct g p) := by
  rw [split_cocycle_product g u p h, map_mul, hp, one_mul]


/-- Eliminating the wild component can be done in the residue field,
without multiplying the original number-field units into the eliminant. -/
def triangularProductHom (n : ℕ) : (ℕ → A) →* A where
  toFun g := triangularProduct g n
  map_one' := by simp [triangularProduct]
  map_mul' g h := by
    simp only [triangularProduct, Pi.mul_apply, prod_mul_distrib]

theorem residue_wild_elimination {C : Type*} [CommGroup C]
    (chi : A →* C) (p : ℕ) (x y : ℕ → A) (a b : ℤ) :
    (chi.comp (triangularProductHom p)) (y ^ a / x ^ b) =
      (chi.comp (triangularProductHom p) y) ^ a /
      (chi.comp (triangularProductHom p) x) ^ b := by
  rw [map_div, map_zpow, map_zpow]

end SplitCocycle

#print axioms split_cocycle_product
#print axioms residue_wild_elimination
#print axioms character_triangularProduct
#print axioms residue_solution_line
#print axioms nonzero_residue_solution_is_unit
#print axioms order_test
#print axioms residue_norm_reads_exponent

end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.AuxiliaryResidueNorm

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.SplitRayFrobenius

section Ray

variable {F : Type*} [Field F]

def sameRay (u : F) (x y : F × F) : Prop :=
  ∃ t : F, x.1 - y.1 = t * u ∧ x.2 - y.2 = -(t * u)

theorem zeroUnit_ray_eq (x y : F × F) : sameRay 0 x y ↔ x = y := by
  simp [sameRay, Prod.ext_iff, sub_eq_zero]

theorem nonzeroUnit_ray_sum {u : F} (hu : u ≠ 0) (x y : F × F) :
    sameRay u x y ↔ x.1 + x.2 = y.1 + y.2 := by
  constructor
  · rintro ⟨t, hx, hy⟩
    linear_combination hx + hy
  · intro h
    have e : ((x.1 - y.1) / u) * u = x.1 - y.1 := div_mul_cancel₀ _ hu
    exact ⟨_, e.symm, by rw [e]; linear_combination h⟩

def anti (x : F × F) : F := x.1 - x.2

theorem anti_zeroUnit_invariant (x : F × F) (n : F) :
    anti (x.1 + n * 0, x.2 - n * 0) = anti x := by simp [anti]

theorem anti_killed_of_unit {u : F} (h2 : (2 : F) ≠ 0) (hu : u ≠ 0) (x : F) :
    sameRay u (x,-x) (0,0) ∧
    ¬ (∀ a b : F × F, sameRay u a b → anti a = anti b) := by
  refine ⟨(nonzeroUnit_ray_sum hu _ _).2 (by simp), ?_⟩
  intro h
  have hr : sameRay u (1,-1) (0,0) := (nonzeroUnit_ray_sum hu _ _).2 (by simp)
  have e := h (1,-1) (0,0) hr
  apply h2
  norm_num [anti] at e
  linear_combination e

end Ray

section Fibonacci

variable {R : Type*} [CommRing R]

theorem binet_mul (x y : R) (hx : x^2=x+1) (hy : y^2=y+1) (n : ℕ) :
    (x-y) * (Nat.fib n : R) = x^n-y^n := by
  have step (n : ℕ) :
      x^(n+2)-y^(n+2) = (x^n-y^n)+(x^(n+1)-y^(n+1)) := by
    rw [pow_add x n 2,pow_add y n 2,hx,hy,pow_succ x n,pow_succ y n]
    ring
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ha hb =>
    rw [step,Nat.fib_add_two,Nat.cast_add,mul_add,ha,hb]

theorem fib_even_unit_gate (x y : R) (hx : x^2=x+1) (hy : y^2=y+1)
    (hxy : x*y = -1) (hn : Even n) (hsep : IsUnit (x-y))
    (hplus : IsUnit (x^n+1)) :
    (Nat.fib n : R) = 0 ↔ x^n = 1 := by
  have he : x^n*y^n=1 := by
    rw [← mul_pow,hxy,hn.neg_pow,one_pow]
  have hb := binet_mul x y hx hy n
  constructor
  · intro hz
    have h' : x^n=y^n := by rw [hz,mul_zero,eq_comm,sub_eq_zero] at hb; exact hb
    have hf : (x^n+1)*(x^n-1)=0 := by rw [← h'] at he; linear_combination he
    exact sub_eq_zero.mp (hplus.mul_left_cancel (hf.trans (mul_zero _).symm))
  · intro h
    have h' : y^n=1 := by simpa [h] using he
    rw [h,h',sub_self] at hb
    exact hsep.mul_left_cancel (hb.trans (mul_zero _).symm)

/-- Pair arithmetic in the quotient by X²-X-1. This neither chooses a split
root nor performs a lift of that root. -/
def goldenCoords (a b : R) : ℕ → R × R
  | 0 => (1,0)
  | k+1 =>
    let x := goldenCoords a b k
    (x.1*a+x.2*b,x.1*b+x.2*a+x.2*b)

theorem goldenCoords_evaluate (a b x : R) (hx : x^2=x+1) (n : ℕ) :
    (a+b*x)^n = (goldenCoords a b n).1+(goldenCoords a b n).2*x := by
  induction n with
  | zero => simp [goldenCoords]
  | succ n ih =>
    rw [pow_succ,ih]
    dsimp [goldenCoords]
    linear_combination (goldenCoords a b n).2*b * hx

theorem root_free_artin_gate (a b x y : R) (hx : x^2=x+1) (hy : y^2=y+1)
    (hsep : IsUnit (x-y)) (n : ℕ) :
    (a+b*x)^n=(a+b*y)^n ↔ (goldenCoords a b n).2=0 := by
  rw [goldenCoords_evaluate a b x hx,goldenCoords_evaluate a b y hy]
  constructor
  · intro h
    have h' : (goldenCoords a b n).2 * (x-y) = 0 * (x-y) := by
      linear_combination h
    exact hsep.mul_right_cancel h'
  · intro h
    simp [h]

theorem golden_unit_pair (n : ℕ) :
    goldenCoords (0:R) 1 (n+1) = ((Nat.fib n:R),(Nat.fib (n+1):R)) := by
  induction n with
  | zero => simp [goldenCoords]
  | succ n ih =>
    rw [show n+1+1=(n+1)+1 by rfl, goldenCoords,ih]
    simp only [mul_zero, mul_one, zero_add, add_zero, Prod.mk.injEq, true_and]
    rw [show n+1+1=n+2 by omega, Nat.fib_add_two, Nat.cast_add]

theorem golden_unit_skew_is_fibonacci (n : ℕ) :
    (goldenCoords (0:R) 1 n).2 = (Nat.fib n:R) := by
  cases n with
  | zero => simp [goldenCoords]
  | succ n => rw [golden_unit_pair]

end Fibonacci

theorem realSqrtTwo31_control :
    ((845 : ZMod 961)^2 = 2) ∧
    ((1+845 : ZMod 961)^30 = 1) ∧ ((1-845 : ZMod 961)^30 = 1) := by decide

theorem realSqrtTwo31_exact_depth :
    ((2767 : ZMod 29791)^2 = 2) ∧ 2767 % 961 = 845 ∧
    ((1+2767 : ZMod 29791)^30 = 15377) ∧
    ((1-2767 : ZMod 29791)^30 = 14416) ∧
    ((15377 : ZMod 29791) ≠ 1) ∧ ((14416 : ZMod 29791) ≠ 1) := by decide

theorem actual_splitter_5209 :
    Nat.Prime 31 ∧ Nat.Prime 5209 ∧ 5209 % 31 = 1 ∧
    (81 : ℤ)^2-2*26^2=5209 ∧
    ((81+26*845 : ZMod 961)^30 = 280) ∧
    ((81-26*845 : ZMod 961)^30 = 280) ∧
    ((1800 : ZMod 5209)^2 = 2) ∧ ((1801 : ZMod 5209)^168 = 786) ∧
    ((786 : ZMod 5209) ≠ 1) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  decide

theorem actual_nonsplitters :
    Nat.Prime 311 ∧ Nat.Prime 1303 ∧ Nat.Prime 1489 ∧
    (19 : ℤ)^2-2*5^2=311 ∧ (45 : ℤ)^2-2*19^2=1303 ∧ (39 : ℤ)^2-2*4^2=1489 ∧
    ((19+5*845 : ZMod 961)^30 = 342) ∧ ((19-5*845 : ZMod 961)^30 = 311) ∧
    ((45+19*845 : ZMod 961)^30 = 497) ∧ ((45-19*845 : ZMod 961)^30 = 125) ∧
    ((39+4*845 : ZMod 961)^30 = 249) ∧ ((39-4*845 : ZMod 961)^30 = 187) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  decide

#print axioms nonzeroUnit_ray_sum
#print axioms anti_killed_of_unit
#print axioms fib_even_unit_gate
#print axioms root_free_artin_gate
#print axioms golden_unit_skew_is_fibonacci
#print axioms realSqrtTwo31_exact_depth
#print axioms actual_splitter_5209
#print axioms actual_nonsplitters
end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.SplitRayFrobenius

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.RamifiedPrimeUnitNorm

/-- Exact first-order power identity, with no inverse required. -/
theorem nil_square_power {R : Type*} [CommRing R] (x y : R) (hy : y^2=0) (n : ℕ) :
    (x+y)^(n+1) = x^(n+1) + (n+1 : ℕ) * x^n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+y),ih,Nat.cast_succ,Nat.cast_succ,pow_succ x (n+1),pow_succ x n]
    have H : (↑n+1:R) * x^n * y^2=0 := by rw [hy,mul_zero]
    push_cast
    linear_combination H

theorem power_mul_norm {R : Type*} [CommRing R] (x y : R) (hy : y^2=0) (n : ℕ) :
    (x+y)^n*(x*y)=x^n*(x*y) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [nil_square_power x y hy n]
    have H : ((n+1:ℕ):R)*x^n*x*y^2=0 := by rw [hy,mul_zero]
    linear_combination H

/-- Put p=n+3. For a conjugate pair over Z/p², y is the p-divisible
root and x is the opposite unit root. The trace and norm alone recover
the unit-root (p−1)-st power: T^(p−1)+N T^(p−3). -/
theorem trace_norm_root_free {R : Type*} [CommRing R] (x y : R) (n : ℕ)
    (hy : y^2=0) (hp : (↑(n+3):R)*(x*y)=0) :
    (x+y)^(n+2)+(x+y)^n*(x*y)=x^(n+2) := by
  rw [show n+2=(n+1)+1 by omega, nil_square_power x y hy (n+1),
    power_mul_norm x y hy n,pow_succ x n]
  have H := congrArg (fun a : R => x^n*a) hp
  push_cast at H ⊢
  linear_combination H

/-- Nilpotent augmentation cannot hide extra classes when the fixed
subgroup already surjects onto the first quotient. -/
theorem fixed_hits_quotient {A : Type*} [AddCommGroup A] (T : A →+ A)
    (H : AddSubgroup A) (hk : ∀ x ∈ H, T x=0)
    (hn : ∃ n, ∀ a, T^[n] a=0)
    (hr : ∀ a, ∃ b ∈ H, ∃ c, a=b+T c) : H=⊤ := by
  rcases hn with ⟨n,hn⟩
  have addIter : ∀ k a b, T^[k] (a+b) = T^[k] a + T^[k] b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  have memIter : ∀ k a, a ∈ H → T^[k] a ∈ H := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a ha
      rw [Function.iterate_succ_apply', hk _ (ih _ ha)]
      exact H.zero_mem
  have decomp : ∀ k a, ∃ b ∈ H, ∃ c, a=b+T^[k] c := by
    intro k
    induction k with
    | zero =>
      intro a
      exact ⟨0,H.zero_mem,a,by simp⟩
    | succ k ih =>
      intro a
      rcases ih a with ⟨b,hb,c,hc⟩
      rcases hr c with ⟨b',hb',c',hc'⟩
      exact ⟨b+T^[k] b', H.add_mem hb (memIter _ _ hb'), c', by
        rw [hc, hc',addIter,Function.iterate_succ_apply,add_assoc]⟩
  apply top_unique
  intro a _
  rcases decomp n a with ⟨b,hb,c,hc⟩
  simpa [hc, hn c] using hb

theorem realSqrtTwo31_opposite_unit :
    (7:ℤ)^2-2*3^2=31 ∧ (14:ZMod 961)^30+(31:ZMod 961)*14^28=900 ∧
    ((7:ZMod 961)-3*845)^30=900 := by decide

def binaryPower {R : Type*} [Monoid R] : ℕ → R → ℕ → R
  | 0, _, _ => 1
  | k+1, a, n => (if n % 2 = 0 then 1 else a)*binaryPower k (a*a) (n/2)

theorem binaryPower_eq {R : Type*} [Monoid R] (k : ℕ) (x : R) (n : ℕ)
    (hn : n<2^k) : binaryPower k x n = x^n := by
  induction k generalizing x n with
  | zero =>
    have h : n=0 := by simpa using hn
    simp [binaryPower,h]
  | succ k ih =>
    rw [binaryPower,ih]
    · have hrem : (if n % 2 = 0 then 1 else x)=x^(n%2) := by
        by_cases h : n%2=0
        · simp [h]
        · have h1 : n%2=1 := by omega
          simp [h1]
      rw [hrem,← pow_two, ← pow_mul,← pow_add,Nat.mod_add_div]
    · apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2
      simpa [pow_succ] using hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem realSqrtTwo1546463_opposite_unit :
    (1601:ℤ)^2-2*713^2=1546463 ∧
    (3202:ZMod 2391547810369)^1546462+
      (1546463:ZMod 2391547810369)*3202^1546460=1273597335966 := by
  refine ⟨by decide, ?_⟩
  rw [← binaryPower_eq 21 (3202:ZMod 2391547810369) 1546462 (by decide),
    ← binaryPower_eq 21 (3202:ZMod 2391547810369) 1546460 (by decide)]
  decide

#print axioms trace_norm_root_free
#print axioms fixed_hits_quotient
#print axioms realSqrtTwo31_opposite_unit
#print axioms realSqrtTwo1546463_opposite_unit
end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.RamifiedPrimeUnitNorm

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.HigherAntiNorm

/-- Norm, split-place lift, wild-unit depth and literal degree-25
cyclotomic coordinate for Q(sqrt(89)). 6=1+5. -/
theorem sqrt89_degree25_data :
    (447:ℤ)^2+447*106-22*106^2 = -1 ∧
    (17:ℤ)^2+17*4-22*4^2 = 5 ∧
    (97:ℤ)^2+97*23-22*23^2 = 2 ∧
    (142:ZMod 625)^2-142-22 = 0 ∧
    ((447:ZMod 625)+106*142)^4 = 501 ∧
    ((447:ZMod 625)+106*(1-142))^4 = 126 ∧
    ((17:ZMod 5)+4*142)=0 ∧
    ((17:ZMod 625)+4*(1-142))^4 = 56 ∧
    (6:ZMod 125)^11 = 56 ∧
    ((-2:ZMod 25)*11)=3 := by decide

/-- Exact positive and negative discriminant square-root brackets. -/
def sqrtPlus : List ℕ := [9, 18, 28, 37, 47, 56, 66, 75, 84, 94, 103, 113, 122, 132, 141, 150, 160, 169, 179, 188, 198, 207, 216, 226, 235, 245, 254, 264, 273, 283, 292, 301, 311, 320, 330, 339, 349, 358, 367, 377, 386, 396, 405, 415, 424, 433, 443, 452, 462, 471, 481, 490, 500, 509, 518, 528, 537, 547, 556, 566, 575, 584, 594, 603, 613, 622, 632, 641, 650, 660, 669, 679, 688, 698, 707, 716, 726, 735, 745, 754, 764, 773, 783, 792, 801, 811, 820, 830, 839, 849, 858, 867, 877, 886, 896, 905, 915, 924, 933, 943, 952, 962, 971, 981, 990]
def sqrtMinus : List ℕ := [9, 18, 28, 37, 47, 56, 66, 75, 84, 94, 103, 113, 122, 132, 141, 150, 160, 169, 179, 188, 198, 207, 216, 226, 235, 245, 254, 264, 273, 283, 292, 301, 311, 320, 330, 339, 349, 358, 367, 377, 386, 396, 405, 415, 424, 433, 443, 452, 462, 471, 481, 490, 499, 509, 518, 528, 537, 547, 556, 566, 575, 584, 594, 603, 613, 622, 632, 641, 650, 660, 669, 679, 688, 698, 707, 716, 726, 735, 745, 754, 764, 773, 783, 792, 801, 811, 820, 830, 839, 849, 858, 867, 877, 886, 896, 905, 915, 924, 933, 943, 952, 962, 971, 981, 990]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem sqrt89_fundamental_brackets :
    ∀ i : Fin 105, let b := (i:ℕ)+1
      let pos := 89*b*b+4
      let neg := 89*b*b-4
      let rp := sqrtPlus[i.val]?.getD 0
      let rm := sqrtMinus[i.val]?.getD 0
      rp*rp < pos ∧ pos < (rp+1)*(rp+1) ∧
      rm*rm < neg ∧ neg < (rm+1)*(rm+1) := by
  decide

theorem sqrt89_fundamental_bound :
    ∀ i : Fin 105, let b := (i:ℕ)+1
      let pos := 89*b*b+4
      let neg := 89*b*b-4
      pos.sqrt*pos.sqrt ≠ pos ∧ neg.sqrt*neg.sqrt ≠ neg := by
  intro i b pos neg
  obtain ⟨h1,h2,h3,h4⟩ := sqrt89_fundamental_brackets i
  have hp := Nat.eq_sqrt.2 ⟨h1.le,h2⟩
  have hm := Nat.eq_sqrt.2 ⟨h3.le,h4⟩
  change sqrtPlus[i.val]?.getD 0 = pos.sqrt at hp
  change sqrtMinus[i.val]?.getD 0 = neg.sqrt at hm
  constructor
  · rw [← hp]
    exact h1.ne
  · rw [← hm]
    exact h3.ne

theorem sqrt89_inert_three : ∀ x:ZMod 3, x^2-x-22≠0 := by decide

#print axioms sqrt89_degree25_data
#print axioms sqrt89_fundamental_bound
#print axioms sqrt89_inert_three
end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.HigherAntiNorm

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.TraceDefect

theorem firstOrderPower {R : Type*} [CommRing R] (a z : R) (hz : z*z=0) (n : ℕ) :
    (a+z)^(n+1)=a^(n+1)+(n+1:R)*a^n*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+z),ih,Nat.cast_succ,pow_succ a (n+1),pow_succ a n]
    have hh : ((↑n:R)+1)*a^n*z*z=0 := by rw [mul_assoc _ z z,hz,mul_zero]
    linear_combination (norm := ring) hh

/-- The first-order opposite-root correction from literal trace and norm.
No choice of p-adic root lift occurs in the resulting formula. -/
theorem opposite_power {R : Type*} [CommRing R] (T u v m : R) (hT : u+v=T)
    (hN : u*v=m) (hv:v*v=0) (n : ℕ) :
    u^(n+2)=T^(n+2)-(n+2:R)*T^n*m := by
  have hx : u=T+(-v) := by rw [← hT]; ring
  have hh : (-v)*(-v)=0 := by rw [neg_mul_neg,hv]
  have hpow := firstOrderPower T (-v) hh (n+1)
  have hm : T*v=m := by rw [← hT,add_mul,hv,add_zero,hN]
  calc
    _ = T^(n+2)+(n+2:R)*T^(n+1)*(-v) := by rw [hx]; simp only [Nat.cast_add, Nat.cast_one] at hpow; linear_combination (norm := ring) hpow
    _ = _ := by rw [pow_succ]; linear_combination (norm := ring) (-(n+2:R)*T^n)*hm

theorem local_unit_power_trace (p : ℕ) (hp : 3≤p) (T u v s : ZMod (p^2))
    (hT : u+v=T) (hN : u*v=s*(p:ZMod (p^2))) (hv : v*v=0) :
    u^(p-1)=T^(p-1)+(p:ZMod (p^2))*T^(p-3)*s := by
  let P := (p : ZMod (p^2))
  have hp0 : P^2=0 := (Nat.cast_pow p 2).symm.trans (ZMod.natCast_self _)
  have he : p-3+2=p-1 := by omega
  have ht := opposite_power T u v _ hT hN hv (p-3)
  rw [he] at ht
  have hh : (↑(p-3):ZMod (p^2)) + 2 = P-1 := by
    have H : (p-3)+(2+1)=p := by omega
    have H' : (↑(p-3):ZMod (p^2)) + (2+1) = P := by
      simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using congrArg (fun a:ℕ => (a:ZMod (p^2))) H
    linear_combination (norm := ring) H'
  rw [hh] at ht
  change _ = T^(p-1)- (P-1)*T^(p-3)*(s*P) at ht
  rw [ht]
  linear_combination (norm := ring) (-T^(p-3)*s)*hp0

/-- Trace one makes the opposite Fermat quotient exactly the norm sign. -/
theorem trace_one_opposite (p : ℕ) (hp : 3≤p) (u v s : ZMod (p^2))
    (hT : u+v=1) (hN : u*v=s*(p:ZMod (p^2))) (hv:v*v=0) :
    u^(p-1)=1+(p:ZMod (p^2))*s := by
  rw [local_unit_power_trace p hp 1 u v s hT hN hv]
  simp

/-- The digit in a first-order principal-unit value is canonical modulo p. -/
theorem canonical_digit (p : ℕ) (hp : 0<p) (x y : ℤ)
    (h : (1 : ZMod (p^2)) + (p:ZMod (p^2))*(x:ZMod (p^2)) =
         1 + (p:ZMod (p^2))*(y:ZMod (p^2))) :
    (x : ZMod p) = (y : ZMod p) := by
  have h' : ((↑((p:ℤ)*(x-y))) : ZMod (p^2))=0 := by
    push_cast
    linear_combination (norm := ring) h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  have hd' : (p:ℤ)*(p:ℤ) ∣ (p:ℤ)*(x-y) := by simpa [pow_two] using hd
  have hpn : (p:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) p).mpr
    ((Int.mul_dvd_mul_iff_left hpn).mp hd')
  push_cast at hf
  exact sub_eq_zero.mp hf

/-- Actual lifted Fermat residues, not independent readout parameters,
give the trace correction as an equality of canonical mod-p digits. -/
theorem canonical_fermat_trace (p : ℕ) (hp : 3≤p) (T s a b : ℤ)
    (u v : ZMod (p^2)) (hT : u+v=(T:ZMod (p^2)))
    (hN : u*v=(s:ZMod (p^2))*(p:ZMod (p^2))) (hv : v*v=0)
    (ha : u^(p-1) = 1 + (p:ZMod (p^2))*(a:ZMod (p^2)))
    (hb : (T:ZMod (p^2))^(p-1) = 1 + (p:ZMod (p^2))*(b:ZMod (p^2))) :
    (a : ZMod p) = (↑(b + s*T^(p-3)) : ZMod p) := by
  apply canonical_digit p (by omega) a (b+s*T^(p-3))
  rw [← ha, local_unit_power_trace p hp _ u v _ hT hN hv, hb]
  push_cast
  ring

#print axioms canonical_fermat_trace
#print axioms canonical_digit
#print axioms firstOrderPower
#print axioms local_unit_power_trace
#print axioms trace_one_opposite
end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.TraceDefect

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.Nonunit191

-- Exact inert/totally ramified comparison data used by the ray construction.
theorem local_coordinates :
    (21:ℤ)^2 % 125 = 191 % 125 ∧
    (521:ℤ)^2 % 625 = 191 % 625 ∧
    ((14:ℤ)-21)^4 % 125 = 26 ∧
    (6:ℤ)^5 % 125 = 26 ∧
    ((8994000:ℤ)+650783*521)^4 % 625 = 126 ∧
    ((8994000:ℤ)-650783*521)^4 % 625 = 501 := by norm_num

/-- The principal first layer forces a positive unit defect that persists;
    the degeneracy of the second genus image then pins the second strong
    ambiguity budget. A nonzero quotient is reflection-plus, so a₂≥1. -/
theorem signed_profile
    (a₁ b₁ d₁ a₂ b₂ d₂ : ℕ)
    (hs₁ : a₁+b₁+d₁=1)
    (ha₁ : a₁=0) (hb₁ : b₁=0)
    (hs₂ : a₂+b₂+d₂=2) (hmon : d₁≤d₂) (ha₂ : 1≤a₂) :
    d₁=1 ∧ a₂=1 ∧ b₂=0 ∧ d₂=1 := by omega

/-- Exact relative norm factorization in the quadratic carrier.
The identification with the class-field resultant is supplied separately. -/
theorem relative_norm_factor {R : Type*} [CommRing R] (s : R) (hs : s*s=191) :
    (14-s)*(8994000-650783*s)=250215553-18104962*s := by
  linear_combination 650783*hs

#print axioms D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.Nonunit191.local_coordinates
#print axioms D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.Nonunit191.signed_profile
end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.Nonunit191
