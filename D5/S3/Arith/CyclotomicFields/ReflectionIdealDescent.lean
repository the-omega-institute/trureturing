/- GID: D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionIdealDescent
   mirror-E: none(waiver:specified-first-layer-unit-norm)
   anchors: []
   utility: none
   digest: One first-jet-zero reflection candidate computes the golden norm exponent. -/
import Mathlib.Algebra.Module.LinearMap.Basic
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
