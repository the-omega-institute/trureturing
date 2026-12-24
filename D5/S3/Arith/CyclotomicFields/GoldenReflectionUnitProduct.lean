/- GID: D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct
   mirror-E: none(waiver:conditional-reflection-unit-product)
   anchors: []
   utility: none
   digest: Reflection-unit product quotient with exact exponent constraint on its Hilbert-Ninety extension coordinate. -/
import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct

/-- Relations in the two-generator anti-coinvariant quotient. -/
def Rel (m c k x y : ℤ) : Prop := ∃ r s : ℤ, x=m*r+k*s ∧ y=c*s

theorem rel_iff (m c k x y : ℤ) (hc : c ≠ 0) :
    Rel m c k x y ↔ c ∣ y ∧ m ∣ x-k*(y/c) := by
  constructor
  · rintro ⟨r,s,rfl,rfl⟩
    refine ⟨⟨s,rfl⟩,⟨r,?_⟩⟩
    rw [Int.mul_ediv_cancel_left _ hc]
    ring
  · rintro ⟨⟨s,hs⟩,r,hr⟩
    refine ⟨r,s,?_,hs⟩
    rw [hs,Int.mul_ediv_cancel_left _ hc] at hr
    calc x = (x-k*s)+k*s := by ring
         _ = m*r+k*s := by rw [hr]

/-- The chosen quotient coordinate is intrinsic modulo the kernel order. -/
theorem slope_invariance (m c k K x y : ℤ) (h : m ∣ k-K) :
    Rel m c k x y ↔ Rel m c K x y := by
  obtain ⟨a,ha⟩ := h
  constructor
  · rintro ⟨r,s,hx,hy⟩
    refine ⟨r+a*s,s,?_,hy⟩
    calc x = m*r+k*s := hx
         _ = m*r+((k-K)+K)*s := by ring
         _ = m*(r+a*s)+K*s := by rw [ha]; ring
  · rintro ⟨r,s,hx,hy⟩
    refine ⟨r-a*s,s,?_,hy⟩
    calc x = m*r+K*s := hx
         _ = m*r+(k-(k-K))*s := by ring
         _ = m*(r-a*s)+k*s := by rw [ha]; ring

/-- A cyclic ramification norm removes every inadmissible extension class. -/
theorem ramification_exponent_iff (p : ℤ) (n b d : ℕ) (k : ℤ)
    (hp : p ≠ 0) (hd : d≤n) :
    Rel (p^(b+d)) (p^(n-d)) k 0 (p^n) ↔ p^b ∣ k := by
  have hc : (p^(n-d):ℤ) ≠ 0 := pow_ne_zero _ hp
  have hv : p^n = p^(n-d)*p^d := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [rel_iff _ _ _ _ _ hc,hv,Int.mul_ediv_cancel_left _ hc]
  constructor
  · rintro ⟨_,r,hr⟩
    refine ⟨-r,?_⟩
    rw [pow_add] at hr
    apply mul_left_cancel₀ (pow_ne_zero d hp)
    calc p^d*k = -(0-k*p^d) := by ring
         _ = p^d*(p^b*(-r)) := by rw [hr]; ring
  · rintro ⟨r,hr⟩
    exact ⟨⟨p^d,rfl⟩,⟨-r,by rw [hr,pow_add]; ring⟩⟩

theorem split_if_zero_defect (p : ℤ) (n b : ℕ) (k : ℤ) (hp : p ≠ 0)
    (hx : Rel (p^b) (p^n) k 0 (p^n)) (x y : ℤ) :
    Rel (p^b) (p^n) k x y ↔ p^b ∣ x ∧ p^n ∣ y := by
  have h : p^b ∣ k := (ramification_exponent_iff p n b 0 k hp (Nat.zero_le _)).mp (by simpa using hx)
  rw [slope_invariance _ _ _ 0 _ _ (by simpa using h)]
  rw [rel_iff _ _ _ _ _ (pow_ne_zero _ hp)]
  simp [and_comm]

/-- Changing the chosen norm lift shears the quotient coordinates. -/
theorem change_lift (m c k a x y : ℤ) :
    Rel m c (k+c*a) x y ↔ Rel m c k (x-a*y) y := by
  constructor
  · rintro ⟨r,s,hx,hy⟩
    refine ⟨r,s,?_,hy⟩
    rw [hx,hy]
    ring
  · rintro ⟨r,s,hx,hy⟩
    refine ⟨r,s,?_,hy⟩
    calc x = (x-a*y)+a*y := by ring
         _ = m*r+(k+c*a)*s := by rw [hx,hy]; ring

theorem product_index (p n a b d : ℕ) (h : a+b+d=n) :
    p^(n-a)*p^(n-d) = p^(n+b) := by
  rw [← pow_add]
  congr 1
  omega

#print axioms rel_iff
#print axioms slope_invariance
#print axioms ramification_exponent_iff
#print axioms split_if_zero_defect
#print axioms change_lift
#print axioms product_index
end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionRegulator

theorem cyclic_weighted_telescope (x : ℕ → ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (i+1 : ℤ) * (x i - x (i+1))) =
      (∑ i ∈ Finset.range m, x i) - m * x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

theorem cyclic_derivative_image (d : ℕ → ℤ) (m : ℕ)
    (hm : (∑ i ∈ Finset.range m, d i) = 0) :
    ((m : ℤ) ∣ ∑ i ∈ Finset.range m, (i+1 : ℤ) * d i) ↔
      ∃ x : ℕ → ℤ, x m = x 0 ∧ (∑ i ∈ Finset.range m, x i) = 0 ∧
        ∀ i < m, d i = x i - x (i+1) := by
  constructor
  · rintro ⟨k, hk⟩
    let x : ℕ → ℤ := fun i => -k - ∑ j ∈ Finset.range i, d j
    have hx (i : ℕ) : d i = x i - x (i+1) := by
      dsimp [x]
      rw [Finset.sum_range_succ]
      ring
    have hxm : x m = -k := by simp [x, hm]
    refine ⟨x, by simp [x, hm], ?_, fun i _ => hx i⟩
    have ht := cyclic_weighted_telescope x m
    have hn : (∑ i ∈ Finset.range m, (i+1 : ℤ) * (x i - x (i+1))) =
        ∑ i ∈ Finset.range m, (i+1 : ℤ) * d i := by
      simp only [← hx]
    rw [hn, hk, hxm] at ht
    calc
      _ = (m : ℤ) * k + (m : ℤ) * -k := by rw [ht]; ring
      _ = 0 := by ring
  · rintro ⟨x, hxm, hsum, hx⟩
    have ht := cyclic_weighted_telescope x m
    have hn : (∑ i ∈ Finset.range m, (i+1 : ℤ) * (x i - x (i+1))) =
        ∑ i ∈ Finset.range m, (i+1 : ℤ) * d i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hx i (Finset.mem_range.mp hi)]
    rw [hn, hsum, hxm] at ht
    exact ⟨-x 0, by rw [ht]; ring⟩


private def wt (m : ℕ) (d : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range m, (i+1 : ℤ) * d i

private theorem center_weight (m : ℕ) (x y : ℕ → ℤ) (z : ℤ) :
    wt m (fun i => x i - y i - 2*z) =
      wt m (fun i => x i-y i) - (2*z)*wt m (fun _ => 1) := by
  unfold wt
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem center_weight_dvd (m : ℕ) (x y : ℕ → ℤ) (z : ℤ)
    (h2 : (m : ℤ) ∣ (2*z)*wt m (fun _ => 1)) :
    ((m : ℤ) ∣ wt m (fun i => x i-y i)) ↔
      ((m : ℤ) ∣ wt m (fun i => x i-y i-2*z)) := by
  rw [center_weight]
  constructor
  · intro h; exact dvd_sub h h2
  · intro h
    convert dvd_add h h2 using 1; ring

private theorem double_weight (m : ℕ) :
    2 * wt m (fun _ => 1) = (m : ℤ) * (m + 1) := by
  induction m with
  | zero => simp [wt]
  | succ m ih =>
    simp only [wt, Finset.sum_range_succ, mul_one, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [mul_add, ih]
    ring

theorem two_reflection_lattice_image (m : ℕ) (x y : ℕ → ℤ)
    (hxy : (∑ i ∈ Finset.range m, x i) + (∑ i ∈ Finset.range m, y i) = 0) :
    ((m : ℤ) ∣ ∑ i ∈ Finset.range m, x i) ∧
      ((m : ℤ) ∣ ∑ i ∈ Finset.range m, (i+1 : ℤ)*(x i-y i)) ↔
    ∃ (z : ℤ) (a b : ℕ → ℤ), b m = b 0 ∧
      (∑ i ∈ Finset.range m, a i) = 0 ∧
      (∑ i ∈ Finset.range m, b i) = 0 ∧
      ∀ i < m, x i = z + a i + b i ∧ y i = -z + a i + b (i+1) := by
  have hc (z : ℤ) : ((m : ℤ) ∣ wt m (fun i => x i-y i)) ↔
      ((m : ℤ) ∣ wt m (fun i => x i-y i-2*z)) := by
    apply center_weight_dvd
    refine ⟨z * (m+1), ?_⟩
    calc
      _ = z * (2 * wt m (fun _ => 1)) := by ring
      _ = _ := by rw [double_weight]; ring
  constructor
  · rintro ⟨⟨z, hz⟩, hd⟩
    have hy : (∑ i ∈ Finset.range m, y i) = -(m : ℤ)*z := by
      rw [hz] at hxy
      linarith
    let d : ℕ → ℤ := fun i => x i - y i - 2*z
    have hd0 : (∑ i ∈ Finset.range m, d i) = 0 := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        hz, hy]
      ring
    obtain ⟨b, hbm, hb, hdiff⟩ := (cyclic_derivative_image d m hd0).mp ((hc z).mp hd)
    let a : ℕ → ℤ := fun i => x i-z-b i
    refine ⟨z,a,b,hbm,?_,hb,?_⟩
    · simp [a, Finset.sum_sub_distrib, hz, hb]
    · intro i hi
      have hi' := hdiff i hi
      dsimp [a,d] at *
      exact ⟨by ring, by linarith⟩
  · rintro ⟨z,a,b,hbm,ha,hb,h⟩
    have hsumx : (∑ i ∈ Finset.range m, x i) = (m : ℤ)*z := by
      calc
        _ = ∑ i ∈ Finset.range m, (z+a i+b i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (h i (Finset.mem_range.mp hi)).1
        _ = _ := by simp [Finset.sum_add_distrib, ha, hb]
    refine ⟨⟨z,hsumx⟩, (hc z).mpr ?_⟩
    have ht := cyclic_weighted_telescope b m
    rw [hb,hbm] at ht
    refine ⟨-b 0, ?_⟩
    calc
      _ = ∑ i ∈ Finset.range m, (i+1 : ℤ)*(b i-b (i+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only
        rw [(h i (Finset.mem_range.mp hi)).1, (h i (Finset.mem_range.mp hi)).2]
        ring
      _ = _ := by rw [ht]; ring

theorem two_reflection_mark_surjective (m : ℕ) (hm : 2 ≤ m) (s w : ℤ) :
    ∃ x y : ℕ → ℤ,
      (∑ i ∈ Finset.range m, x i) = s ∧
      (∑ i ∈ Finset.range m, y i) = -s ∧
      (∑ i ∈ Finset.range m, (i+1 : ℤ)*(x i-y i)) = w := by
  let e (j : ℕ) (i : ℕ) : ℤ := if i = j then 1 else 0
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have S0 : (∑ i ∈ Finset.range m, e 0 i) = 1 := by simp [e,h0]
  have S1 : (∑ i ∈ Finset.range m, e 1 i) = 1 := by simp [e,h1]
  have W0 : (∑ i ∈ Finset.range m, (i+1 : ℤ)*e 0 i) = 1 := by
    simp [e, mul_ite, h0]
  have W1 : (∑ i ∈ Finset.range m, (i+1 : ℤ)*e 1 i) = 2 := by
    simp [e, mul_ite,h1]
  let t := w-2*s
  refine ⟨fun i => (s-t)*e 0 i+t*e 1 i, fun i => -s*e 0 i, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, S0, ← Finset.mul_sum, S1]
    ring
  · rw [← Finset.mul_sum,S0]
    ring
  · have h (i : ℕ) :
        (i+1 : ℤ)*((s-t)*e 0 i+t*e 1 i- -s*e 0 i) =
          (2*s-t)*((i+1 : ℤ)*e 0 i)+t*((i+1 : ℤ)*e 1 i) := by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum,W0,W1,t]
    ring
end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionRegulator
#print axioms D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionRegulator.cyclic_derivative_image
#print axioms D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionRegulator.two_reflection_lattice_image
#print axioms D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionRegulator.two_reflection_mark_surjective

namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => geom p n + p^n

def differentSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => differentSum p n + (p^(n+1)-p^n)*(n+2)

theorem geom_identity (p n : ℕ) (hp : 1 ≤ p) :
    geom p n * (p-1) + 1 = p^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
      rw [geom, Nat.add_mul, pow_succ]
      have hh : p-1+1=p := by omega
      calc
        geom p n*(p-1) + p^n*(p-1)+1
            = (geom p n*(p-1)+1)+p^n*(p-1) := by ring
        _ = p^n*(p-1+1) := by rw [ih]; ring
        _ = p^n*p := by rw [hh]

theorem different_identity (p n : ℕ) (hp : 1 ≤ p) :
    differentSum p n + geom p n + 1 = (n+1)*p^n := by
  induction n with
  | zero => simp [differentSum,geom]
  | succ n ih =>
      have hh : p^n ≤ p^(n+1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have he : p^(n+1)-p^n+p^n=p^(n+1) := Nat.sub_add_cancel hh
      have hmul := congrArg (fun t : ℕ => t*(n+2)) he
      rw [Nat.add_mul] at hmul
      rw [differentSum, geom]
      calc
        differentSum p n + (p^(n+1)-p^n)*(n+2) +
              (geom p n+p^n) + 1
            = (differentSum p n+geom p n+1) +
                 p^n + (p^(n+1)-p^n)*(n+2) := by ring
        _ = p^n*(n+2)+(p^(n+1)-p^n)*(n+2) := by rw [ih]; ring
        _ = (n+1+1)*p^(n+1) := by rw [Nat.add_comm (p^n*(n+2)), hmul]; ring

theorem trace_floor_below (d s n m i : ℕ) (hs : s<m)
    (hd : d+s+1=(n+1)*m) (hi : i≤s) :
    (d+i)/m=n := by
  have hh : (n+1)*m=n*m+m := by ring
  rw [hh] at hd
  exact Nat.div_eq_of_lt_le (by omega) (by rw [hh]; omega)

theorem trace_floor_critical_after (d s n m : ℕ)
    (hs : s<m) (hd : d+s+1=(n+1)*m) :
    (d+(s+1))/m=n+1 := by
  have h : d+(s+1)=(n+1)*m := by omega
  rw [h]
  exact Nat.mul_div_cancel _ (by omega)

theorem derivative_residues_distinct (m i j u v : ℕ) (hi : i<m) (hj : j<m)
    (he : u*m+i=v*m+j) : i=j := by
  have hz := congrArg (fun t : ℕ => t % m) he
  simpa [Nat.add_comm _ i, Nat.add_comm _ j, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hz

theorem critical_derivative_slot (d s n m j v : ℕ) (hs : s<m)
    (hd : d+s+1=(n+1)*m)
    (hj : 1≤j) (hjm : j≤m) (he : d=v*m+(j-1)) :
    v=n ∧ j+s=m := by
  have hv := trace_floor_below d s n m 0 hs hd (Nat.zero_le _)
  rw [Nat.add_zero, he] at hv
  have hdiv : (v*m+(j-1))/m=v := Nat.div_eq_of_lt_le (by omega) (by
    rw [show (v+1)*m=v*m+m by ring]; omega)
  rw [hdiv] at hv
  subst v
  rw [show (n+1)*m=n*m+m by ring] at hd
  exact ⟨rfl, by omega⟩

#print axioms geom_identity
#print axioms different_identity
#print axioms trace_floor_below
#print axioms trace_floor_critical_after
#print axioms derivative_residues_distinct
#print axioms critical_derivative_slot
end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace

open scoped BigOperators
open Finset

namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace

private theorem unit_product_eq_neg_one (A : Type*) [Field A] [Fintype Aˣ] :
    ∏ x : Aˣ, x = (-1 : Aˣ) := by
  classical
  have h : (∏ x ∈ (@univ Aˣ _).erase (-1), x) = 1 :=
    prod_involution (fun x _ => x⁻¹) (by simp)
      (fun a => by simp +contextual [Units.inv_eq_self_iff])
      (fun a => by simp [@inv_eq_iff_eq_inv _ _ a]) (by simp)
  rw [← insert_erase (mem_univ (-1 : Aˣ)), prod_insert (notMem_erase _ _), h, mul_one]

/-- Exact residue contributed by one nontrivial lower jump. For a split prime the
coefficient line is Frobenius-fixed; in the inert case it is Frobenius-odd. -/
theorem jump_line_product {A K : Type*} [Field A] [Fintype A]
    [Fintype Aˣ] [Field K] (f : A →+* K) (p : ℕ) (hp : 0 < p)
    (hodd : Odd p) (hcard : Fintype.card A = p)
    (c χ : K) (hc : c ≠ 0) (hf : c^p = χ*c) :
    ∏ a : Aˣ, (-(f (a : A)*c)) = -χ := by
  classical
  have hcardU : Fintype.card Aˣ = p-1 := by
    have h := Fintype.card_units A
    rw [hcard] at h
    -- The supplied Fintype on units need not be definitionally the chosen one.
    exact (@Fintype.card_congr Aˣ Aˣ _ (@instFintypeUnitsOfDecidableEq A _ _ _)
      (Equiv.refl _)).trans h
  have hχ : c^(p-1)=χ := by
    apply mul_right_cancel₀ hc
    rwa [← pow_succ, show p-1+1=p by omega]
  have heven : Even (p-1) := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hodd
    omega
  have hu : (∏ a : Aˣ, f (a : A)) = -1 := by
    let F : Aˣ →* K := f.toMonoidHom.comp (Units.coeHom A)
    change (∏ a : Aˣ, F a) = -1
    rw [← map_prod, unit_product_eq_neg_one]
    change f (-1) = -1
    simp
  simp_rw [show ∀ a : Aˣ, -(f (a : A)*c) = f (a : A)*(-c) by intro a; ring]
  rw [Finset.prod_mul_distrib, hu, Finset.prod_const, Finset.card_univ, hcardU,
    heven.neg_pow, hχ]
  ring

/-- In a cyclic odd-p wild group each of the nontrivial lower jumps contributes
the same sign, because each nonzero element of the quotient has odd multiplicity. -/
theorem jump_sign_repeated {K : Type*} [Field K] (χ : K)
    (hχ : χ = 1 ∨ χ = -1) (k : ℕ) (hk : Odd k) :
    (-χ)^k = -χ := by
  rcases hχ with rfl | rfl
  · exact hk.neg_one_pow
  · simp

/-- Multiply the residue factors, including the norm-unit correction. -/
theorem critical_trace_residue_product {K : Type*} [Field K]
    (χ u : K) (hχ : χ = 1 ∨ χ = -1) (n : ℕ)
    (multiplicity : Fin n → ℕ) (hm : ∀ i, Odd (multiplicity i)) :
    (∏ i : Fin n, (-χ)^(multiplicity i)) * u^n = ((-χ)*u)^n := by
  have hprod : (∏ i : Fin n, (-χ)^(multiplicity i)) = (-χ)^n := by
    simp only [jump_sign_repeated χ hχ _ (hm _), Finset.prod_const, card_univ,
      Fintype.card_fin]
  rw [hprod, mul_pow]

#print axioms jump_line_product
#print axioms jump_sign_repeated
#print axioms critical_trace_residue_product
end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace

open scoped BigOperators
open Finset
namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.CriticalHankel

theorem reversal_sign (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)).sign = (-1 : ℤˣ)^(n*(n-1)/2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have h (j : Fin n) :
      (∏ i ∈ Iio j, (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1)) =
        (-1 : ℤˣ)^j.val := by
    rw [prod_congr rfl (g := fun _ => (-1 : ℤˣ))]
    · rw [prod_const, Fin.card_Iio]
    · intro i hi
      simp [Fin.rev_lt_rev, not_lt_of_ge (mem_Iio.mp hi).le]
  simp_rw [h, prod_pow_eq_pow_sum]
  congr 1
  simpa only [Fin.sum_univ_eq_sum_range (fun i : ℕ => i)] using Finset.sum_range_id n

theorem critical_hankel_det {K : Type*} [CommRing K] (s : ℕ) (T : ℕ → K)
    (hT : ∀ j, s < j → T j = 0) :
    Matrix.det ((fun (i j : Fin (s+1)) => T (i.val+j.val)) : Matrix (Fin (s+1)) (Fin (s+1)) K) =
      (-1 : K)^((s+1)*s/2) * (T s)^(s+1) := by
  let H : Matrix (Fin (s+1)) (Fin (s+1)) K := fun i j => T (i.val+j.val)
  let J : Equiv.Perm (Fin (s+1)) := Fin.revPerm
  have htri : (H.submatrix id J).IsUpperTriangular := by
    intro i j hji
    change T (i.val + j.rev.val) = 0
    apply hT
    rw [Fin.val_rev]
    have hj : j.val < i.val := hji
    have hi := i.isLt
    omega
  have hd (i : Fin (s+1)) : H.submatrix id J i i = T s := by
    change T (i.val+i.rev.val) = T s
    rw [Fin.val_rev]
    have hi := i.isLt
    congr 1
    omega
  have hh := Matrix.det_of_isUpperTriangular htri
  simp_rw [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.det_permute'] at hh
  have hs : ((J.sign : ℤ) : K) = (-1 : K)^((s+1)*s/2) := by
    dsimp [J]
    rw [reversal_sign, show s+1-1=s by omega]
    simp
  change H.det = _
  change ((J.sign : ℤ) : K) * H.det = _ at hh
  have hinv : ((J.sign : ℤ) : K) * ((J.sign : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul]
    rcases Int.units_eq_one_or J.sign with h | h <;> simp [h]
  calc
    H.det = ((J.sign : ℤ) : K) * (((J.sign : ℤ) : K) * H.det) := by rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [hh, hs]

#print axioms reversal_sign
#print axioms critical_hankel_det

/-- The radical of a truncated trace Hankel form consists exactly of vectors
whose coefficients through the critical degree vanish. -/
theorem critical_hankel_radical {K : Type*} [Field K] (s m : ℕ) (hm : s < m)
    (T v : ℕ → K) (hT : ∀ j, s < j → T j = 0) (hs : T s ≠ 0) :
    (∀ i < m, ∑ j ∈ range m, T (i+j)*v j = 0) ↔ (∀ j ≤ s, v j = 0) := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hrow := h (s-i) (by omega)
      have hsum : (∑ j ∈ range m, T (s-i+j)*v j) = T (s-i+i)*v i := by
        apply sum_eq_single i
        · intro j _ hj
          by_cases hj' : j < i
          · rw [ih j hj' (by omega), mul_zero]
          · rw [hT (s-i+j) (by omega), zero_mul]
        · intro hh
          exact False.elim (hh (mem_range.mpr (by omega)))
      rw [hsum, Nat.sub_add_cancel hi] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left hs
  · intro h i _
    exact sum_eq_zero fun j _ => by
      by_cases hj : j ≤ s
      · rw [h j hj, mul_zero]
      · rw [hT (i+j) (by omega), zero_mul]

#print axioms critical_hankel_radical

/-- The second Jordan block is obtained by restricting to powers from a onward
and reducing the trace pairing after division by one more uniformizer. -/
theorem shifted_hankel_det {K : Type*} [CommRing K] (a s : ℕ) (T : ℕ → K)
    (hT : ∀ j, 2*a+s < j → T j = 0) :
    Matrix.det ((fun (i j : Fin (s+1)) => T (2*a+(i.val+j.val))) :
      Matrix (Fin (s+1)) (Fin (s+1)) K) =
      (-1 : K)^((s+1)*s/2) * (T (2*a+s))^(s+1) := by
  apply critical_hankel_det s (fun i => T (2*a+i))
  intro j hj
  exact hT _ (Nat.add_lt_add_left hj _)

#print axioms shifted_hankel_det

end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.CriticalHankel


open scoped BigOperators

namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.ReflectionCoefficientFilter

def derivativeWeight (m j v : ℤ) : ℤ := (v+1)*m-j-1

theorem derivative_weight_ge_iff (m s j n v : ℤ)
    (hs : 0 ≤ s ∧ s < m) (hj : 0 ≤ j ∧ j < m) :
    derivativeWeight m s n ≤ derivativeWeight m j v ↔
      n + (if s < j then 1 else 0) ≤ v := by
  unfold derivativeWeight
  split_ifs with h
  · constructor
    · intro hv
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_right (show v+1 ≤ n+1 by omega)
        (show 0 ≤ m by omega)
      omega
    · intro hv
      have hmul := mul_le_mul_of_nonneg_right (show n+2 ≤ v+1 by omega)
        (show 0 ≤ m by omega)
      nlinarith only [hmul, hs.1, hj.2]
  · constructor
    · intro hv
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_right (show v+1 ≤ n by omega)
        (show 0 ≤ m by omega)
      nlinarith only [hv, hmul, hs.2, hj.1]
    · intro hv
      have hmul := mul_le_mul_of_nonneg_right (show n+1 ≤ v+1 by omega)
        (show 0 ≤ m by omega)
      omega

theorem derivative_weight_eq_iff (m s j n v : ℤ)
    (hs : 0 ≤ s ∧ s < m) (hj : 0 ≤ j ∧ j < m) :
    derivativeWeight m j v = derivativeWeight m s n ↔ j=s ∧ v=n := by
  constructor
  · intro he
    have h₁ := (derivative_weight_ge_iff m s j n v hs hj).mp (ge_of_eq he)
    have h₂ := (derivative_weight_ge_iff m j s v n hj hs).mp (le_of_eq he)
    rcases lt_trichotomy s j with h|h|h
    · simp [h,not_lt_of_ge h.le] at h₁ h₂
      omega
    · subst j
      simp only [lt_irrefl, ite_false, add_zero] at h₁ h₂
      exact ⟨rfl,le_antisymm h₂ h₁⟩
    · simp [h,not_lt_of_ge h.le] at h₁ h₂
      omega
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The coefficient valuation box is equivalent to an attained minimum
over the finite set of nonzero derivative terms. -/
theorem derivative_minimum_iff_coefficient_box
    (I : Finset ℤ) (m s n : ℤ) (v : ℤ → ℤ)
    (hs : 0 ≤ s ∧ s < m) (hI : ∀ j ∈ I, 0 ≤ j ∧ j < m) :
    ((∀ j ∈ I, derivativeWeight m s n ≤ derivativeWeight m j (v j)) ∧
      ∃ j ∈ I, derivativeWeight m j (v j) = derivativeWeight m s n) ↔
    s ∈ I ∧ v s = n ∧ ∀ j ∈ I, n + (if s < j then 1 else 0) ≤ v j := by
  constructor
  · rintro ⟨hl, j, hj, he⟩
    obtain ⟨heq,hv⟩ := (derivative_weight_eq_iff m s j n (v j) hs (hI j hj)).mp he
    subst j
    exact ⟨hj,hv,fun k hk => (derivative_weight_ge_iff m s k n (v k) hs (hI k hk)).mp (hl k hk)⟩
  · rintro ⟨hm, hv, hb⟩
    refine ⟨fun j hj => (derivative_weight_ge_iff m s j n (v j) hs (hI j hj)).mpr (hb j hj), s, hm, ?_⟩
    rw [hv]

/-- A Newton identity with Eisenstein coefficients collapses modulo one more
prime digit. The divisibility of previous traces comes from the trace ideal. -/
theorem newton_next_digit
    (p : ℤ) (n j : ℕ) (c T : ℕ → ℤ)
    (hc : ∀ i ∈ Finset.Ioo 0 j, p ∣ c i)
    (ht : ∀ i ∈ Finset.Ioo 0 j, p^n ∣ T (j-i))
    (hNewton : T j+(j:ℤ)*c j = -(∑ i ∈ Finset.Ioo 0 j, c i*T (j-i))) :
    Int.ModEq (p^(n+1)) (T j) (-(j:ℤ)*c j) := by
  have hsum : p^(n+1) ∣ ∑ i ∈ Finset.Ioo 0 j, c i*T (j-i) := by
    apply Finset.dvd_sum
    intro i hi
    rw [pow_succ, mul_comm (p^n) p]
    exact mul_dvd_mul (hc i hi) (ht i hi)
  rw [Int.modEq_iff_dvd]
  have he : -(j:ℤ)*c j - T j = ∑ i ∈ Finset.Ioo 0 j, c i*T (j-i) := by linarith
  rwa [he]

/-- The actual critical digit without calculating a Newton table. -/
theorem normalized_critical_trace_digit
    (p : ℤ) (n j : ℕ) (c T : ℕ → ℤ) (a b : ℤ) (hp : p ≠ 0)
    (ha : T j = p^n*a) (hb : c j = p^n*b)
    (hc : ∀ i ∈ Finset.Ioo 0 j, p ∣ c i)
    (ht : ∀ i ∈ Finset.Ioo 0 j, p^n ∣ T (j-i))
    (hNewton : T j+(j:ℤ)*c j = -(∑ i ∈ Finset.Ioo 0 j, c i*T (j-i))) :
    Int.ModEq p a (-(j:ℤ)*b) := by
  have h := newton_next_digit p n j c T hc ht hNewton
  rw [Int.modEq_iff_dvd, ha, hb, pow_succ] at h
  rw [Int.modEq_iff_dvd]
  have he : -(j:ℤ)*(p^n*b) - p^n*a = p^n*(-(j:ℤ)*b-a) := by ring
  rw [he] at h
  obtain ⟨q,hq⟩ := h
  refine ⟨q, mul_left_cancel₀ (pow_ne_zero n hp) ?_⟩
  rw [← mul_assoc]
  exact hq

#print axioms derivative_minimum_iff_coefficient_box
#print axioms normalized_critical_trace_digit
end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.ReflectionCoefficientFilter

namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.ReflectionTower

/-- A norm with all normalized conjugate factors congruent to one preserves
one extra digit after multiplication by a positive power of the uniformizer. -/
theorem norm_power_trace_congruence
    {R : Type*} [CommRing R] {ι : Type*} (F : Finset ι)
    (I J : Ideal R) (x : R) (u : ι → R) (j : ℕ)
    (hu : ∀ k ∈ F, u k - 1 ∈ I) (hx : x^(F.card*j) ∈ J)
    (T : R →+ ℤ) (d : ℤ) (hT : ∀ y ∈ J * I, d ∣ T y) :
    Int.ModEq d (T (x^(F.card*j))) (T ((∏ k ∈ F, x * u k)^j)) := by
  have hu' : ∀ k ∈ F, Ideal.Quotient.mk I (u k) = 1 := by
    intro k hk
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    exact hu k hk
  have hq : Ideal.Quotient.mk I ((∏ k ∈ F, u k)^j) = Ideal.Quotient.mk I (1 : R) := by
    rw [map_pow, map_prod, Finset.prod_congr rfl hu']
    simp
  have hv := (Ideal.Quotient.eq.mp hq)
  have hp : (∏ k ∈ F, x * u k)^j - x^(F.card*j) =
      x^(F.card*j) * ((∏ k ∈ F, u k)^j - 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_pow, ← pow_mul, mul_sub, mul_one]
  rw [Int.modEq_iff_dvd, ← map_sub]
  rw [hp]
  exact hT _ (Ideal.mul_mem_mul hx hv)

/-- The neighboring first trace digit is the previous tower critical digit.
Trace transitivity contributes the factor p. -/
theorem lower_critical_digit_transfer
    (p : ℤ) (n : ℕ) (a b : ℤ) (hp : p ≠ 0)
    (h : Int.ModEq (p^(n+1)) (p^n*a) (p^n*b)) :
    Int.ModEq p a b := by
  rw [Int.modEq_iff_dvd, pow_succ, ← mul_sub] at h
  rw [Int.modEq_iff_dvd]
  obtain ⟨q,hq⟩ := h
  refine ⟨q, mul_left_cancel₀ (pow_ne_zero n hp) ?_⟩
  rwa [← mul_assoc]

/-- In a genuine tower, the penultimate first-block coefficient retains the
previous critical digit. This is stronger than the derivative minimum. -/
theorem penultimate_coefficient_digit
    (p : ℤ) (n j : ℕ) (c T : ℕ → ℤ) (b e : ℤ)
    (hp : p ≠ 0)
    (htrace : Int.ModEq (p^(n+1)) (T j) (p^n*b))
    (hcoeff : (j:ℤ)*c j = p^n*e)
    (hc : ∀ i ∈ Finset.Ioo 0 j, p ∣ c i)
    (ht : ∀ i ∈ Finset.Ioo 0 j, p^n ∣ T (j-i))
    (hNewton : T j+(j:ℤ)*c j = -(∑ i ∈ Finset.Ioo 0 j, c i*T (j-i))) :
    Int.ModEq p (-e) b := by
  have hnew := ReflectionCoefficientFilter.newton_next_digit p n j c T hc ht hNewton
  have he : -(j:ℤ)*c j = p^n*(-e) := by
    rw [neg_mul, hcoeff, mul_neg]
  rw [he] at hnew
  exact lower_critical_digit_transfer p n (-e) b hp (hnew.symm.trans htrace)

/-- Whole diagonal of earlier critical digits, at the p-power shifted indices
in one coherent norm tower. The digit transport supplier is the ramification
and trace-ideal computation. -/
theorem critical_digit_staircase
    (p d : ℕ) (q : ℕ → ℕ → ℤ) (i : ℕ)
    (H : ∀ k x : ℕ, Int.ModEq (p:ℤ) (q (d+k+1) (p*x)) (q (d+k) x)) :
    ∀ k : ℕ, Int.ModEq (p:ℤ) (q (d+k) (p^k*i)) (q d i) := by
  intro k
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Nat.add_succ, pow_succ, mul_comm (p^k) p, mul_assoc]
    exact (H k (p^k*i)).trans hk

#print axioms critical_digit_staircase
#print axioms norm_power_trace_congruence
#print axioms lower_critical_digit_transfer
#print axioms penultimate_coefficient_digit
end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.ReflectionTower

namespace D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.RelativeNormPrecision
/-- The minimum term of the degree-p relative different fixes the first
nonleading coefficient, and constrains all other positive-degree coefficients. -/
theorem relative_derivative_box (p B r v : ℤ)
    (hr : 1 ≤ r ∧ r < p)
    (h : p*B+p-2 ≤ p*v+r-1) :
    B ≤ v ∧ (r < p-1 → B+1 ≤ v) ∧
      (p*v+r-1 = p*B+p-2 ↔ r=p-1 ∧ v=B) := by
  have hp : 0 ≤ p := by omega
  have hB : B ≤ v := by
    by_contra! hh
    have hle := mul_le_mul_of_nonneg_left (show v+1 ≤ B by omega) hp
    nlinarith only [hle,h,hr.1,hr.2]
  have hnext : r < p-1 → B+1 ≤ v := by
    intro hlt
    by_contra! hn
    have he : v=B := by omega
    subst v
    linarith
  refine ⟨hB,hnext,?_⟩
  constructor
  · intro he
    have huv : v ≤ B := by
      by_contra! hgt
      have hle := mul_le_mul_of_nonneg_left (show B+1 ≤ v by omega) hp
      nlinarith only [hle,he,hr.1]
    have hev : v=B := le_antisymm huv hB
    subst v
    exact ⟨by linarith,rfl⟩
  · rintro ⟨rfl,rfl⟩
    ring
/-- Norm evaluation shifts every nonconstant coefficient by one relative
valuation unit compared with its derivative. The distinguished term occurs
at r=p−1; all others have strictly greater evaluation valuation. -/
theorem relative_norm_eval_slot (p B r v : ℤ)
    (hr : 1 ≤ r ∧ r < p)
    (h : p*B+p-2 ≤ p*v+r-1) :
    p*B+p-1 ≤ p*v+r ∧
      (p*v+r = p*B+p-1 ↔ r=p-1 ∧ v=B) := by
  refine ⟨by linarith,?_⟩
  have he := (relative_derivative_box p B r v hr h).2.2
  constructor
  · intro h'
    exact he.mp (by linarith)
  · intro h'
    have hm := he.mpr h'
    linarith
/-- Raising two elements in the pth ideal power to a positive power retains
all extra ideal precision already present in their difference. -/
theorem ideal_power_difference {R : Type*} [CommRing R] (P : Ideal R)
    (p r : ℕ) (a b : R) (ha : a ∈ P^p) (hb : b ∈ P^p)
    (hab : a-b ∈ P^r) (k : ℕ) :
    a^(k+1)-b^(k+1) ∈ P^(r+p*k) := by
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    have hp : b^(k+1) ∈ P^(p*(k+1)) := by
      rw [pow_mul]
      exact Ideal.pow_mem_pow hb _
    have hv : a*(a^(k+1)-b^(k+1)) ∈ P^(r+p*(k+1)) := by
      have hh := Ideal.mul_mem_mul ha ih
      rw [← pow_add] at hh
      convert hh using 2
      rw [Nat.mul_succ]; omega
    have hw : (a-b)*b^(k+1) ∈ P^(r+p*(k+1)) := by
      have hh := Ideal.mul_mem_mul hab hp
      simpa only [← pow_add] using hh
    have he : a^(k+1+1)-b^(k+1+1)=a*(a^(k+1)-b^(k+1))+(a-b)*b^(k+1) := by
      rw [pow_succ, pow_succ]
      ring
    rw [he]
    exact Ideal.add_mem _ hv hw
/-- The relative norm correction crosses the *second* absolute trace cutoff
at every index strictly beyond the preceding critical slot. -/
theorem second_digit_cutoff (p s k m r : ℕ)
    (hp : 3 ≤ p) (hs : p*s+1 = r) (hk : s < k) :
    m+r+1 ≤ m-1+p*k := by
  have he : p*s+p ≤ p*k := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left p (by omega)
  omega
/-- Exact two-digit trace transfer from the relative-norm precision and the
absolute trace-ideal divisor. The genuine conductor supplies both inputs. -/
theorem second_digit_norm_trace {R : Type*} [CommRing R] (P : Ideal R)
    (p m s j : ℕ) (a b : R) (ha : a ∈ P^p) (hb : b ∈ P^p)
    (hab : a-b ∈ P^(m+p-1)) (hcut : m+s+1 ≤ m+p-1+p*j)
    (T : R →+ ℤ) (d : ℤ) (hT : ∀ y ∈ P^(m+s+1), d ∣ T y) :
    Int.ModEq d (T (b^(j+1))) (T (a^(j+1))) := by
  have he := ideal_power_difference P p (m+p-1) a b ha hb hab j
  have hin : a^(j+1)-b^(j+1) ∈ P^(m+s+1) :=
    Ideal.pow_le_pow_right hcut he
  rw [Int.modEq_iff_dvd, ← map_sub]
  exact hT _ hin

#print axioms relative_derivative_box
#print axioms relative_norm_eval_slot
#print axioms second_digit_cutoff
#print axioms second_digit_norm_trace
end D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.RelativeNormPrecision
