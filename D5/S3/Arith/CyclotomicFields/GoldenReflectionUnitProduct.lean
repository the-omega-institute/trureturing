/- GID: D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct
   mirror-E: none(waiver:conditional-reflection-unit-product)
   anchors: []
   utility: none
   digest: Reflection-unit product quotient with exact exponent constraint on its Hilbert-Ninety extension coordinate. -/
import Mathlib.Data.Int.Basic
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
