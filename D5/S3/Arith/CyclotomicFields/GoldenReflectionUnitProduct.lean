/- GID: D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct
   mirror-E: none(waiver:conditional-reflection-unit-product)
   anchors: []
   utility: none
   digest: Reflection-unit product quotient with exact exponent constraint on its Hilbert-Ninety extension coordinate. -/
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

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
