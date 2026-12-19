/- GID: D5/S3/Arith/CyclotomicFields/PrimeNormResidue
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/PrimeNormResidue
   mirror-E: none(waiver:ramified-prime-power-residue)
   anchors: []
   utility: none
   digest: Prime-power expansion and iteration in a prescribed ideal ramification layer. -/
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.PrimeNormResidue
open scoped BigOperators

theorem ramified_linear (p : ℕ) (hp : 3 ≤ p)
    (hchoose : ∀ i, i ≠ 0 → i < p → p ∣ p.choose i)
    {R : Type*} [CommRing R] (P : Ideal R)
    (m r : ℕ) (x : R) (hx : x ∈ P^r) (hP : (p:R) ∈ P^m)
    (hdeep : m+1 ≤ r+r) :
    (1+x)^p-1-(p:R)*x ∈ P^(m+r+1) := by
  have he : (1+x)^p-1-(p:R)*x =
      (∑ i ∈ Finset.range (p-2), x^(i+2)*(p.choose (i+2):R)) + x^p := by
    rw [add_comm (1:R) x, add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ]
    have hpa : p = (p-2)+1+1 := by omega
    conv_lhs =>
      lhs; lhs; lhs
      rw [hpa]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    rw [← hpa]
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, mul_one, pow_zero, pow_one, Nat.zero_add]
    ring
  rw [he]
  apply Ideal.add_mem
  · apply Submodule.sum_mem
    intro i hi
    obtain ⟨a,ha⟩ := hchoose (i+2) (by omega) (by
      have := Finset.mem_range.mp hi
      omega)
    have hh : x^(i+2) ∈ P^(r*(i+2)) := by
      rw [pow_mul]; exact Ideal.pow_mem_pow hx _
    have hcoeff : (p.choose (i+2):R) ∈ P^m := by
      rw [ha, Nat.cast_mul, mul_comm]
      exact Ideal.mul_mem_left _ _ hP
    apply Ideal.pow_le_pow_right (show m+r+1 ≤ r*(i+2)+m by
      rw [Nat.mul_add, Nat.mul_two]; omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul hh hcoeff
  · apply Ideal.pow_le_pow_right (show m+r+1 ≤ r*p by
      have hh := Nat.mul_le_mul_left r hp
      rw [show r*3 = r+r+r by omega] at hh
      omega)
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx _

theorem iterated_prime_residue (p : ℕ) (hp : 3 ≤ p)
    (hchoose : ∀ i, i ≠ 0 → i < p → p ∣ p.choose i) {R : Type*} [CommRing R] (P : Ideal R)
    (m r : ℕ) (x : R) (hx : x ∈ P^r) (hP : (p:R) ∈ P^m)
    (hdeep : m+1 ≤ r+r) (k : ℕ) :
    (1+x)^(p^k)-1-(p:R)^k*x ∈ P^(r+m*k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := (1+x)^(p^k)-1
    have hlead : (p:R)^k*x ∈ P^(r+m*k) := by
      rw [add_comm, pow_add]
      exact Ideal.mul_mem_mul (by rw [pow_mul]; exact Ideal.pow_mem_pow hP _) hx
    have hz : z ∈ P^(r+m*k) := by
      have hi := Ideal.pow_le_pow_right (show r+m*k ≤ r+m*k+1 by omega) ih
      have hh := Ideal.add_mem _ hi hlead
      convert hh using 1; dsimp [z]; ring
    have hfirst := ramified_linear p hp hchoose P m (r+m*k) z hz hP (by omega)
    have hrest : (p:R)*(z-(p:R)^k*x) ∈ P^(m+(r+m*k+1)) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul hP ih
    rw [Nat.mul_succ]
    have ha : r + (m*k+m)+1 = m+(r+m*k)+1 := by omega
    rw [ha]
    have hb : m+(r+m*k+1) = m+(r+m*k)+1 := by omega
    rw [hb] at hrest
    have hsum := Ideal.add_mem _ hfirst hrest
    rw [pow_succ p, pow_mul]
    convert hsum using 1; dsimp [z]; rw [pow_succ (p:R)]; ring
     

/-- The leading correction survives every odd-prime power in the
associated graded, one full ramification depth per iteration. -/
theorem odd_prime_power_residue (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    {R : Type*} [CommRing R] (P : Ideal R) (m r : ℕ)
    (x : R) (hx : x ∈ P^r) (hP : (p:R) ∈ P^m)
    (hdeep : m+1 ≤ r+r) (k : ℕ) :
    (1+x)^(p^k)-1-(p:R)^k*x ∈ P^(r+m*k+1) :=
  iterated_prime_residue p hp3 (fun _ hi hlt => hp.dvd_choose_self hi hlt)
    P m r x hx hP hdeep k

theorem principal_unit_linear {R : Type*} [CommRing R] (P : Ideal R)
    (r : ℕ) (x : R) (hx : x ∈ P^r) (j : ℕ) :
    (1+x)^j-1-(j:R)*x ∈ P^(r+r) := by
  have hx2 : x*x ∈ P^(r+r) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hx hx
  induction j with
  | zero => simp
  | succ j ih =>
    have he : (1+x)^(j+1)-1-((j+1:ℕ):R)*x =
        (1+x)*((1+x)^j-1-(j:R)*x)+(j:R)*(x*x) := by
      push_cast
      rw [pow_succ]
      ring
    rw [he]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ hx2)

theorem mixed_prime_power_residue (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    {R : Type*} [CommRing R] (P : Ideal R) (m r : ℕ)
    (x : R) (hx : x ∈ P^r) (hP : (p:R) ∈ P^m)
    (hdeep : m+1 ≤ r+r) (k a : ℕ) :
    (1+x)^(p^k*a)-1-(a:R)*(p:R)^k*x ∈ P^(r+m*k+1) := by
  let z := (1+x)^(p^k)-1
  have hi : z-(p:R)^k*x ∈ P^(r+m*k+1) :=
    odd_prime_power_residue p hp hp3 P m r x hx hP hdeep k
  have hlead : (p:R)^k*x ∈ P^(r+m*k) := by
    rw [add_comm,pow_add]
    exact Ideal.mul_mem_mul (by rw [pow_mul]; exact Ideal.pow_mem_pow hP _) hx
  have hz : z ∈ P^(r+m*k) := by
    have hh := Ideal.add_mem _ (Ideal.pow_le_pow_right (show r+m*k ≤ r+m*k+1 by omega) hi) hlead
    convert hh using 1
    ring
  have hh := principal_unit_linear P (r+m*k) z hz a
  have h₁ := Ideal.pow_le_pow_right (show r+m*k+1 ≤ (r+m*k)+(r+m*k) by omega) hh
  have h₂ := Ideal.mul_mem_left _ (a:R) hi
  have h₃ := Ideal.add_mem _ h₁ h₂
  rw [pow_mul]
  have he : 1+z=(1+x)^(p^k) := by dsimp [z]; ring
  rw [he] at h₃
  convert h₃ using 1
  ring

#print axioms mixed_prime_power_residue
#print axioms odd_prime_power_residue
#print axioms iterated_prime_residue
#print axioms ramified_linear
end D5.S3.Arith.CyclotomicFields.PrimeNormResidue
