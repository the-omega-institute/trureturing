/- GID: D5/S3/Arith/CyclotomicFields/GoldenSignedNormBudget
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenSignedNormBudget
   mirror-E: none(waiver:conditional-split-anti-layer)
   anchors: []
   utility: none
   digest: Signed norm budgets obstruct later unit saturation and classify persistent marked extensions. -/
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget

theorem upper_unit_defect_bound (n v a b d B : ℕ)
    (sum : a+b+d=n) (genus : n-v≤a) (lowerMinus : B≤b) :
    d+B≤min n v := by omega

theorem full_signed_saturation (m n v a b d A B D : ℕ)
    (hmn : m≤n) (hv : v≤m)
    (sum : a+b+d=m) (sum' : A+B+D=n)
    (genus : m-v≤a) (genus' : n-v≤A)
    (sat : b+d=v) (normMinus : b≤B) (normUnit : d≤D) :
    a=m-v ∧ A=n-v ∧ b=B ∧ d=D := by omega

theorem first_minus_at_depth_one (n a b d : ℕ) (hn : 1≤n)
    (sum : a+b+d=n) (genus : n-1≤a) (minus : 1≤b) :
    a=n-1 ∧ b=1 ∧ d=0 := by omega

theorem signed_first_trichotomy (a b d l : ℕ)
    (sum : a+b+d=1) (hplus : l%2=0 → a=0)
    (hminus : l%2=1 → b=0) (hquotient : l%2=0 → d=0) :
    (l%2=0 ∧ a=0 ∧ b=1 ∧ d=0) ∨
    (l%2=1 ∧ a=1 ∧ b=0 ∧ d=0) ∨
    (l%2=1 ∧ a=0 ∧ b=0 ∧ d=1) := by omega

/-- Divisibility test for marked minus extension once its order has stabilized. -/
theorem stable_marked_minus_kernel (p b c k : ℕ) (hp : 0<p) :
    p^b∣p^c*k ↔ p^(b-c)∣k := by
  by_cases h : b≤c
  · have hh : c=b+(c-b) := by omega
    rw [Nat.sub_eq_zero_of_le h,pow_zero,hh,pow_add]
    exact iff_of_true ⟨p^(c-b)*k, Nat.mul_assoc _ _ _⟩ (one_dvd k)
  · have hh : b=c+(b-c) := by omega
    have hh' : p^b=p^c*p^(b-c) := by
      calc
        p^b = p^(c+(b-c)) := congrArg (fun q : ℕ => p^q) hh
        _ = _ := pow_add _ _ _
    rw [hh']
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      rw [Nat.mul_assoc] at hz
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) hz
    · rintro ⟨z,rfl⟩
      exact ⟨z,(Nat.mul_assoc _ _ _).symm⟩

/-- A full exponent lattice can have a nontrivial valuation step as well as unit index. -/
def SignedLattice (m q t x y : ℤ) : Prop := ∃ k : ℤ, y=q*k ∧ m∣x-t*k

theorem signed_lattice_equal_of_inclusion (m q t T : ℤ) (hq : q≠0)
    (h : ∀ x y, SignedLattice m q T x y → SignedLattice m q t x y) :
    ∀ x y, SignedLattice m q T x y ↔ SignedLattice m q t x y := by
  have w : SignedLattice m q T T q := by
    exact ⟨1, by ring, by simp⟩
  obtain ⟨k,hk,hd⟩:=h T q w
  have hmul : q*(k-1)=0 := by linear_combination -hk
  have hk' : k=1 := by
    rcases mul_eq_zero.mp hmul with hc | hc
    · exact False.elim (hq hc)
    · omega
  have hdiv : m∣T-t := by simpa [hk'] using hd
  intro x y
  constructor
  · exact h x y
  · rintro ⟨j,hj,hdj⟩
    obtain ⟨l,hl⟩:=hdiv
    obtain ⟨v,hv⟩:=hdj
    refine ⟨j,hj,v-l*j,?_⟩
    calc
      x-T*j = (x-t*j)-(T-t)*j := by ring
      _ = m*(v-l*j) := by rw [hl,hv]; ring

#print axioms upper_unit_defect_bound
#print axioms full_signed_saturation
#print axioms first_minus_at_depth_one
#print axioms signed_first_trichotomy
#print axioms stable_marked_minus_kernel
#print axioms signed_lattice_equal_of_inclusion
end D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget
