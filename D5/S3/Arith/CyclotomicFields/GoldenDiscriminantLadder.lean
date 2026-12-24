/- GID: D5/S3/Arith/CyclotomicFields/GoldenDiscriminantLadder
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenDiscriminantLadder
   mirror-E: none(waiver:golden-anti-ray-wss-exact-ramification-ladder)
   anchors: []
   utility: none
   digest: The golden Fibonacci congruence is division-free over residue rings, and the associated dihedral conductor and lower-different ladders agree at each depth. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace D5.S3.Arith.CyclotomicFields.GoldenDiscriminantLadder
open Finset
open scoped BigOperators

/-- Number of lower steps before depth n, as a division-free geometric sum. -/
def geom (p : ℤ) (n : ℕ) : ℤ := ∑ k ∈ range n, p^k

/-- There are p^(k+1)-p^k characters of order p^(k+1); each contributes k+2. -/
def conductors (p : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range n, ((k:ℤ)+2)*(p^(k+1)-p^k)

/-- The initial extra p^n−1 is inertia at lower index zero.
The k-th positive-index segment has length p^k and group order p^(n−k). -/
def lowerDifferent (p : ℤ) (n : ℕ) : ℤ :=
  (p^n-1)+∑ k ∈ range n, p^k*(p^(n-k)-1)

theorem geom_mul (p : ℤ) (n : ℕ) : (p-1)*geom p n=p^n-1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom, sum_range_succ] at ih ⊢
    rw [pow_succ]
    linear_combination ih

theorem geom_add (p : ℤ) (a d : ℕ) :
    geom p (a+d)=geom p a+p^a*geom p d := by
  induction d with
  | zero => simp [geom]
  | succ d ih =>
    change geom p (a+d+1)=geom p a+p^a*geom p (d+1)
    unfold geom at ih ⊢
    rw [sum_range_succ, (show ∑ k ∈ range (d+1), p^k = _ from sum_range_succ _ d),
      ih, pow_add]
    ring

theorem conductor_closed (p : ℤ) (n : ℕ) :
    conductors p n=((n:ℤ)+1)*p^n-1-geom p n := by
  induction n with
  | zero => simp [conductors,geom]
  | succ n ih =>
    unfold conductors geom at ih ⊢
    rw [sum_range_succ, (show ∑ k ∈ range (n+1), p^k = _ from sum_range_succ _ n), ih]
    push_cast
    ring

theorem different_eq_conductors (p : ℤ) (n : ℕ) :
    lowerDifferent p n=conductors p n := by
  rw [conductor_closed]
  have hsum : (∑ k ∈ range n, p^k*(p^(n-k)-1)) =
      ∑ k ∈ range n, (p^n-p^k) := by
    apply sum_congr rfl
    intro k hk
    have h : p^k*p^(n-k)=p^n := by
      rw [←pow_add,Nat.add_sub_of_le (mem_range.mp hk).le]
    linear_combination h
  unfold lowerDifferent geom
  rw [hsum,sum_sub_distrib]
  simp
  ring

theorem relative_conductor (p : ℤ) (a d : ℕ) :
    conductors p (a+d)-p^d*conductors p a =
      (d:ℤ)*p^(a+d)+(p-2)*geom p d := by
  have hg : geom p (a+d)=geom p d+p^d*geom p a := by
    rw [Nat.add_comm,geom_add]
  rw [conductor_closed,conductor_closed,hg,pow_add,Nat.cast_add]
  linear_combination (geom_mul p d).symm

theorem reflection_fixed (n : ℕ) (c : ZMod (2*n+1)) :
    ∃! z : ZMod (2*n+1), c-z=z := by
  let k : ZMod (2*n+1) := (n:ZMod (2*n+1))+1
  have hn : (2:ZMod (2*n+1))*(n:ZMod (2*n+1))+1=0 := by
    exact_mod_cast (ZMod.natCast_self (2*n+1))
  have h2 : (2:ZMod (2*n+1))*k=1 := by dsimp [k]; linear_combination hn
  refine ⟨k*c, ?_, ?_⟩
  · linear_combination -c*h2
  · intro y hy
    linear_combination -k*hy - y*h2

/-- Division-free Binet identity: valid in residue rings with zero divisors,
so it may be transported to every genuine prime-power precision. -/
theorem fib_power_difference {R : Type*} [CommRing R] (a b : R)
    (f : ℕ → ℕ) (f0 : f 0=0) (f1 : f 1=1) (fs : ∀ i, f (i+2)=f i+f (i+1))
    (ha : a^2=a+1) (hb : b^2=b+1) (n : ℕ) :
    a^n-b^n=(a-b)*(f n : R) := by
  have step (x : R) (hx : x^2=x+1) (i : ℕ) :
      x^(i+2)=x^i+x^(i+1) := by
    rw [pow_add,hx,pow_succ]
    ring
  suffices ∀ i : ℕ, a^i-b^i=(a-b)*(f i : R) ∧
      a^(i+1)-b^(i+1)=(a-b)*(f (i+1) : R) from (this n).1
  intro i
  induction i with
  | zero => simp [f0,f1]
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    change a^(i+2)-b^(i+2)=(a-b)*(f (i+2) : R)
    rw [step a ha,step b hb,fs,Nat.cast_add]
    linear_combination ih.1+ih.2

theorem ratio_fib_iff {R : Type*} [CommRing R] (a b c d : R)
    (f : ℕ → ℕ) (f0 : f 0=0) (f1 : f 1=1) (fs : ∀ i, f (i+2)=f i+f (i+1))
    (ha : a^2=a+1) (hb : b^2=b+1) (hc : b*c=1) (hd : (a-b)*d=1) (n : ℕ) :
    (a*c)^n=1 ↔ (f n : R)=0 := by
  have hbc : b^n*c^n=1 := by rw [←mul_pow,hc,one_pow]
  have h := fib_power_difference a b f f0 f1 fs ha hb n
  constructor
  · intro h0
    rw [mul_pow] at h0
    calc
      (f n : R) = (a^n-b^n)*d := by
        rw [h]
        linear_combination -(f n : R)*hd
      _ = 0 := by
        have hz : a^n-b^n=0 := by
          calc
            a^n-b^n = (a^n*c^n-b^n*c^n)*b^n := by
              linear_combination -(a^n-b^n)*hbc
            _ = 0 := by rw [h0,hbc,sub_self,zero_mul]
        rw [hz,zero_mul]
  · intro h0
    rw [h0,mul_zero] at h
    rw [mul_pow,sub_eq_zero.mp h,hbc]

theorem golden_ratio_fib_iff {R : Type*} [CommRing R] (a b j : R)
    (f : ℕ → ℕ) (f0 : f 0=0) (f1 : f 1=1) (fs : ∀ i, f (i+2)=f i+f (i+1))
    (ha : a^2=a+1) (hb : b^2=b+1) (hs : a+b=1)
    (hp : a*b = -1) (hj : 5*j=1) (n : ℕ) :
    (-(a^2))^n=1 ↔ (f n : R)=0 := by
  have hbc : b*(-a)=1 := by linear_combination -hp
  have hsquare : (a-b)^2=5 := by
    linear_combination (a+b+1)*hs-4*hp
  have hj' : (a-b)*((a-b)*j)=1 := by
    linear_combination j*hsquare+hj
  have h := ratio_fib_iff a b (-a) ((a-b)*j) f f0 f1 fs ha hb hbc hj' n
  rw [show a*(-a)= -(a^2) by ring] at h
  exact h

theorem reflection_involution (n : ℕ) (c : ZMod (2*n+1)) :
    Function.Involutive (fun z => c-z) := by
  intro z
  ring

theorem relative_one (p : ℤ) (a : ℕ) :
    conductors p (a+1)-p*conductors p a = p^(a+1)+p-2 := by
  have h := relative_conductor p a 1
  norm_num [geom] at h
  linarith

end D5.S3.Arith.CyclotomicFields.GoldenDiscriminantLadder
