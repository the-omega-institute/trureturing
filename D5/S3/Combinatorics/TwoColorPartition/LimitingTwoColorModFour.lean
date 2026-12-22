/- GID: D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour
   mirror-E: none(waiver:external-partition-conjecture)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Intervals,mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset,mathlib/module/Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries,mathlib/module/Mathlib.Data.Int.ModEq,mathlib/module/Mathlib.FieldTheory.Finite.Basic,mathlib/module/Mathlib.Order.Filter.AtTopBot.Finset,mathlib/module/Mathlib.RingTheory.Ideal.Quotient.Defs,mathlib/module/Mathlib.RingTheory.Ideal.Span,mathlib/module/Mathlib.RingTheory.PowerSeries.Expand,mathlib/module/Mathlib.RingTheory.PowerSeries.Inverse,mathlib/module/Mathlib.Tactic.IntervalCases,mathlib/module/Mathlib.Tactic.Linarith,mathlib/module/Mathlib.Tactic.LinearCombination,mathlib/module/Mathlib.Tactic.Positivity,mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: A finite series transform and a fixed-point-free pairing prove the limiting congruence. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The coefficient follows the Lean4Human 9BF1 target at 13bb95ba408e1db252b3652f8e2ca969bd1b51be.
The OmegaOdd lemmas adapt the finite Watson proof by AlyciaBHZ, reorganized and shortened here.
https://github.com/lean4human/L4H-20261222-075320-9BEF-MockThetaOmegaNotEventuallyPeriodicModuloOddPrimes/pull/4
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
The reduction follows Banerjee, Bringmann and El Bachraoui, arXiv:2604.02239, (4.1). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModFour

/- Finite partial fractions for the diagonal specialization of the universal
mock theta series. The limiting identity is Watson's Appell--Lerch formula. -/
namespace OmegaOdd
open Finset

variable {R : Type*} [CommRing R] (x : R) (u : ℕ → R)

private def ev (k : ℕ) : R := ∏ i ∈ range k, u (2*i+1)

private def ker (j : ℕ) : R := (1+x^(2*j+1))*u (2*j)

private def part (n j : ℕ) : R :=
  (-1:R)^j * x^(j*(j+1)) * ker x u j * ev u (n-j) * ev u (n+j+1)

private def residual (n j : ℕ) : R :=
  (-1:R)^j * x^(j*(j+1)+2*(n-j)) * (1-x^(4*j+2)) * ev u (n-j) * ev u (n+j+1)

private def boundary (n j : ℕ) : R :=
  (-1:R)^j * x^(j*(j+1)+2*(n-j)) * (1-x^(2*j)) * ev u (n-j) * ev u (n+j)

variable (hu : ∀ i, (1-x^(i+1))*u i = 1)
include hu

private theorem ev_step (k : ℕ) : (1-x^(2*(k+1)))*ev u (k+1) = ev u k := by
  unfold ev
  rw [prod_range_succ, mul_left_comm, show 2*(k+1) = 2*k+1+1 by omega, hu, mul_one]

private theorem ker_step (j : ℕ) : (1-x^(2*j+1))*ker x u j = 1+x^(2*j+1) := by
  unfold ker
  rw [mul_left_comm, hu, mul_one]

private theorem step (n j : ℕ) (hj : j ≤ n) :
    (1-x^(2*(n+1)+1))^2 * part x u (n+1) j =
      part x u n j + residual x u (n+1) j := by
  have e : (1-x^(2*(n+1)+1))^2 =
      (1-x^(2*(n+1-j)))*(1-x^(2*(n+1+j+1))) +
        x^(2*(n+1-j))*(1-x^(2*j+1))^2 := by
    let a := x^(2*(n+1-j))
    let b := x^(2*j+1)
    have e1 : x^(2*(n+1)+1) = a*b := by
      unfold a b
      rw [← pow_add]
      congr 1
      omega
    have e2 : x^(2*(n+1+j+1)) = a*b^2 := by
      unfold a b
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [e1,e2]
    change (1-a*b)^2 = (1-a)*(1-a*b^2)+a*(1-b)^2
    ring
  have hker : (1-x^(2*j+1))^2 * ker x u j = 1-x^(4*j+2) := by
    rw [sq, mul_assoc, ker_step x u hu, show 4*j+2=(2*j+1)*2 by omega,pow_mul]
    ring
  unfold part residual
  rw [e,add_mul]
  congr 1
  · rw [show n+1-j = n-j+1 by omega, show n+1+j = n+j+1 by omega]
    rw [← ev_step x u hu (n-j), ← ev_step x u hu (n+j+1)]
    ring
  · rw [← hker, pow_add x (j*(j+1)) (2*(n+1-j))]
    ring

private theorem diagonal (n : ℕ) :
    (1-x^(2*n+1))^2 * part x u n n = residual x u n n := by
  have hker : (1-x^(2*n+1))^2 * ker x u n = 1-x^(4*n+2) := by
    rw [sq, mul_assoc, ker_step x u hu, show 4*n+2=(2*n+1)*2 by omega,pow_mul]
    ring
  unfold part residual
  rw [← hker, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  ring

private theorem telescope (n j : ℕ) (hj : j < n) :
    (1-x^(2*n))*residual x u n j =
      boundary x u n j - boundary x u n (j+1) := by
  have h1 := ev_step x u hu (n+j)
  have h2 : (1-x^(2*(n-j)))*ev u (n-j) = ev u (n-(j+1)) := by
    simpa only [show n-(j+1)+1 = n-j by omega] using ev_step x u hu (n-(j+1))
  have he : (1-x^(2*n))*(1-x^(4*j+2)) =
      (1-x^(2*j))*(1-x^(2*(n+j+1))) +
      x^(2*j)*(1-x^(2*(j+1)))*(1-x^(2*(n-j))) := by
    let a := x^(2*(n-j))
    let b := x^(2*j)
    let c := x^2
    have e : x^(2*n) = a*b := by unfold a b; rw [← pow_add]; congr 1; omega
    have f : x^(4*j+2) = b^2*c := by unfold b c; rw [← pow_mul,← pow_add]; congr 1; omega
    have g : x^(2*(n+j+1)) = a*b^2*c := by
      unfold a b c
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      omega
    have h : x^(2*(j+1)) = b*c := by unfold b c; rw [← pow_add]; congr 1
    rw [e,f,g,h]
    change (1-a*b)*(1-b^2*c) = (1-b)*(1-a*b^2*c)+b*(1-b*c)*(1-a)
    ring
  have heq : (j+1)*(j+1+1)+2*(n-(j+1)) = (j*(j+1)+2*(n-j))+2*j := by
    rw [show (j+1)*(j+1+1) = j*(j+1)+2*j+2 by ring]
    omega
  unfold boundary residual
  rw [heq, pow_add x (j*(j+1)+2*(n-j)) (2*j),pow_succ (-1:R) j,
    show n+(j+1) = n+j+1 by omega, ← h1, ← h2]
  linear_combination ((-1:R)^j*x^(j*(j+1)+2*(n-j))*ev u (n-j)*ev u (n+j+1)) * he

private theorem cancel_res (n : ℕ) :
    ∑ j ∈ range (n+1+1), residual x u (n+1) j = 0 := by
  have e : (1-x^(2*(n+1)))*residual x u (n+1) (n+1) =
      boundary x u (n+1) (n+1) := by
    unfold residual boundary
    rw [← ev_step x u hu (n+1+(n+1)),show 2*(n+1+(n+1)+1)=4*(n+1)+2 by omega]
    ring
  have zero : (1-x^(2*(n+1))) * (∑ j ∈ range (n+1+1), residual x u (n+1) j) = 0 := by
    rw [sum_range_succ, mul_add, e, mul_sum]
    have t : ∑ j ∈ range (n+1), (1-x^(2*(n+1))) * residual x u (n+1) j =
        ∑ j ∈ range (n+1), (boundary x u (n+1) j - boundary x u (n+1) (j+1)) :=
      sum_congr rfl fun j hj => telescope x u hu _ j (mem_range.mp hj)
    rw [t,sum_range_sub',sub_add_cancel]
    simp [boundary]
  have inv : (1-x^(2*(n+1)))*u (2*n+1) = 1 := by
    rw [show 2*(n+1)=2*n+1+1 by omega,hu]
  rw [← one_mul (∑ j ∈ range (n+1+1), residual x u (n+1) j), ← inv,mul_comm _ (u _),
    mul_assoc, zero,mul_zero]

private theorem fractions (n : ℕ) :
    ∑ j ∈ range (n+1), part x u n j = (∏ i ∈ range (n+1), u (2*i))^2 := by
  induction n with
  | zero =>
    have h₀ := hu 0
    have h₁ := hu 1
    have k : (1+x) * u 1 = u 0 := by
      calc
        _ = (1+x) * u 1 * ((1-x^(0+1))*u 0) := by rw [h₀,mul_one]
        _ = ((1-x^(1+1))*u 1) * u 0 := by ring
        _ = _ := by rw [h₁,one_mul]
    simp [part,ker,ev]
    linear_combination u 0 * k
  | succ n ih =>
    have h : (1-x^(2*(n+1)+1))^2 * (∑ j ∈ range (n+1+1), part x u (n+1) j) =
        ∑ j ∈ range (n+1), part x u n j := by
      rw [sum_range_succ, mul_add, diagonal x u hu, mul_sum]
      have t : ∑ j ∈ range (n+1), (1-x^(2*(n+1)+1))^2 * part x u (n+1) j =
          ∑ j ∈ range (n+1), (part x u n j + residual x u (n+1) j) :=
        sum_congr rfl fun j hj => step x u hu _ j (Nat.le_of_lt_succ (mem_range.mp hj))
      have z := cancel_res x u hu n
      rw [sum_range_succ] at z
      rw [t,sum_add_distrib,add_assoc,z,add_zero]
    rw [prod_range_succ,mul_pow,← ih,← h,mul_right_comm,← mul_pow,hu,one_pow,one_mul]

end OmegaOdd

/- A finite Durfee rectangle identity in a ring with nilpotent variable. -/
namespace OmegaOdd
open Finset
variable {R : Type*} [CommRing R] (x : R) (u : ℕ → R)

private def rect (a k : ℕ) : R :=
  x^(2*k*(k+a)) * ev u k * ev u (k+a)

private def edge (a k : ℕ) : R :=
  x^(2*k*(k+a)) * (1-x^(2*k)) * ev u k * ev u (k+a)

private theorem nil_ge {K : ℕ} (hx : x^(K+1) = 0) {m : ℕ} (h : K < m) : x^m = 0 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show K+1 ≤ m from h)
  rw [hi,pow_add,hx,zero_mul]

variable (hu : ∀ i, (1-x^(i+1))*u i = 1)
include hu

private theorem diff (a k : ℕ) :
    rect x u a k - rect x u (a+1) k = edge x u a k - edge x u a (k+1) := by
  have reduce : edge x u a (k+1) =
      x^(2*k*(k+a))*x^(2*k)*x^(2*(k+a+1))*ev u k*ev u (k+a+1) := by
    unfold edge
    rw [mul_assoc (x^_ : R) (1-_) (ev u _), ev_step x u hu,
      show k+1+a = k+a+1 by omega, ← pow_add, ← pow_add]
    rw [show 2*(k+1)*(k+a+1) = 2*k*(k+a)+2*k+2*(k+a+1) by ring]
  rw [reduce]
  unfold rect edge
  rw [show k+(a+1)=k+a+1 by omega, show 2*k*(k+a+1)=2*k*(k+a)+2*k by ring,
    pow_add x (2*k*(k+a)) (2*k), ← ev_step x u hu (k+a)]
  ring

private theorem stable {K : ℕ} (hx : x^(K+1)=0) (a : ℕ) :
    ∑ k ∈ range (K+1), rect x u a k = ∑ k ∈ range (K+1), rect x u (a+1) k := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp_rw [diff x u hu a]
  rw [sum_range_sub']
  have hi : K < 2*(K+1)*(K+1+a) := by
    have h := Nat.le_mul_of_pos_right (2*(K+1)) (show 0 < K+1+a by omega)
    omega
  simp [edge,nil_ge x hx hi]

private theorem durfee {K : ℕ} (hx : x^(K+1)=0) (a : ℕ) :
    ∑ k ∈ range (K+1), rect x u a k = ev u K := by
  have same (b : ℕ) : ∑ k ∈ range (K+1), rect x u b k =
      ∑ k ∈ range (K+1), rect x u 0 k := by
    induction b with
    | zero => rfl
    | succ b ih => rw [← stable x u hu hx b, ih]
  rw [same a,← same K]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [rect,ev]
  intro j _ hj
  have hi : K < 2*j*(j+K) := by
    have h := Nat.le_mul_of_pos_left (j+K) (show 0 < 2*j by omega)
    omega
  simp [rect,nil_ge x hx hi]

end OmegaOdd

namespace OmegaOdd
open Finset
variable {R : Type*} [CommRing R] (x : R) (u : ℕ → R)

private def wat (j : ℕ) : R :=
  (-1:R)^j * x^(3*j^2+3*j+1) * ker x u j

private theorem collect (f : ℕ → ℕ → R) (K : ℕ) :
    (∑ n ∈ range (K+1), ∑ j ∈ range (n+1), f j (n-j)) =
      ∑ j ∈ range (K+1), ∑ k ∈ range (K-j+1), f j k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => f j (K+1-j)),
      sum_range_succ (fun j => ∑ k ∈ range (K+1-j+1), f j k)]
    rw [← add_assoc, ← sum_add_distrib, Nat.sub_self]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have jl := mem_range.mp hj
      rw [show K+1-j = K-j+1 by omega,sum_range_succ (f j) (K-j+1)]
    simp

private theorem regroup (n j : ℕ) (le : j ≤ n) :
    x^(2*n*(n+1)+1) * part x u n j = wat x u j * rect x u (2*j+1) (n-j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold part wat rect
  rw [show j+k-j = k by omega,show k+(2*j+1)=j+k+j+1 by omega]
  have ex : x^(2*(j+k)*(j+k+1)+1)*x^(j*(j+1)) =
      x^(3*j^2+3*j+1)*x^(2*k*(j+k+j+1)) := by
    rw [← pow_add,← pow_add]
    congr 1
    ring
  linear_combination ((-1:R)^j*ker x u j*ev u k*ev u (j+k+j+1)) * ex

private theorem watson (hu : ∀ i, (1-x^(i+1))*u i = 1) (K : ℕ) (hx : x^(K+1) = 0) :
    (∑ n ∈ range (K+1), x^(2*n*(n+1)+1) * (∏ i ∈ range (n+1), u (2*i))^2) =
      (∑ j ∈ range (K+1), wat x u j) * ev u K := by
  let f := fun j k => wat x u j * rect x u (2*j+1) k
  have split (n : ℕ) : x^(2*n*(n+1)+1) * (∏ i ∈ range (n+1), u (2*i))^2 =
      ∑ j ∈ range (n+1), f j (n-j) := by
    rw [← fractions x u hu, mul_sum]
    exact sum_congr rfl fun j hj => regroup x u n j (Nat.le_of_lt_succ (mem_range.mp hj))
  simp_rw [split]
  rw [collect f, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← durfee x u hu hx (2*j+1), mul_sum]
  refine sum_subset (range_mono (show K-j+1 ≤ K+1 by omega)) ?_
  intro k _ h
  have small := mt mem_range.mpr h
  have hi : K < (3*j^2+3*j+1)+2*k*(k+(2*j+1)) := by
    have t := Nat.le_mul_of_pos_right (2*k) (show 0 < k+(2*j+1) by omega)
    omega
  unfold f wat rect
  have e : x^(3*j^2+3*j+1)*x^(2*k*(k+(2*j+1))) = 0 := by
    rw [← pow_add,nil_ge x hx hi]
  linear_combination ((-1:R)^j*ker x u j*ev u k*ev u (k+(2*j+1))) * e

end OmegaOdd

namespace OmegaOdd
open Finset PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℤ

private def cutIdeal (K : ℕ) : Ideal PS := Ideal.span {X^(K+1)}

private def cut (K : ℕ) := Ideal.Quotient.mk (cutIdeal K)

private theorem cut_iff (K : ℕ) (a b : PS) :
    cut K a = cut K b ↔ ∀ i, i ≤ K → coeff i a = coeff i b := by
  calc
    _ ↔ a-b ∈ cutIdeal K := Ideal.Quotient.eq
    _ ↔ (X : PS)^(K+1) ∣ a-b := Ideal.mem_span_singleton
    _ ↔ ∀ i, i < K+1 → coeff i (a-b) = 0 := PowerSeries.X_pow_dvd_iff
    _ ↔ _ := by simp only [map_sub,sub_eq_zero,Nat.lt_succ_iff]

private theorem cut_nil (K : ℕ) : (cut K (X : PS))^(K+1) = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private def recip (i : ℕ) : PS := invOfUnit (1-X^(i+1)) 1

private theorem recip_step (i : ℕ) : (1-X^(i+1))*recip i = 1 := by
  apply mul_invOfUnit
  simp

private def wterm (i : ℕ) : PS := X^(2*i*(i+1)+1)*(∏ j ∈ range (i+1), recip (2*j))^2

private def ws : PS := PowerSeries.mk fun N => ∑ i ∈ range (N+1), coeff N (wterm i)

private theorem cut_ws (K : ℕ) : cut K ws = cut K (∑ i ∈ range (K+1),wterm i) := by
  apply (cut_iff _ _ _).mpr
  intro m hm
  rw [ws,coeff_mk,map_sum]
  refine sum_subset (range_mono (Nat.succ_le_succ hm)) ?_
  intro i _ h
  have hi := mt mem_range.mpr h
  have lt : m < 2*i*(i+1)+1 := by
    have t := Nat.le_mul_of_pos_right (2*i) (show 0 < i+1 by omega)
    omega
  rw [wterm, coeff_X_pow_mul',ite_eq_right (not_le.mpr lt)]

private theorem recip_coeff (i d : ℕ) : coeff d (recip i) = if i+1 ∣ d then 1 else 0 := by
  induction d using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n (R := ℤ)) (recip_step i)
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul',coeff_one] at e
    by_cases hn : i+1 ≤ n
    · rw [ite_eq_left hn,ite_eq_right (show n ≠ 0 by omega)] at e
      rw [sub_eq_zero.mp e, ih (n-(i+1)) (by omega)]
      have ha : i+1 ∣ n-(i+1) ↔ i+1 ∣ n := by
        constructor
        · intro h
          simpa only [Nat.sub_add_cancel hn] using dvd_add h (dvd_refl (i+1))
        intro h
        exact Nat.dvd_sub h (dvd_refl _)
      simp only [ha]
    · rw [ite_eq_right hn,sub_zero] at e
      rw [e]
      have ha : i+1 ∣ n ↔ n=0 := by
        constructor
        · intro h
          by_contra ne
          exact hn (Nat.le_of_dvd (by omega) h)
        rintro rfl
        exact dvd_zero _
      simp only [ha]

end
end OmegaOdd

namespace OmegaOdd
open PowerSeries Finset Filter
noncomputable section

private def evenProd (m : ℕ) : PS := ∏ j ∈ range m, (1-X^(2*j+1+1))

private def eulerEven : PS := expand 2 (by decide) (pentagonalSeries ℤ)

private theorem cut_prod (K : ℕ) : cut K eulerEven = cut K (evenProd K) := by
  have eventually : ∀ᶠ m : ℕ in atTop, ∀ i ∈ range (K+1),
      coeff i (∏ j ∈ range m, (1 - (X : PS) ^ (j+1))) = coeff i (pentagonalSeries ℤ) := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ i)
  obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop K).and eventually).exists
  have pe : evenProd m = expand 2 (by decide)
      (∏ j ∈ range m, (1 - (X : PS) ^ (j+1))) := by
    rw [evenProd,map_prod]
    apply prod_congr rfl
    intro j _
    rw [map_sub,map_one,map_pow,expand_X,← pow_mul,show 2*(j+1)=2*j+1+1 by omega]
  have eq : cut K eulerEven = cut K (evenProd m) := by
    apply (cut_iff _ _ _).mpr
    intro i hi
    rw [pe, eulerEven, coeff_expand, coeff_expand]
    rw [h (i/2) (mem_range.mpr (by omega))]
  rw [eq, evenProd, evenProd, map_prod, map_prod]
  symm
  refine prod_subset (range_mono hm) ?_
  intro j _ hsmall
  have big := mt mem_range.mpr hsmall
  have vanish : cut K ((X : PS) ^ (2*j+1+1)) = 0 := by
    rw [← map_zero (cut K)]
    apply (cut_iff _ _ _).mpr
    intro i hi
    rw [coeff_X_pow,ite_eq_right (by omega),map_zero]
  rw [map_sub,map_one,vanish,sub_zero]

end
end OmegaOdd

/- Watson's formula with both sides tested to arbitrary finite order. -/
namespace OmegaOdd
open PowerSeries Finset

private theorem ev_cancel (K : ℕ) : evenProd K * ev recip K = 1 := by
  unfold evenProd ev
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => recip_step (2*i+1)

private theorem mapped (K : ℕ) :
    cut K ws = cut K (∑ j ∈ range (K+1), wat (X : PS) recip j) * cut K (ev recip K) := by
  have hu (i : ℕ) : (1-(cut K (X : PS))^(i+1))*cut K (recip i) = 1 := by
    simpa only [map_mul,map_sub,map_one,map_pow] using congrArg (cut K) (recip_step i)
  have h := watson (cut K (X : PS)) (fun i => cut K (recip i)) hu K (cut_nil K)
  rw [cut_ws]
  simp only [wterm,wat,ker,ev,map_sum,map_mul,map_pow,map_prod,map_neg,map_one,map_add]
  exact h

private theorem watson_coeff (K : ℕ) :
    coeff K (eulerEven * ws) =
      ∑ j ∈ range (K+1), coeff K (wat (X : PS) recip j) := by
  have eq : cut K (eulerEven * ws) = cut K (∑ j ∈ range (K+1), wat (X : PS) recip j) := by
    rw [map_mul,cut_prod,mapped,mul_left_comm,← map_mul,ev_cancel,map_one,mul_one]
  rw [← map_sum]
  exact (cut_iff K _ _).mp eq K le_rfl

private theorem ker_coeff (j d : ℕ) :
    coeff d (ker (X : PS) recip j) =
      if d = 0 then 1 else if 2*j+1 ∣ d then 2 else 0 := by
  have eq : ker (X : PS) recip j = recip (2*j)+recip (2*j)-1 := by
    unfold ker
    linear_combination -(recip_step (2*j))
  rw [eq,map_sub,map_add,recip_coeff,coeff_one]
  by_cases hd : d = 0
  · subst d
    simp
  rw [ite_eq_right hd,sub_zero]
  split <;> decide

private theorem wat_coeff (j K : ℕ) :
    coeff K (wat (X : PS) recip j) =
      (-1 : ℤ)^j * (if 3*j^2+3*j+1 ≤ K then
        coeff (K-(3*j^2+3*j+1)) (ker (X : PS) recip j) else 0) := by
  have sign : (-1 : PS)^j = PowerSeries.C ((-1 : ℤ)^j) := by
    rw [map_pow,map_neg,map_one]
  rw [wat,sign,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

end OmegaOdd

open PowerSeries

private noncomputable def plusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 + X ^ (a + 2 * j))

private noncomputable def minusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - X ^ (a + 2 * j))

private noncomputable def invOne (f : PowerSeries ℤ) : PowerSeries ℤ :=
  invOfUnit f 1

private noncomputable def cTerm (N n : ℕ) : PowerSeries ℤ :=
  X ^ (2 * n + 1) * plusPoch (2 * n + 2) (N + 1) * invOne (minusPoch (2 * n + 1) (N + 1)) ^ 2

/-- Coefficient of the limiting two-color series, truncated at the requested degree. -/
noncomputable def cCoeff (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), coeff N (cTerm N n)

namespace TwoColorHalf
private abbrev PS := PowerSeries ℤ

private def Supported (p : ℕ) (f : PowerSeries ℤ) : Prop :=
  ∀ n, n % 2 ≠ p → coeff n f = 0

private lemma mulS {p q r : ℕ} {f g : PowerSeries ℤ}
    (hf : Supported p f) (hg : Supported q g) (hr : (p+q)%2 = r) :
    Supported r (f*g) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have h : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h₁ : x.1 % 2 = p
  · rw [hg _ (by omega),mul_zero]
  · rw [hf _ h₁,zero_mul]

private lemma plus_even (n k : ℕ) : Supported 0 (plusPoch (2*n+2) k) := by
  unfold plusPoch
  induction k with
  | zero =>
    intro i hi
    rw [Finset.range_zero,Finset.prod_empty,coeff_one,ite_eq_right (by omega)]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine mulS (q:=0) ih ?_ rfl
    intro i hi
    rw [map_add,coeff_one,coeff_X_pow,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]

private noncomputable def part (p : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun i => if i%2=p then coeff i f else 0

private lemma partS (p : ℕ) (f : PowerSeries ℤ) : Supported p (part p f) := by
  intro i hi
  rw [part,coeff_mk,ite_eq_right hi]

private lemma splitParts (f : PowerSeries ℤ) : f = part 0 f + part 1 f := by
  ext i
  rw [map_add,part,part,coeff_mk,coeff_mk]
  split_ifs <;> omega

end TwoColorHalf

namespace TwoColorHalf
open PowerSeries Finset

private def Quiet (f : PowerSeries ℤ) : Prop :=
  ∀ n, n % 2 = 1 → (2 : ℤ) ∣ coeff n f

private lemma Quiet.mul {f g : PowerSeries ℤ} (hf : Quiet f) (hg : Quiet g) : Quiet (f*g) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases e : x.1 % 2 = 1
  · exact dvd_mul_of_dvd_left (hf _ e) _
  · exact dvd_mul_of_dvd_right (hg _ (by omega)) _

private lemma quietSquare (f : PowerSeries ℤ) : Quiet (f^2) := by
  intro n hn
  have vanish (p : ℕ) : coeff n (part p f * part p f) = 0 :=
    mulS (r:=0) (partS p f) (partS p f) (by omega) n (by omega)
  refine ⟨coeff n (part 0 f * part 1 f),?_⟩
  have eq : f^2 = part 0 f * part 0 f + part 1 f * part 1 f +
      (part 0 f * part 1 f + part 0 f * part 1 f) := by
    conv_lhs => rw [splitParts f]
    ring
  rw [eq,map_add,map_add,map_add,vanish,vanish,zero_add,zero_add,two_mul]

private lemma quietEven {f : PowerSeries ℤ} (h : Supported 0 f) : Quiet f := by
  intro n hn
  rw [h _ (by omega)]
  exact dvd_zero _

private noncomputable def pref (N : ℕ) : PowerSeries ℤ :=
  plusPoch 2 (N+1) * invOne (minusPoch 1 (N+1)) ^ 2

private noncomputable def mockB (N : ℕ) (u : ℕ → PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ i ∈ range (N+1), X^(i*(i+1)) * plusPoch 2 i * (u i)^2

private lemma bQuiet (N : ℕ) (u : ℕ → PowerSeries ℤ) : Quiet (mockB N u) := by
  intro n hn
  rw [mockB,map_sum]
  apply Finset.dvd_sum
  intro i _
  have s : Supported 0 ((X : PowerSeries ℤ)^(i*(i+1))) := by
    intro j hj
    have h : i*(i+1)%2 = 0 := by
      rw [Nat.mul_mod, Nat.add_mod i 1 2]
      rcases Nat.mod_two_eq_zero_or_one i with t|t <;> rw [t]
    rw [coeff_X_pow,ite_eq_right (by omega)]
  exact ((quietEven s).mul (quietEven (plus_even 0 i))).mul (quietSquare (u i)) n hn

-- Formula (4.1) and the omega congruence are still required.
private theorem reduceFour (n : ℕ) (u : ℕ → PowerSeries ℤ) (w : ℤ)
    (formula : cCoeff (8*n+4) =
      2 * coeff (8*n+3) (pref (8*n+4) * mockB (8*n+4) u) - w)
    (hw : 4 ∣ w) : cCoeff (8*n+4) ≡ 0 [ZMOD 4] := by
  have hp : Quiet (pref (8*n+4)) :=
    (quietEven (plus_even 0 _)).mul (quietSquare _)
  have h := hp.mul (bQuiet (8*n+4) u) (8*n+3) (by omega)
  rw [Int.modEq_zero_iff_dvd,formula]
  omega

end TwoColorHalf

namespace TwoColorJacobi
open TwoColorHalf PowerSeries Finset Filter
open OmegaOdd (cut cut_iff cut_nil)

private noncomputable abbrev E : PS := pentagonalSeries ℤ

private theorem eulerCut (K : ℕ) :
    cut K E = ∏ j ∈ range (2*K), (1-(cut K X)^(j+1)) := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ i ∈ range (K+1),
      coeff i (∏ j ∈ range m, (1 - (X : PS) ^ (j+1))) = coeff i E := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ i)
  obtain ⟨m,hm,eq⟩ := ((eventually_ge_atTop (2*K)).and h).exists
  have he : cut K E = cut K (∏ j ∈ range m, (1 - (X : PS) ^ (j+1))) :=
    (cut_iff _ _ _).mpr fun i hi => (eq i (mem_range.mpr (by omega))).symm
  rw [he,map_prod]
  simp only [map_sub,map_one,map_pow]
  symm
  refine prod_subset (range_mono hm) ?_
  intro i _ hi
  have := mt mem_range.mpr hi
  rw [OmegaOdd.nil_ge _ (cut_nil K) (show K < i+1 by omega),sub_zero]

private theorem eulerUnit : E * invOne E = 1 := by
  apply mul_invOfUnit
  have h := eulerCut 0
  simp only [mul_zero,range_zero,prod_empty,← map_one (cut 0)] at h
  have hc := (cut_iff _ _ _).mp h 0 le_rfl
  simpa [coeff_zero_eq_constantCoeff] using hc

end TwoColorJacobi

namespace TwoColorRamanujan
open Finset
variable {R : Type*} [CommRing R] (x : R) (A : ℕ → R)

private def kernel (k : ℕ) (t : R) : R :=
  ∏ i ∈ range k, ((x^2)^i + t)

private def row (N k : ℕ) : R :=
  ∑ n ∈ range N, A n * (x^2)^n * kernel x k ((x^2)^n)

private lemma shift (k : ℕ) (t : R) :
    kernel x (k+1) (x^2*t) = (1+x^2*t) * (x^2)^k * kernel x k t := by
  unfold kernel
  rw [prod_range_succ',pow_zero]
  have h : ∀ i : ℕ, (x^2)^(i+1)+x^2*t = x^2*((x^2)^i+t) := by
    intro i
    rw [pow_succ]
    ring
  simp_rw [h]
  rw [prod_mul_distrib,prod_const,card_range]
  ring

private def boundary (n k : ℕ) := A n * kernel x (k+1) ((x^2)^n)

variable (h : ∀ n, A (n+1) * (1+x^2*(x^2)^n) = A n * (1-x*(x^2)^n)^2)
include h

private theorem localStep (n k : ℕ) :
    (1+x*(x^2)^k)^2 * (A n * (x^2)^n * kernel x k ((x^2)^n)) =
    (x^2)^(k+1) * (A n * (x^2)^n * kernel x (k+1) ((x^2)^n)) +
    (boundary x A n k - boundary x A (n+1) k) := by
  unfold boundary
  rw [pow_succ' (x^2) n,shift,← mul_assoc (A (n+1)) _ _,
    ← mul_assoc (A (n+1)) _ _,h, pow_succ (x^2) k]
  have e : kernel x (k+1) ((x^2)^n) =
      kernel x k ((x^2)^n) * ((x^2)^k + (x^2)^n) := prod_range_succ _ _
  rw [e]
  ring

private theorem rowStep (N k : ℕ) :
    (1+x*(x^2)^k)^2 * row x A N k =
    (x^2)^(k+1) * row x A N (k+1) +
    (boundary x A 0 k - boundary x A N k) := by
  unfold row
  rw [mul_sum,mul_sum]
  simp_rw [localStep x A h _ k]
  rw [sum_add_distrib,sum_range_sub']

omit h in
private lemma atZero (k : ℕ) : boundary x A 0 k =
    2 * A 0 * ∏ j ∈ range k, (1+(x^2)^(j+1)) := by
  rw [boundary,kernel,pow_zero,prod_range_succ',pow_zero]
  simp_rw [add_comm ((x^2)^(_+1)) (1:R)]
  ring

omit h in
private lemma atEnd {N : ℕ} (hx : (x^2)^N = 0) (ha : A N = 1) (k : ℕ) :
    boundary x A N k = x^(k*(k+1)) := by
  unfold boundary kernel
  rw [hx,ha,one_mul]
  simp only [add_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,ih,← pow_mul,← pow_add]
    congr 1
    ring

private def weight (v : ℕ → R) (k : ℕ) := x^(k*(k+1)) * v k ^ 2

private theorem transform {N : ℕ} (hx : (x^2)^N = 0) (ha : A N = 1)
    (v : ℕ → R) (v0 : v 0 = 1) (hv : ∀ k, (1+x*(x^2)^k)*v (k+1) = v k) :
    row x A N 0 = ∑ k ∈ range N,
      x^(k*(k+1)) * v (k+1)^2 *
      (2 * A 0 * (∏ j ∈ range k, (1+(x^2)^(j+1))) - x^(k*(k+1))) := by
  let F := fun k => weight x v k * row x A N k
  have step (k : ℕ) : F k - F (k+1) =
      x^(k*(k+1)) * v (k+1)^2 *
      (2 * A 0 * (∏ j ∈ range k, (1+(x^2)^(j+1))) - x^(k*(k+1))) := by
    have eq := rowStep x A h N k
    rw [atZero,atEnd x A hx ha] at eq
    unfold F weight
    rw [← hv k, show (k+1)*(k+1+1)=k*(k+1)+2*(k+1) by ring,
        pow_add x (k*(k+1)),pow_mul x 2]

    calc
      _ = x^(k*(k+1))*v (k+1)^2 * ((1+x*(x^2)^k)^2 * row x A N k) -
          x^(k*(k+1))*(x^2)^(k+1)*v (k+1)^2 * row x A N (k+1) := by ring
      _ = _ := by rw [eq]; ring
  have hz : x^(N*(N+1)) = 0 := by
    by_cases z : N = 0
    · subst N; simpa using hx
    have le : 2*N ≤ N*(N+1) := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    rw [hd,pow_add,pow_mul,hx,zero_mul]
  simp_rw [← step]
  rw [sum_range_sub']
  simp [F,weight,hz,v0]

end TwoColorRamanujan

namespace TwoColorRamanujan
open TwoColorHalf PowerSeries Finset
open OmegaOdd (cut cut_nil nil_ge cut_iff)

private noncomputable def tailA (N n : ℕ) : PS :=
  plusPoch (2*n+2) (N+1) * invOne (minusPoch (2*n+1) (N+1))^2

private noncomputable def posInv (k : ℕ) : PS := invOne (plusPoch 1 k)

private lemma invMinus (n k : ℕ) :
    minusPoch (2*n+1) k * invOne (minusPoch (2*n+1) k) = 1 := by
  apply mul_invOfUnit
  simp [minusPoch,map_prod]

private lemma invPlus (k : ℕ) : plusPoch 1 k * posInv k = 1 := by
  apply mul_invOfUnit
  simp [plusPoch,map_prod]

private lemma posZero : posInv 0 = 1 := by simpa [plusPoch] using invPlus 0

private lemma posStep (k : ℕ) :
    (1+X*(X^2)^k) * posInv (k+1) = posInv k := by
  have a : plusPoch 1 k * ((1+X*(X^2)^k) * posInv (k+1)) = 1 := by
    rw [← mul_assoc,← pow_mul,← pow_succ',show 2*k+1 = 1+2*k by omega]
    simpa only [plusPoch,prod_range_succ] using invPlus (k+1)
  calc
    _ = (posInv k * plusPoch 1 k) * ((1+X*(X^2)^k)*posInv (k+1)) := by
      rw [mul_comm (posInv k),invPlus,one_mul]
    _ = _ := by rw [mul_assoc,a,mul_one]

private lemma shiftProd (N a : ℕ) (f : PS → PS)
    (hm : ∀ p, cut N p = 0 → cut N (f p) = 1) :
    cut N (∏ j ∈ range (N+1), f (X^(a+2*j))) =
    cut N (f (X^a)) * cut N (∏ j ∈ range (N+1), f (X^(a+2+2*j))) := by
  rw [prod_range_succ',prod_range_succ (fun j => f (X^(a+2+2*j))) N,
    map_mul,map_mul,hm (X^(a+2+2*N)) (by rw [map_pow]; exact nil_ge _ (cut_nil N) (by omega)),
    mul_one,mul_zero,add_zero]
  rw [mul_comm _ (cut N (f (X^a)))]
  congr 2
  apply prod_congr rfl
  intro j _
  rw [show a+2*(j+1) = a+2+2*j by omega]

private lemma tailStep (N n : ℕ) :
    cut N (tailA N (n+1)) * (1+(cut N X)^2*((cut N X)^2)^n) =
    cut N (tailA N n) * (1-(cut N X)*((cut N X)^2)^n)^2 := by
  let x := cut N (X : PS)
  have hp : cut N (plusPoch (2*n+2) (N+1)) =
      (1+x^2*(x^2)^n) * cut N (plusPoch (2*(n+1)+2) (N+1)) := by
    have t := shiftProd N (2*n+2) (fun p => 1+p) (by intro p h; simp [h])
    rw [map_add,map_one,map_pow] at t
    rw [← pow_mul,← pow_add,show 2+2*n=2*n+2 by omega,show 2*(n+1)+2=2*n+2+2 by omega]
    exact t
  let d := fun j => cut N (minusPoch (2*j+1) (N+1))
  let v := fun j => cut N (invOne (minusPoch (2*j+1) (N+1)))
  have hv (j : ℕ) : d j * v j = 1 := by
    unfold d v
    rw [← map_mul, invMinus,map_one]
  have hd : d n = (1-x*(x^2)^n) * d (n+1) := by
    have t := shiftProd N (2*n+1) (fun p => 1-p) (by intro p h; simp [h])
    rw [map_sub,map_one,map_pow] at t
    unfold d
    rw [← pow_mul,← pow_succ',show 2*(n+1)+1=2*n+1+2 by omega]
    exact t
  have hi : v (n+1) = v n * (1-x*(x^2)^n) := by
    calc
      _ = v (n+1) * (d n * v n) := by rw [hv,mul_one]
      _ = v n * (1-x*(x^2)^n) * (d (n+1) * v (n+1)) := by rw [hd]; ring
      _ = _ := by rw [hv,mul_one]
  rw [tailA,tailA,map_mul,map_mul,map_pow,map_pow,hp]
  change _ * (v (n+1))^2 * (1+x^2*(x^2)^n) = _ * (v n)^2 * (1-x*(x^2)^n)^2
  rw [hi]
  ring

private lemma endProd (N a : ℕ) (ha : N < a) (f : PS → PS)
    (hm : ∀ p, cut N p = 0 → cut N (f p) = 1) :
    cut N (∏ j ∈ range (N+1), f (X^(a+2*j))) = 1 := by
  rw [map_prod]
  apply prod_eq_one
  intro i _
  apply hm
  rw [map_pow]
  exact nil_ge _ (cut_nil N) (by omega)

private lemma tailEnd (N : ℕ) : cut N (tailA N (N+1)) = 1 := by
  have hp : cut N (plusPoch (2*(N+1)+2) (N+1)) = 1 :=
    endProd N _ (by omega) (fun p => 1+p) (by intro p h; simp [h])
  have hm : cut N (minusPoch (2*(N+1)+1) (N+1)) = 1 :=
    endProd N _ (by omega) (fun p => 1-p) (by intro p h; simp [h])
  have hi := congrArg (cut N) (invMinus (N+1) (N+1))
  rw [map_mul,hm,one_mul,map_one] at hi
  rw [tailA,map_mul,map_pow,hp,hi,one_pow,one_mul]

end TwoColorRamanujan

namespace TwoColorRamanujan
open TwoColorHalf PowerSeries Finset
open OmegaOdd (cut cut_nil nil_ge cut_iff)

private noncomputable def u (k : ℕ) : PS := posInv (k+1)

private noncomputable def negOmega (N : ℕ) : PS :=
  ∑ k ∈ range (N+1), X^(2*k*(k+1)) * u k ^ 2

private lemma splitSum (N : ℕ) :
    (∑ k ∈ range (N+1),
      (X:PS)^(k*(k+1)) * posInv (k+1)^2 *
      (2 * tailA N 0 * (∏ j ∈ range k, (1+(X^2)^(j+1))) - X^(k*(k+1)))) =
    2 * pref N * mockB N u - negOmega N := by
  rw [mockB,negOmega,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have ep : (∏ j ∈ range k, (1+((X:PS)^2)^(j+1))) = plusPoch 2 k := by
    apply prod_congr rfl
    intro i _
    rw [← pow_mul,show 2*(i+1)=2+2*i by omega]
  rw [ep,show 2*k*(k+1) = k*(k+1)+k*(k+1) by ring,pow_add X (k*(k+1))]
  change _ * _ * (2 * pref N * _ - _) = _
  unfold u
  ring

private lemma cutFormula (N : ℕ) :
    cut N (∑ n ∈ range (N+1), cTerm N n) =
      cut N (X * (2 * pref N * mockB N u - negOmega N)) := by
  let x := cut N (X:PS)
  let A := fun n => cut N (tailA N n)
  let v := fun k => cut N (posInv k)
  have hx : (x^2)^(N+1) = 0 := by
    rw [← pow_mul]
    exact nil_ge _ (cut_nil N) (by omega)
  have hv (k : ℕ) : (1+x*(x^2)^k)*v (k+1) = v k := by
    simpa only [x,v,map_mul,map_add,map_one,map_pow] using congrArg (cut N) (posStep k)
  have v0 : v 0 = 1 := by simp [v,posZero]
  have t := transform x A (tailStep N) hx (tailEnd N) v v0 hv
  have l : cut N (∑ n ∈ range (N+1), cTerm N n) = x * row x A (N+1) 0 := by
    rw [map_sum,row,mul_sum]
    apply sum_congr rfl
    intro n _
    have e : cTerm N n = X * (tailA N n * (X^2)^n) := by
      unfold cTerm tailA
      rw [← pow_mul,pow_succ]
      ring
    rw [e,map_mul,map_mul,map_pow,map_pow]
    simp [kernel,A,x]
  rw [l,t,← splitSum,map_mul]
  simp only [x,A,v,map_sum,map_mul,map_sub,map_ofNat,map_add,map_pow,map_prod,map_one]

private theorem formula (m : ℕ) :
    cCoeff (m+1) = 2 * coeff m (pref (m+1) * mockB (m+1) u) -
      coeff m (negOmega (m+1)) := by
  have t := (cut_iff _ _ _).mp (cutFormula (m+1)) (m+1) le_rfl
  rw [map_sum,show (X:PS) = X^1 from (pow_one _).symm,coeff_X_pow_mul,
    mul_assoc,two_mul,map_sub,map_add,← two_mul] at t
  exact t

end TwoColorRamanujan

namespace TwoColorRamanujan
open TwoColorHalf PowerSeries Finset
open OmegaOdd (ws wterm recip recip_step)

private lemma recipSign (i : ℕ) :
    (1 + (X:PS)^(1+2*i)) * rescale (-1:ℤ) (recip (2*i)) = 1 := by
  have h := congrArg (rescale (-1:ℤ)) (recip_step (2*i))
  rw [map_mul,map_sub,map_one,map_pow,rescale_neg_one_X,
    show 2*i+1=1+2*i by omega,pow_add,pow_one,pow_mul,neg_sq,neg_mul,
    sub_neg_eq_add,← pow_mul,← pow_succ',Nat.add_comm (2*i)] at h
  exact h

private lemma invSign (k : ℕ) :
    rescale (-1:ℤ) (∏ j ∈ range (k+1), recip (2*j)) = u k := by
  rw [map_prod]
  have h : plusPoch 1 (k+1) * (∏ j ∈ range (k+1), rescale (-1:ℤ) (recip (2*j))) = 1 := by
    unfold plusPoch
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ => recipSign j
  rw [← one_mul (∏ j ∈ range (k+1), rescale (-1:ℤ) (recip (2*j))),
    ← invPlus (k+1), mul_comm (plusPoch _ _), mul_assoc,h,mul_one]
  rfl

private lemma signedTerm (k : ℕ) :
    rescale (-1:ℤ) (wterm k) = -(X * (X^(2*k*(k+1))*u k^2)) := by
  rw [wterm,map_mul,map_pow,map_pow,rescale_neg_one_X,invSign,pow_succ',
    mul_assoc 2 k (k+1),pow_mul,neg_sq,← pow_mul,neg_mul,neg_mul,mul_assoc]

private lemma signedCoeff (m : ℕ) :
    (-1:ℤ)^(m+1) * coeff (m+1) ws = -coeff m (negOmega (m+1)) := by
  rw [ws,coeff_mk,mul_sum,negOmega,map_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [← coeff_rescale,signedTerm,map_neg,← coeff_X_pow_mul _ 1 m,pow_one]

private theorem fourFormula (n : ℕ) : cCoeff (8*n+4) =
      2 * coeff (8*n+3) (pref (8*n+4) * mockB (8*n+4) u) + coeff (8*n+4) ws := by
  have h := signedCoeff (8*n+3)
  have hp : (-1:ℤ)^(8*n+3+1) = 1 := by
    rw [show 8*n+3+1=2*(4*n+2) by omega,pow_mul]
    simp
  rw [hp,one_mul] at h
  rw [formula (8*n+3),sub_eq_add_neg,← h]

end TwoColorRamanujan

namespace TwoColorParity
open PowerSeries Finset
open TwoColorHalf (PS)
open OmegaOdd (ws wat ker recip eulerEven watson_coeff wat_coeff ker_coeff)
open TwoColorJacobi (E eulerUnit)
open TwoColorRamanujan (fourFormula u)

private def EvenDiv (f : PS) : Prop :=
  ∀ n : ℕ, n % 2 = 0 → (2 : ℤ) ∣ coeff n f

private lemma watEven (j n : ℕ) (h : n%2=0) : (2 : ℤ) ∣ coeff n (wat (X:PS) recip j) := by
  have hc : (3*j^2+3*j+1)%2 = 1 := by
    have e : j^2%2 = j%2 := by
      rw [sq,Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one j with t|t <;> rw [t]
    rw [Nat.add_mod _ 1, Nat.add_mod (3*j^2),Nat.mul_mod 3 (j^2),Nat.mul_mod 3 j,e]
    rcases Nat.mod_two_eq_zero_or_one j with t|t <;> rw [t]
  rw [wat_coeff, ker_coeff]
  apply dvd_mul_of_dvd_right
  split_ifs <;> omega

private theorem baseEven : EvenDiv (eulerEven * ws) := by
  intro n hn
  rw [watson_coeff]
  exact Finset.dvd_sum fun j _ => watEven j n hn

private noncomputable abbrev ex2 := expand (R:=ℤ) 2 (by decide)

private lemma evenMul (f g : PS) (h : EvenDiv f) : EvenDiv (ex2 g * f) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases e : 2 ∣ x.1
  · exact dvd_mul_of_dvd_right (h _ (by omega)) _
  · rw [coeff_expand_of_not_dvd 2 (by decide) g e,zero_mul]
    exact dvd_zero _

private lemma fourth (f : PS) (i : ℕ) (hi : ¬ 8 ∣ i) : (2:ℤ) ∣ coeff i (ex2 (f^4)) := by
  by_cases he : 2 ∣ i
  · obtain ⟨j,rfl⟩ := he
    rw [ex2,coeff_expand_mul]
    let φ := Int.castRingHom (ZMod 2)
    have sqr (g : PowerSeries (ZMod 2)) : g^2 = expand 2 (by decide) g := by
      simpa only [ZMod.card] using (FiniteField.PowerSeries.expand_card g).symm
    have hz : coeff j (PowerSeries.map φ (f^4)) = 0 := by
      rw [map_pow,show 4=2*2 from rfl,pow_mul,sqr,sqr]
      by_cases h : 2 ∣ j
      · obtain ⟨k,rfl⟩ := h
        rw [coeff_expand_mul,coeff_expand_of_not_dvd 2 (by decide) _ (by omega)]
      · rw [coeff_expand_of_not_dvd 2 (by decide) _ h]
    rw [coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  · rw [coeff_expand_of_not_dvd 2 (by decide) _ he]
    exact dvd_zero _

private def Good (f : PS) : Prop := ∀ n : ℕ, (4 : ℤ) ∣ coeff (8*n+4) f

private lemma goodMul (f g : PS) (h : EvenDiv f) (p : Good f) : Good (ex2 (g^4) * f) := by
  intro n
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases e : 8 ∣ x.1
  · have eq : x.2 = 8*(x.2/8)+4 := by omega
    exact dvd_mul_of_dvd_right (by rw [eq]; exact p _) _
  by_cases b : 2 ∣ x.1
  · exact mul_dvd_mul (fourth g _ e) (h _ (by omega))
  rw [coeff_expand_of_not_dvd 2 (by decide) _ b,zero_mul]
  exact dvd_zero _

private theorem criterion (h : Good (eulerEven^3 * (eulerEven * ws))) : ∀ n : ℕ, cCoeff (8 * n + 4) ≡ 0 [ZMOD 4] := by
  have b : EvenDiv (eulerEven^3 * (eulerEven * ws)) := by
    have v := evenMul _ (E^3) baseEven
    rw [map_pow] at v
    exact v
  have z := goodMul _ (invOne E) b h
  change Good (ex2 (invOne E^4) * (ex2 E^3 * (ex2 E * ws))) at z
  rw [← mul_assoc (ex2 E^3),← pow_succ,← mul_assoc,map_pow,← mul_pow,
    ← map_mul,mul_comm (invOne E),eulerUnit,map_one,one_pow,one_mul] at z
  intro n
  apply TwoColorHalf.reduceFour n u (-coeff (8*n+4) ws)
  · rw [sub_neg_eq_add]; exact fourFormula n
  · exact dvd_neg.mpr (z n)

end TwoColorParity

namespace TwoColorGauss
open OmegaOdd Finset
variable {R : Type*} [CommRing R] (x : R) (u : ℕ → R)

private def term (a k : ℕ) : R := x^(k*(k+1)+2*a*k) * ev u k

variable (hu : ∀ i, (1-x^(i+1))*u i = 1)
include hu

private lemma step (a k : ℕ) :
    term x u a (k+1) - term x u (a+1) (k+1) =
      x^(2*a+2) * term x u (a+1) k := by
  unfold term
  rw [show (k+1)*(k+1+1)+2*(a+1)*(k+1) = ((k+1)*(k+1+1)+2*a*(k+1))+2*(k+1) by ring,
    pow_add x _ (2*(k+1)), mul_assoc (x^_) (x^_) _, ← mul_sub,
    show ev u (k+1) - x^(2*(k+1))*ev u (k+1) = ev u k by
      simpa only [sub_mul,one_mul] using ev_step x u hu k]
  rw [← mul_assoc,← pow_add,show (k+1)*(k+1+1)+2*a*(k+1)=2*a+2+(k*(k+1)+2*(a+1)*k) by ring]

private lemma row {K : ℕ} (hx : x^(K+1)=0) (a : ℕ) :
    ∑ k ∈ range (K+1), term x u a k =
      (1+x^(2*a+2)) * ∑ k ∈ range (K+1), term x u (a+1) k := by
  rw [add_mul,one_mul,← sub_eq_iff_eq_add',← sum_sub_distrib,
    sum_range_succ' (fun k => term x u a k - term x u (a+1) k)]
  simp_rw [step x u hu a]
  have hi : K < 2*a+2+(K*(K+1)+2*(a+1)*K) := by
    have h := Nat.le_mul_of_pos_left K (show 0 < 2*(a+1) by omega)
    omega
  have z : x^(2*a+2)*term x u (a+1) K = 0 := by
    rw [term,← mul_assoc,← pow_add,nil_ge x hx hi,zero_mul]
  rw [sum_range_succ (fun k => term x u (a+1) k),mul_add,z,add_zero,mul_sum]
  simp [term]

private theorem euler {K : ℕ} (hx : x^(K+1)=0) :
    ∑ k ∈ range (K+1), x^(k*(k+1))*ev u k =
      ∏ j ∈ range K, (1+x^(2*j+2)) := by
  have aux (a : ℕ) :
      ∑ k ∈ range (K+1), term x u 0 k =
      (∏ j ∈ range a, (1+x^(2*j+2))) * ∑ k ∈ range (K+1), term x u a k := by
    induction a with
    | zero => simp
    | succ a ih => rw [ih,row x u hu hx a,prod_range_succ,mul_assoc]
  have last : ∑ k ∈ range (K+1), term x u K k = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [term,ev]
    intro j _ hj
    have hi : K < j*(j+1)+2*K*j := by
      have := Nat.le_mul_of_pos_right (2*K) (show 0 < j by omega)
      have : 0 < j*(j+1) := Nat.mul_pos (by omega) (by omega)
      omega
    rw [term,nil_ge x hx hi,zero_mul]
  simpa [last,show ∀ k, term x u 0 k = x^(k*(k+1))*ev u k by intro k; simp [term]] using aux K

end TwoColorGauss

namespace TwoColorGauss
open OmegaOdd Finset
variable {R : Type*} [CommRing R]

private lemma triangle (f g : ℕ → R) (h0 : g 0 = f 0) (h : ∀ i, g (i+1) = f (i+1)+f i)
    (K : ℕ) : (∑ i ∈ range (K+1), f i)^2 =
      ∑ n ∈ range (K+1), ∑ j ∈ range (n+1), g (n-j)*f n := by
  have s (n : ℕ) : ∑ i ∈ range (n+1), g i =
      (∑ i ∈ range (n+1), f i) + ∑ i ∈ range n, f i := by
    rw [sum_range_succ' g,sum_range_succ' f,h0]
    simp_rw [h]
    rw [sum_add_distrib]
    ring
  induction K with
  | zero => simp [h0,sq]
  | succ K ih =>
    have ref := sum_range_reflect g (K+1+1)
    rw [Nat.add_sub_cancel] at ref
    rw [sum_range_succ f,sum_range_succ (fun n => ∑ j ∈ range (n+1), g (n-j)*f n),
      ← sum_mul,ref,s,sum_range_succ f (K+1),← ih]
    ring

variable (x : R) (u : ℕ → R)

private theorem gauss (hu : ∀ i, (1-x^(i+1))*u i = 1) {K : ℕ} (hx : x^(K+1)=0) :
    (∏ j ∈ range K, (1+x^(2*j+2)))^2 =
    (∑ i ∈ range (K+1), x^(i*(i+1))) * ev u K := by
  let f := fun i => x^(i*(i+1))*ev u i
  let g := fun i => x^(i*i-i)*ev u i
  have sub (k : ℕ) : k ≤ k*k := Nat.le_mul_self k
  have step (i : ℕ) : g (i+1) = f (i+1)+f i := by
    unfold f g
    rw [show (i+1)*(i+1)-(i+1) = i*(i+1) by rw [Nat.add_mul,one_mul,Nat.add_sub_cancel],
      show (i+1)*(i+1+1)=i*(i+1)+2*(i+1) by ring,pow_add,← ev_step x u hu i]
    ring
  have diag (a k : ℕ) : g k * f (k+a) = x^(a*(a+1)) * rect x u a k := by
    unfold g f rect
    have e : x^(k*k-k) * x^((k+a)*(k+a+1)) = x^(a*(a+1))*x^(2*k*(k+a)) := by
      rw [← pow_add,← pow_add]
      congr 1
      apply Nat.add_right_cancel (m:=k)
      rw [add_right_comm, Nat.sub_add_cancel (sub k)]
      ring
    linear_combination (ev u k * ev u (k+a)) * e
  have main (a : ℕ) (ha : a ≤ K) :
      ∑ k ∈ range (K-a+1), g k * f (k+a) = x^(a*(a+1)) * ev u K := by
    rw [← durfee x u hu hx a,mul_sum]
    simp_rw [diag]
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ hi
    have b := mt mem_range.mpr hi
    have le : K < (i+a)*(i+a+1) := by
      have : i+a ≤ (i+a)*(i+a+1) := Nat.le_mul_of_pos_right (i+a) (Nat.succ_pos (i+a))
      omega
    rw [← diag]
    unfold f
    rw [nil_ge x hx le,zero_mul,mul_zero]
  rw [← euler x u hu hx]
  change (∑ i ∈ range (K+1), f i)^2 = _
  rw [triangle f g (by simp [g,f]) step,sum_mul]
  refine Eq.trans ?_ ((OmegaOdd.collect (fun j k => g k * f (k+j)) K).trans ?_)
  · refine sum_congr rfl fun n _ => sum_congr rfl fun j hj => ?_
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
  · exact sum_congr rfl fun a ha => main a (Nat.le_of_lt_succ (mem_range.mp ha))

end TwoColorGauss

namespace TwoColorGauss
open PowerSeries Finset
open OmegaOdd (cut cut_iff cut_nil recip recip_step ev eulerEven evenProd cut_prod)
open TwoColorHalf (PS)

private noncomputable def tri (K : ℕ) : PS :=
  ∑ i ∈ range (K+1), X^(i*(i+1))

private noncomputable def positive (K : ℕ) : PS :=
  ∏ j ∈ range K, (1+X^(2*j+2))

private lemma gaussCut (K : ℕ) :
    cut K (tri K) = cut K ((positive K)^2 * evenProd K) := by
  let x := cut K (X:PS)
  let u := fun i => cut K (recip i)
  have hu (i : ℕ) : (1-x^(i+1))*u i = 1 := by
    simpa only [x,u,map_mul,map_sub,map_one,map_pow] using congrArg (cut K) (recip_step i)
  have inv : ev u K * cut K (evenProd K) = 1 := by
    rw [ev,evenProd,map_prod,← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rw [map_sub,map_one,map_pow,mul_comm]
    exact hu (2*i+1)
  have hp : cut K (positive K)^2 = cut K (tri K) * ev u K := by
    simp only [positive,tri,map_prod,map_sum,map_pow,map_add,map_one]
    exact gauss x u hu (cut_nil K)
  rw [map_mul,map_pow,hp,mul_assoc,inv,mul_one]

private noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 4))

private lemma sign (a : PowerSeries (ZMod 4)) : (1+a)^2 = (1-a)^2 := by
  have h : (4:PowerSeries (ZMod 4)) = 0 := by
    have t := congrArg (C (R:=ZMod 4)) (show (4:ZMod 4) = 0 by decide)
    rw [map_ofNat,map_zero] at t
    exact t
  linear_combination a * h

private lemma posRed (K : ℕ) : red ((positive K)^2) = red ((evenProd K)^2) := by
  simp only [map_pow,positive,evenProd,map_prod,map_add,map_sub,map_one,← prod_pow]
  apply prod_congr rfl
  intro i _
  exact sign _

private theorem gaussCoeff (K : ℕ) (f : PS) :
    (4:ℤ) ∣ coeff K (eulerEven^3 * f) ↔ (4:ℤ) ∣ coeff K (tri K * f) := by
  have a : cut K (tri K * f) = cut K ((positive K)^2 * evenProd K * f) := by
    rw [map_mul,gaussCut,← map_mul]
  have b : cut K (eulerEven^3 * f) = cut K (evenProd K ^ 2 * evenProd K * f) := by
    rw [map_mul,map_pow,cut_prod,pow_succ _ 2,← map_pow,← map_mul,← map_mul]
  rw [(cut_iff _ _ _).mp a K le_rfl,(cut_iff _ _ _).mp b K le_rfl]
  have eq : red (positive K ^ 2 * evenProd K * f) = red (evenProd K ^ 2 * evenProd K * f) := by
    rw [map_mul,map_mul,posRed,← map_mul,← map_mul]
  have hc := congrArg (coeff K) eq
  simp only [red,coeff_map,Int.coe_castRingHom] at hc
  have dv (z : ℤ) : (4:ℤ) ∣ z ↔ (z : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 4).symm
  rw [dv,dv,hc]

end TwoColorGauss

namespace TwoColorCount
open PowerSeries Finset
open OmegaOdd (eulerEven ws watson_coeff wat_coeff ker_coeff)
open TwoColorGauss (tri gaussCoeff)
open TwoColorHalf (PS)

private def offset (i j : ℕ) := i*(i+1) + (3*j^2+3*j+1)

private def hit (K i j : ℕ) : ℤ :=
  if offset i j < K ∧ 2*j+1 ∣ K - offset i j then 1 else 0

private def tally (K : ℕ) : ℤ :=
  ∑ i ∈ range (K+1), ∑ j ∈ range (K+1), hit K i j

private lemma oddOffset (i j : ℕ) : offset i j % 2 = 1 := by
  have p (k : ℕ) : k*(k+1)%2 = 0 := by
    rw [Nat.mul_mod,Nat.add_mod k 1]
    rcases Nat.mod_two_eq_zero_or_one k with h|h <;> rw [h]
  rw [offset,show 3*j^2+3*j+1 = 3*(j*(j+1))+1 by ring,Nat.add_mod,p,
    Nat.add_mod (3*_),Nat.mul_mod 3,p]

private lemma entry (K i j : ℕ) (hk : K%2=0) (hi : i*(i+1) ≤ K) :
    coeff (K-i*(i+1)) (OmegaOdd.wat (X:PS) OmegaOdd.recip j) =
      2 * (-1:ℤ)^j * hit K i j := by
  have h := oddOffset i j
  unfold hit
  unfold offset at *
  rw [wat_coeff,ker_coeff,Nat.sub_sub]
  split_ifs <;> omega

private lemma row (K i : ℕ) (hk : K%2=0) :
    coeff K ((X:PS)^(i*(i+1)) * (eulerEven * ws)) =
      ∑ j ∈ range (K+1), 2 * (-1:ℤ)^j * hit K i j := by
  rw [coeff_X_pow_mul']
  split
  next h =>
    rw [watson_coeff]
    apply Eq.trans (b := ∑ j ∈ range (K-i*(i+1)+1), 2 * (-1:ℤ)^j * hit K i j)
    · exact sum_congr rfl fun j _ => entry K i j hk h
    refine sum_subset (range_mono (by omega)) ?_
    intro j _ hj
    have := mt mem_range.mpr hj
    have : j ≤ 3*j := by omega
    rw [hit,ite_eq_right (by unfold offset; omega),mul_zero]
  next h =>
    symm
    apply sum_eq_zero
    intro j _
    rw [hit,ite_eq_right (by unfold offset; omega),mul_zero]

private theorem countMod (K : ℕ) (hk : K%2=0) :
    coeff K (tri K * (eulerEven * ws)) ≡ 2 * tally K [ZMOD 4] := by
  rw [tri,sum_mul,map_sum,tally,mul_sum]
  apply Int.modEq_iff_dvd.mpr
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [row K i hk,mul_sum,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  rcases Nat.even_or_odd j with h|h
  · rw [h.neg_one_pow]; decide
  · rw [h.neg_one_pow]; decide

private theorem fromTally (h : ∀ n, (2:ℤ) ∣ tally (8*n+4)) : ∀ n : ℕ, cCoeff (8 * n + 4) ≡ 0 [ZMOD 4] := by
  apply TwoColorParity.criterion
  intro n
  apply (gaussCoeff _ _).mpr
  have e := Int.modEq_iff_dvd.mp (countMod (8*n+4) (by omega))
  have d := h n
  omega

private lemma hitIff (n i j : ℕ) :
    hit (8*n+4) i j = 1 ↔ ∃ k : ℕ,
      3*(2*j+1)^2+(2*i+1)^2+4*(2*j+1)*(2*k+1)=16*(2*n+1) := by
  have h := oddOffset i j
  have eq (k : ℕ) :
      3*(2*j+1)^2+(2*i+1)^2+4*(2*j+1)*(2*k+1) =
      4*(offset i j+(2*j+1)*(2*k+1)) := by unfold offset; ring
  simp only [hit,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · rintro ⟨hlt,t,ht⟩
    have he : t%2=1 := by
      have hh : (2*j+1)*t%2 = t%2 := by
        rw [show (2*j+1)*t=t+2*(j*t) by ring,Nat.add_mul_mod_self_left]
      omega
    exact ⟨t/2, by rw [eq, show 2*(t/2)+1=t by omega]; omega⟩
  · rintro ⟨k,hk⟩
    rw [eq] at hk
    have hp : 0 < (2*j+1)*(2*k+1) := by positivity
    exact ⟨by omega,2*k+1,by omega⟩

end TwoColorCount

namespace TwoColorCount

private abbrev Triple := ℤ × ℤ × ℤ

private def Valid (n : ℕ) (p : Triple) : Prop :=
  let (a,d,b) := p
  0 < a ∧ a%2=1 ∧ d%2=1 ∧ b%2=1 ∧ a < d+b ∧ a*d+b^2=4*(2*(n:ℤ)+1)

private def flip (p : Triple) : Triple :=
  let (a,d,b) := p
  if d < 0 then (-d,-a,b)
  else if a < d-b then (a,d,-b)
  else (d,a,b)

private lemma oddSq8 (a : ℤ) (h : a%2=1) : a^2%8=1 := by
  rw [sq,Int.mul_emod]
  have v : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases v with e|e|e|e <;> rw [e] <;> decide

private lemma pairing (n : ℕ) (p : Triple) (h : Valid n p) :
    Valid n (flip p) ∧ flip (flip p) = p ∧ flip p ≠ p := by
  rcases p with ⟨a,d,b⟩
  obtain ⟨pa,oa,od,ob,hl,eq⟩ := h
  have ba := oddSq8 a oa
  have bb := oddSq8 b ob
  by_cases hd : d < 0
  · have ne : a ≠ -d := by
      intro bad
      have t : b^2-a^2 = 4*(2*(n:ℤ)+1) := by rw [← eq]; rw [bad]; ring
      omega
    have e : flip (a,d,b) = (-d,-a,b) := by simp [flip,hd]
    rw [e]
    refine ⟨?_,?_,?_⟩
    · unfold Valid
      dsimp
      exact ⟨by omega,by omega,by omega,ob,by omega,by rw [neg_mul_neg,mul_comm d]; exact eq⟩
    · simp [flip,pa]
    · intro he
      exact ne (congrArg Prod.fst he.symm)
  by_cases hs : a < d-b
  · have e : flip (a,d,b) = (a,d,-b) := by simp [flip,hd,hs]
    rw [e]
    refine ⟨?_,?_,?_⟩
    · exact ⟨pa,oa,od,by omega,by omega,by rw [neg_sq]; exact eq⟩
    · simp [flip,hd,hl]
    · intro he
      have : -b=b := congrArg (fun z : Triple => z.2.2) he
      omega
  have ne : a ≠ d := by
    intro bad
    rw [← bad,← sq] at eq
    omega
  have e : flip (a,d,b) = (d,a,b) := by simp [flip,hd,hs]
  rw [e]
  refine ⟨?_,?_,?_⟩
  · exact ⟨by omega,od,oa,ob,by omega,by rw [mul_comm d]; exact eq⟩
  · simp [flip,show ¬a<0 by omega,show ¬d<a-b by omega]
  · exact fun he => ne (congrArg Prod.fst he.symm)

end TwoColorCount

namespace TwoColorCount

private def decode (p : Triple) : ℕ × ℕ :=
  ((2*p.2.2-p.1).natAbs/2,p.1.toNat/2)

private lemma decode_inj (n : ℕ) : Set.InjOn decode {p | Valid n p} := by
  rintro ⟨a,d,b⟩ ⟨pa,oa,od,ob,_,eq⟩ ⟨a',d',b'⟩ ⟨pa',oa',od',ob',_,eq'⟩ h
  simp only [decode,Prod.mk.injEq] at h
  have ea : a=a' := by omega
  subst a'
  have eb : b=b' := by omega
  subst b'
  have ed := mul_left_cancel₀ pa.ne' (add_right_cancel (eq.trans eq'.symm))
  rw [ed]

private lemma decode_hit (n : ℕ) (p : Triple) (h : Valid n p) :
    hit (8*n+4) (decode p).1 (decode p).2 = 1 := by
  rcases p with ⟨a,d,b⟩
  obtain ⟨pa,oa,od,ob,hl,eq⟩ := h
  apply (hitIff _ _ _).mpr
  refine ⟨(d+b-a).toNat/2,?_⟩
  let i := (2*b-a).natAbs/2
  let j := a.toNat/2
  let k := (d+b-a).toNat/2
  change 3*(2*j+1)^2+(2*i+1)^2+4*(2*j+1)*(2*k+1)=16*(2*n+1)
  have hi : 2*(i:ℤ)+1=2*b-a ∨ 2*(i:ℤ)+1=-(2*b-a) := by unfold i; omega
  have hj : 2*(j:ℤ)+1=a := by unfold j; omega
  have hk : 2*(k:ℤ)+1=d+b-a := by unfold k; omega
  have hz : 3*(2*(j:ℤ)+1)^2+(2*(i:ℤ)+1)^2+4*(2*(j:ℤ)+1)*(2*(k:ℤ)+1)=16*(2*(n:ℤ)+1) := by
    rw [hj,hk]
    rcases hi with e|e <;> rw [e] <;> linear_combination 4 * eq
  exact_mod_cast hz

private lemma lift_hit (n i j : ℕ) (h : hit (8*n+4) i j = 1) :
    ∃ p, Valid n p ∧ decode p = (i,j) := by
  obtain ⟨k,hk⟩ := (hitIff _ _ _).mp h
  have he : 3*(2*(j:ℤ)+1)^2+(2*(i:ℤ)+1)^2+4*(2*(j:ℤ)+1)*(2*(k:ℤ)+1)=16*(2*(n:ℤ)+1) := by
    exact_mod_cast hk
  let a : ℤ := 2*j+1
  let b : ℤ := if ((i:ℤ)+j)%2=0 then (i:ℤ)+j+1 else (j:ℤ)-i
  let d : ℤ := 2*k+1+a-b
  have ob : b%2=1 := by unfold b; split <;> omega
  have eq : a*d+b^2=4*(2*(n:ℤ)+1) := by
    unfold d a b
    split <;> linarith only [he]
  refine ⟨(a,d,b),⟨?_,?_,?_,ob,?_,eq⟩,?_⟩
  · unfold a; omega
  · unfold a; omega
  · unfold d a; omega
  · unfold d; omega
  · simp only [decode,Prod.mk.injEq]
    unfold a b
    split <;> constructor <;> omega

end TwoColorCount

namespace TwoColorCount
open Finset

private theorem evenTally (n : ℕ) : (2:ℤ) ∣ tally (8*n+4) := by
  classical
  let K := 8*n+4
  let grid := range (K+1) ×ˢ range (K+1)
  let f : ℕ × ℕ → ℤ := fun z => hit K z.1 z.2
  let s := grid.filter (fun z => f z = 1)
  have inside (p : Triple) (hp : Valid n p) : decode p ∈ s := by
    have h : f (decode p) = 1 := decode_hit n p hp
    refine mem_filter.mpr ⟨?_,h⟩
    unfold f hit at h
    split at h
    next he =>
      have t := he.1
      unfold offset at t
      have hi : (decode p).1 ≤ (decode p).1*((decode p).1+1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hj := Nat.le_self_pow (by decide : 2 ≠ 0) (decode p).2
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    next => omega
  have lifts (z : ℕ × ℕ) (hz : z ∈ s) : ∃ p, Valid n p ∧ decode p = z :=
    lift_hit n z.1 z.2 (mem_filter.mp hz).2
  choose g hg ge using lifts
  let swap := fun z hz => decode (flip (g z hz))
  have hs (z) (hz : z ∈ s) : swap z hz ∈ s :=
    inside _ (pairing n _ (hg z hz)).1
  have hz : ∑ _ ∈ s, (1:ZMod 2) = 0 := by
    refine sum_involution swap (fun _ _ => by decide) ?_ hs ?_
    · intro z h _
      have a := pairing n _ (hg z h)
      intro bad
      exact a.2.2 (decode_inj n a.1 (hg z h) (bad.trans (ge z h).symm))
    · intro z h
      have a := pairing n _ (hg z h)
      have e : g (swap z h) (hs z h) = flip (g z h) :=
        decode_inj n (hg _ _) a.1 (ge _ _)
      change decode (flip (g (swap z h) (hs z h))) = z
      rw [e,a.2.1,ge]
  have eq : tally K = ∑ _ ∈ s, (1:ℤ) := by
    have t : tally K = ∑ z ∈ grid, f z := by unfold grid; rw [sum_product]; rfl
    rw [t]
    rw [show s = grid.filter (fun z => f z = 1) from rfl,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    unfold f hit
    split <;> simp
  rw [eq]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sum,Int.cast_one] using hz

end TwoColorCount

/-- The limiting series of Andrews and El Bachraoui vanishes modulo four at degrees 8n+4. -/
theorem result (n : ℕ) : cCoeff (8 * n + 4) ≡ 0 [ZMOD 4] :=
  TwoColorCount.fromTally TwoColorCount.evenTally n

end D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModFour
