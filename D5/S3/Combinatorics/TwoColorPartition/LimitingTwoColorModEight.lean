/- GID: D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModEight
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModEight
   mirror-E: none(waiver:external-partition-conjecture)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Intervals,mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset,mathlib/module/Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries,mathlib/module/Mathlib.Data.Int.ModEq,mathlib/module/Mathlib.FieldTheory.Finite.Basic,mathlib/module/Mathlib.Order.Filter.AtTopBot.Finset,mathlib/module/Mathlib.RingTheory.Ideal.Quotient.Defs,mathlib/module/Mathlib.RingTheory.Ideal.Span,mathlib/module/Mathlib.RingTheory.PowerSeries.Expand,mathlib/module/Mathlib.RingTheory.PowerSeries.Inverse,mathlib/module/Mathlib.Tactic.IntervalCases,mathlib/module/Mathlib.Tactic.Linarith,mathlib/module/Mathlib.Tactic.LinearCombination,mathlib/module/Mathlib.Tactic.Positivity,mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: The limiting two-color series vanishes at 8n+6 modulo eight. -/

import D5.S3.Combinatorics.TwoColorPartition.OmegaZagierCount
import D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModFour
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight

/- We prove the main-term divisibility from section 5 of arXiv:2604.02239
by finite products. The cutoff and coefficient conventions agree with
LimitingTwoColorModFour. The weighted sum excludes equal indices. -/

open PowerSeries Finset
open OmegaOddModFour
open OmegaOddModFour.OmegaOdd (cut cut_nil cut_iff PS)
open OmegaOddModFour.TwoColorCount (Triple oddSq8)
open LimitingTwoColorModFour (plusPoch minusPoch invOne)
open LimitingTwoColorModFour.TwoColorHalf (pref mockB)
open LimitingTwoColorModFour.TwoColorRamanujan (u posInv invPlus invMinus)

private lemma linearProd {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ∃ e : R, (∏ i ∈ range n, (1+2*f i)) = 1+2*(∑ i ∈ range n, f i)+4*e := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e*(1+2*f n)+(∑ i ∈ range n, f i)*f n,?_⟩
    rw [prod_range_succ,sum_range_succ,he]
    ring

private noncomputable def lambertProd (K : ℕ) : PS :=
  ∏ i ∈ range K, (1+2*(∑ j ∈ range K, X^((i+1)*(j+1))))

variable {R : Type*} [CommRing R]

private def ep (x : R) (d k : ℕ) := ∏ j ∈ range k, (1-x^(d*(j+1)))
private def pp (x : R) (d k : ℕ) := ∏ j ∈ range k, (1+x^(d*(j+1)))
private def op (x : R) (k : ℕ) := ∏ j ∈ range k, (1-x^(1+2*j))

private lemma epSplit (x : R) (k : ℕ) : ep x 1 (2*k) = op x k * ep x 2 k := by
  unfold ep op
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,prod_range_succ _ k,
      prod_range_succ _ k,one_mul,one_mul,show 2*k+1=1+2*k by omega,
      show 1+2*k+1=2*(k+1) by omega]
    ring

private lemma epDouble (x : R) (d k : ℕ) : pp x d k * ep x d k = ep x (2*d) k := by
  unfold pp ep
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_assoc 2 d, pow_mul' x 2 (d*(j+1)),sq]
  ring

private lemma lampOne (x : R) {k : ℕ} (hx : x^k=0) :
    (1+2*∑ j ∈ range k, x^(j+1)) * (1-x) = 1+x := by
  have h := geom_sum_mul x k
  rw [hx] at h
  simp_rw [pow_succ]
  rw [← sum_mul]
  linear_combination -2*x*h

private lemma lampMany (x : R) {k : ℕ} (hx : x^k=0) (m : ℕ) (hm : k ≤ m) :
    (∏ i ∈ range m, (1+2*∑ j ∈ range m, x^((i+1)*(j+1)))) * ep x 1 m =
      pp x 1 m := by
  unfold ep pp
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [one_mul,pow_mul]
  apply lampOne
  rw [← pow_mul]
  exact pow_eq_zero_of_le (by nlinarith) hx

private lemma cutPref (N : ℕ) : cut N (pref N) =
    cut N (lambertProd (2*(N+1))) * ep (cut N X) 4 (N+1) := by
  let x := cut N (X:PS)
  let k := N+1
  have h : x^k=0 := cut_nil N
  have eq : ep x 2 (2*k) = ep x 2 k := by
    symm
    refine prod_subset (range_mono (show k ≤ 2*k by omega)) ?_
    intro j _ hj
    have := mt mem_range.mpr hj
    rw [pow_eq_zero_of_le (by omega : k ≤ 2*(j+1)) h, sub_zero]
  let l := cut N (lambertProd (2*k))
  have hl : l * ep x 1 (2*k) = pp x 1 (2*k) := by
    unfold l lambertProd
    simp only [map_prod,map_add,map_one,map_mul,map_ofNat,map_sum,map_pow]
    exact lampMany x h (2*k) (by omega)
  have unit : IsUnit (ep x 2 k) := by
    unfold ep
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
    intro i _
    have hn : IsNilpotent (x^(2*(i+1))) := ⟨k,by
      rw [← pow_mul]
      exact pow_eq_zero_of_le (by nlinarith) h⟩
    exact hn.isUnit_one_sub
  have key : l * op x k ^ 2 * ep x 2 k = 1 := by
    apply unit.mul_left_cancel
    have e := epDouble x 1 (2*k)
    rw [mul_one,eq,← hl,epSplit] at e
    linear_combination e
  let v := cut N (invOne (minusPoch 1 k))
  have hi : op x k * v = 1 := by
    have t := congrArg (cut N) (invMinus 0 k)
    simpa only [op,x,v,zero_mul,mul_zero,zero_add,map_mul,minusPoch,map_prod,map_sub,map_pow,map_one] using t
  have hp : cut N (plusPoch 2 k) = pp x 2 k := by
    simp only [plusPoch,map_prod,map_add,map_one,map_pow,pp,x]
    apply prod_congr rfl
    intro j _
    rw [show 2+2*j=2*(j+1) by omega]
  simp only [pref,map_mul,map_pow]
  rw [hp]
  change pp x 2 k * v^2 = l * ep x 4 k
  rw [← epDouble x 2 k]
  linear_combination (-pp x 2 k * v^2)*key + (pp x 2 k * l * ep x 2 k * (op x k * v + 1))*hi

namespace LimitingEight.Finite
open Finset
variable {R : Type*} [CommRing R] (q : R) (u : ℕ → R)

private def term (r i : ℕ) : R :=
  (∏ j ∈ range i, -(q^(2*r+j+1))*(1+q^(j+1))) *
  ∏ j ∈ range (i+1), u (r+j)

private def boundary (r i : ℕ) : R := term q u r i * (1-q^(2*r+i+1))

variable (hu : ∀ i, (1-q^(2*i+1))*u i=1)
include hu

private lemma step (r i : ℕ) : term q u r (i+1) * (1-q^(2*(r+i+1)+1)) =
    term q u r i * (-(q^(2*r+i+1)) * (1+q^(i+1))) := by
  rw [term,prod_range_succ,prod_range_succ _ (i+1),term,
    ← Nat.add_assoc r i 1, mul_assoc, mul_assoc,
    mul_assoc _ (u (r+i+1)), mul_comm (u (r+i+1)), hu,mul_one]
  ring

private lemma shifted (r i : ℕ) : term q u (r+1) i * (1-q^(2*(r+i+1)+1)) =
    term q u r i * (q^2)^i * (1-q^(2*r+1)) := by
  have h (j : ℕ) : -(q^(2*(r+1)+j+1))*(1+q^(j+1)) =
      q^2 * (-(q^(2*r+j+1))*(1+q^(j+1))) := by
    rw [show 2*(r+1)+j+1=2+(2*r+j+1) by omega,pow_add]
    ring
  unfold term
  simp_rw [h]
  rw [prod_mul_distrib,prod_const,card_range,
    prod_range_succ (fun j => u (r+1+j)), prod_range_succ' (fun j => u (r+j))]
  rw [show (fun j : ℕ => u (r+(j+1))) = (fun j : ℕ => u (r+1+j)) by
    funext j; rw [show r+(j+1)=r+1+j by omega],Nat.add_zero,
    show r+1+i=r+i+1 by omega]
  simp only [mul_assoc]
  rw [mul_comm (u (r+i+1)),hu,mul_one]
  have t : u r * (1-q^(2*r+1)) = 1 := by rw [mul_comm,hu]
  calc
    _ = ((q^2)^i * (∏ j ∈ range i, -(q^(2*r+j+1))*(1+q^(j+1))) *
         (∏ j ∈ range i, u (r+1+j))) * (u r * (1-q^(2*r+1))) := by rw [t,mul_one];ring
    _ = _ := by ring

private lemma localStep (r i : ℕ) :
    term q u r i + q^(2*r+2) * term q u (r+1) i =
      boundary q u r i - boundary q u r (i+1) := by
  apply (IsUnit.of_mul_eq_one _ (hu (r+i+1))).mul_right_cancel
  unfold boundary
  rw [add_mul,sub_mul,mul_assoc (q^_),shifted q u hu,mul_right_comm (term q u r (i+1)),step q u hu]
  rw [show 2*(r+i+1)+1=2*r+2*i+3 by omega, ← pow_mul]
  simp only [pow_add,pow_mul,pow_one]
  ring

private def series (K r : ℕ) : R := ∑ i ∈ range (K+1), term q u r i

private theorem recurrence (K : ℕ) (hq : q^(K+1)=0) (r : ℕ) :
    series q u K r + q^(2*r+2)*series q u K (r+1) = 1 := by
  rw [series,series,mul_sum,← sum_add_distrib]
  simp_rw [localStep q u hu]
  rw [sum_range_sub']
  have init : boundary q u r 0 = 1 := by
    simp only [boundary,term,range_zero,prod_empty,one_mul,Nat.zero_add,prod_range_one,Nat.add_zero]
    rw [mul_comm,hu]
  have last : term q u r (K+1) = 0 := by
    rw [term,prod_range_succ, pow_eq_zero_of_le (by omega : K+1 ≤ 2*r+K+1) hq]
    ring
  rw [init,boundary,last,zero_mul,sub_zero]
end LimitingEight.Finite
namespace LimitingEight.Finite
open Finset
variable {R : Type*} [CommRing R] (q : R) (u : ℕ → R)

private def weight (j : ℕ) : R := (-1:R)^j * q^(j*(j+1))

private lemma weightStep (j : ℕ) : weight q (j+1) = -weight q j * q^(2*j+2) := by
  rw [weight,weight,pow_succ,show (j+1)*(j+1+1)=j*(j+1)+(2*j+2) by ring,pow_add]
  ring

end LimitingEight.Finite
namespace LimitingEight.Finite
open Finset
variable {R : Type*} [CommRing R] (q : R) (u : ℕ → R)
private def t (r : ℕ) := q^r * u r
private def tail (K r : ℕ) := (∑ j ∈ range (K+1), t q u j) - ∑ j ∈ range (r+1), t q u j
private def weighted (K r : ℕ) := ∑ i ∈ range (K+1), term q u r i * tail q u K (r+i)
private lemma tailStep (K r : ℕ) : tail q u K (r+1) = tail q u K r - t q u (r+1) := by
  rw [tail,tail,sum_range_succ _ (r+1)]
  ring

variable (hu : ∀ i, (1-q^(2*i+1))*u i=1)
include hu

private lemma combine (r i : ℕ) :
    boundary q u r (i+1) + q^(2*r+2)*term q u (r+1) i =
      -q^(2*r+i+1)*term q u r i := by
  have h := localStep q u hu r i
  unfold boundary at *
  linear_combination h

private lemma correction (r i : ℕ) :
    (boundary q u r (i+1) + q^(2*r+2)*term q u (r+1) i)*t q u (r+i+1) =
      -(q^(3*r+2)*u r)*term q u (r+1) i := by
  rw [combine q u hu,t]
  apply (IsUnit.of_mul_eq_one _ (hu (r+i+1))).mul_right_cancel
  rw [mul_assoc _ (q^_ * u _),mul_assoc (q^_) (u _),mul_comm (u (r+i+1)),hu,
    mul_one,mul_assoc _ (term q u (r+1) i),shifted q u hu]
  rw [show 3*r+2=2*r+r+2 by omega, ← pow_mul]
  have h := hu r
  simp only [pow_add,pow_one,pow_mul] at h ⊢
  linear_combination (q^2)^r*q^r*q^2*(q^2)^i*term q u r i * h

private lemma weightedStep (K r i : ℕ) :
    term q u r i * tail q u K (r+i) +
      q^(2*r+2)*(term q u (r+1) i * tail q u K (r+1+i)) =
    boundary q u r i * tail q u K (r+i) -
      boundary q u r (i+1) * tail q u K (r+(i+1)) +
      q^(3*r+2)*u r*term q u (r+1) i := by
  rw [show r+1+i = r+i+1 by omega, ← Nat.add_assoc r i 1,tailStep]
  linear_combination tail q u K (r+i)*localStep q u hu r i - correction q u hu r i

private theorem weightedRec (K : ℕ) (hq : q^(K+1)=0) (r : ℕ) :
    weighted q u K r + q^(2*r+2)*weighted q u K (r+1) =
    tail q u K r + q^(3*r+2)*u r*series q u K (r+1) := by
  rw [weighted,weighted,mul_sum,← sum_add_distrib]
  simp_rw [weightedStep q u hu]
  let g := fun i => boundary q u r i * tail q u K (r+i)
  rw [sum_add_distrib, ← mul_sum,series]
  congr 1
  change ∑ i ∈ range (K+1), (g i - g (i+1)) = _
  rw [sum_range_sub']
  have init : boundary q u r 0 = 1 := by
    simp only [boundary,term,range_zero,prod_empty,one_mul,Nat.zero_add,prod_range_one,Nat.add_zero]
    rw [mul_comm,hu]
  have last : term q u r (K+1) = 0 := by
    rw [term,prod_range_succ, pow_eq_zero_of_le (by omega : K+1 ≤ 2*r+K+1) hq]
    ring
  unfold g
  rw [init,one_mul,Nat.add_zero,boundary,last,zero_mul,zero_mul,sub_zero]
end LimitingEight.Finite
namespace LimitingEight.Finite
open Finset
variable {R : Type*} [CommRing R] (q : R) (u : ℕ → R)

private lemma strictTail (f : ℕ → R) (K r : ℕ) (hr : r ∈ range (K+1)) :
    (∑ i ∈ range (K+1), f i) - ∑ i ∈ range (r+1), f i =
    ∑ i ∈ range (K+1), if r < i then f i else 0 := by
  rw [sub_eq_iff_eq_add,← sum_filter]
  have e : range (r+1) = (range (K+1)).filter (fun i => ¬ r < i) := by
    simp only [mem_range] at hr
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [e,sum_filter_add_sum_filter_not]

private lemma lastWeight (K : ℕ) (hq : q^(K+1)=0) : weight q (K+1)=0 := by
  rw [weight,pow_eq_zero_of_le (Nat.le_mul_of_pos_right (K+1) (by omega : 0 < K+1+1)) hq,mul_zero]

variable (hu : ∀ i, (1-q^(2*i+1))*u i=1) (K : ℕ) (hq : q^(K+1)=0)
include hu hq

private lemma seriesTail (r : ℕ) (hr : r ∈ range (K+1)) :
    weight q (r+1)*series q u K (r+1) =
    ∑ i ∈ range (K+1), if r < i then weight q i else 0 := by
  let f := fun j => weight q j * series q u K j
  have h (j : ℕ) : weight q j = f j - f (j+1) := by
    unfold f
    rw [weightStep]
    linear_combination -(weight q j) * recurrence q u hu K hq j
  rw [← strictTail _ K r hr]
  conv_rhs =>
    lhs; arg 2; ext j; rw [h j]
  conv_rhs =>
    rhs; arg 2; ext j; rw [h j]
  rw [sum_range_sub',sum_range_sub']
  unfold f
  rw [lastWeight q K hq]
  ring

private theorem weightedExpansion :
    weighted q u K 0 =
      ∑ r ∈ range (K+1), (weight q r * tail q u K r -
        t q u r * (weight q (r+1)*series q u K (r+1))) := by
  let f := fun j => weight q j * weighted q u K j
  have h (j : ℕ) : weight q j * tail q u K j -
        t q u j * (weight q (j+1)*series q u K (j+1)) = f j - f (j+1) := by
    unfold f
    rw [weightStep,t]
    have a := weightedRec q u hu K hq j
    rw [show 3*j+2=j+(2*j+2) by omega,pow_add q j] at a
    linear_combination -(weight q j)*a
  simp_rw [h]
  rw [sum_range_sub']
  unfold f
  rw [lastWeight q K hq,zero_mul,sub_zero,weight]
  simp

private theorem signedExpansion :
    weighted q u K 0 =
    ∑ s ∈ range (K+1), ∑ r ∈ range (K+1),
      ((if s < r then weight q s * t q u r else 0) -
      (if r < s then weight q s * t q u r else 0)) := by
  rw [weightedExpansion q u hu K hq,sum_sub_distrib]
  simp_rw [sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    rw [tail,strictTail _ K s hs,mul_sum]
    simp only [mul_ite,mul_zero]
  · rw [sum_comm (f := fun s r => if r < s then weight q s * t q u r else 0)]
    refine sum_congr rfl fun r hr => ?_
    rw [seriesTail q u hu K hq r hr,mul_sum]
    simp only [ite_mul,zero_mul,mul_comm (t q u r)]
end LimitingEight.Finite

namespace LimitingEight.Pair
open Finset

private def valid (n : ℤ) (p : Triple) : Prop :=
  0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
  p.1%2=1 ∧ p.2.1%2=1 ∧ p.2.2%2=1 ∧ p.1 ≠ p.2.1 ∧
  p.1^2 + 2*p.2.1*p.2.2 = 8*n+3

private def flip (p : Triple) : Triple :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  if 2*y < x then (x-2*y,z+2*x-2*y,y)
  else if 2*x+2*z < y then (x+2*z,z,y-2*x-2*z)
  else if 2*y < 2*x+z then (2*y-x,y,z+2*x-2*y)
  else if 2*y < 3*x+2*z then (3*x+2*z-2*y,2*x+2*z-y,2*y-2*x-z)
  else (2*y-3*x-2*z,2*y-2*x-z,2*x+2*z-y)

set_option maxHeartbeats 2400000 in
private theorem flipSpec (n : ℤ) (p : Triple) (hp : valid n p) :
    valid n (flip p) ∧ flip (flip p) = p ∧ flip p ≠ p := by
  rcases p with ⟨x,y,z⟩
  simp only [valid] at hp ⊢
  obtain ⟨hx,hy,hz,ox,oy,oz,ne,e⟩ := hp
  have hn : y ≠ 2*x+z := by
    intro eq
    rw [eq] at e
    have b := oddSq8 x ox
    have t : (x+z)%2=0 := by omega
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero t
    have a : 8*k^2-x^2=8*n+3 := by
      calc
        _ = 2*(x+z)^2-x^2 := by rw [hk];ring
        _ = _ := by linear_combination e
    omega
  unfold flip
  dsimp only
  split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq, ne_eq, true_and, and_true] <;>
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    first | omega | linear_combination e
end LimitingEight.Pair
namespace LimitingEight.Pair
open Finset
private abbrev Index := ℕ × ℕ × ℕ
private def enc (p : Index) : Triple := (2*p.1+1,2*p.2.1+1,2*p.2.2+1)
private def dec (p : Triple) : Index := (p.1.toNat/2,p.2.1.toNat/2,p.2.2.toNat/2)
private def hits (n : ℕ) (p : Index) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1*(p.1+1)+p.2.1+(2*p.2.1+1)*p.2.2=2*n

private lemma left (p : Index) : dec (enc p) = p := by
  rcases p with ⟨s,r,j⟩
  simp only [dec,enc,Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega⟩

private lemma right (n : ℤ) (p : Triple) (h : valid n p) : enc (dec p) = p := by
  rcases p with ⟨s,r,j⟩
  simp only [dec,enc,Prod.mk.injEq,valid] at *
  exact ⟨by omega,by omega,by omega⟩

private lemma bridge (n : ℕ) (p : Index) : valid n (enc p) ↔ hits n p := by
  rcases p with ⟨s,r,j⟩
  simp only [valid,enc,hits]
  constructor
  · rintro ⟨_,_,_,_,_,_,h,e⟩
    refine ⟨by omega,?_⟩
    zify
    have a : 4*((s:ℤ)*(s+1)+r+(2*(r:ℤ)+1)*j) = 4*(2*(n:ℤ)) := by
      linear_combination e
    omega
  · rintro ⟨h,e⟩
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    zify at e
    linear_combination 4*e

open scoped Classical in
private theorem evenCount (n K : ℕ) (hk : 2*n ≤ K) :
    ∑ s ∈ range (K+1), ∑ r ∈ range (K+1), ∑ j ∈ range (K+1),
      (if hits n (s,r,j) then (1:ZMod 2) else 0) = 0 := by
  classical
  let grid := range (K+1) ×ˢ (range (K+1) ×ˢ range (K+1))
  let S := grid.filter (hits n)
  have ok (p) (hp : p ∈ S) : valid n (enc p) := (bridge n p).mpr (mem_filter.mp hp).2
  let swap := fun p => dec (flip (enc p))
  have spec (p) (hp : p ∈ S) : enc (swap p) = flip (enc p) :=
    right n _ (flipSpec n _ (ok p hp)).1
  have inside (p) (hp : p ∈ S) : swap p ∈ S := by
    have a : hits n (swap p) := (bridge n _).mp (by rw [spec p hp]; exact (flipSpec n _ (ok p hp)).1)
    refine mem_filter.mpr ⟨?_,a⟩
    have e := a.2
    have i := Nat.le_mul_of_pos_right (swap p).1 (by omega : 0 < (swap p).1+1)
    have j := Nat.le_mul_of_pos_left (swap p).2.2 (by omega : 0 < 2*(swap p).2.1+1)
    simp only [grid,mem_product,mem_range]
    exact ⟨by omega,by omega,by omega⟩
  have t : ∑ _ ∈ S, (1:ZMod 2) = 0 := by
    refine sum_involution (fun p _ => swap p) (fun _ _ => by decide) ?_ inside ?_
    · intro p hp _ h
      exact (flipSpec n _ (ok p hp)).2.2 ((spec p hp).symm.trans (congrArg enc h))
    · intro p hp
      change dec (flip (enc (swap p))) = p
      rw [spec p hp,(flipSpec n _ (ok p hp)).2.1,left]
  simpa only [S,grid,sum_filter,sum_product] using t
end LimitingEight.Pair
namespace LimitingEight.Finite
open PowerSeries Finset
private def sign (s r : ℕ) : ℤ :=
  (if s < r then (-1:ℤ)^s else 0) - (if r < s then (-1:ℤ)^s else 0)
private def deg (s r j : ℕ) := s*(s+1)+r+(2*r+1)*j
private noncomputable def poly (K : ℕ) : PS :=
  ∑ s ∈ range (K+1), ∑ r ∈ range (K+1), ∑ j ∈ range (K+1),
    C (sign s r) * X^(deg s r j)

private theorem polyEven (n K : ℕ) (hk : 2*n ≤ K) : (2:ℤ) ∣ coeff (2*n) (poly K) := by
  classical
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [← Pair.evenCount n K hk]
  simp only [poly,map_sum,Int.cast_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul,coeff_X_pow]
  have m : (-1:ZMod 2) = 1 := by decide
  have a : (↑(sign s r) : ZMod 2) = if s ≠ r then 1 else 0 := by
    unfold sign
    split_ifs <;> first | omega | simp [m]
  simp only [Int.cast_mul,a,Pair.hits,deg]
  by_cases b : s = r
  · simp [b]
  by_cases c : 2*n = s*(s+1)+r+(2*r+1)*j
  · simp [b,c]
  · simp [b,c,Ne.symm c]
variable {R : Type*} [CommRing R]

private def invGeom (q : R) (K i : ℕ) := ∑ j ∈ range (K+1), q^((2*i+1)*j)
private lemma invGeomSpec (q : R) (K : ℕ) (hq : q^(K+1)=0) (i : ℕ) :
    (1-q^(2*i+1))*invGeom q K i = 1 := by
  unfold invGeom
  simp_rw [pow_mul]
  have e := geom_sum_mul (q^(2*i+1)) (K+1)
  rw [← pow_mul,pow_eq_zero_of_le (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*i+1)) hq] at e
  linear_combination -e

private theorem polyMap (f : PS →+* R) (K : ℕ) (hq : (f X)^(K+1)=0) :
    f (poly K) = weighted (f X) (invGeom (f X) K) K 0 := by
  rw [signedExpansion _ _ (invGeomSpec _ K hq) K hq]
  simp only [poly,map_sum,map_mul,map_pow]
  refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
  simp only [deg,pow_add,← mul_assoc,← mul_sum,t,weight,invGeom]
  unfold sign
  split_ifs <;> simp only [map_sub,map_zero,map_pow,map_neg,map_one] <;> ring
end LimitingEight.Finite
namespace LimitingEight.Finite
open Finset
variable {R : Type*} [CommRing R]

private lemma diffProd (a b c : ℕ → R) (ha : ∀ j, 2 ∣ a j - 1) (hb : ∀ j, 2 ∣ b j - 1)
    (h : ∀ j, a j - b j = 4*c j) (n : ℕ) :
    (8:R) ∣ (∏ j ∈ range n, a j) - (∏ j ∈ range n, b j) - 4*∑ j ∈ range n, c j := by
  have close (k : ℕ) : (2:R) ∣ (∏ j ∈ range k, b j) - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨e,he⟩ := ih
      obtain ⟨f,hf⟩ := hb k
      refine ⟨e*b k+f,?_⟩
      rw [prod_range_succ]
      linear_combination b k*he + hf
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨f,hf⟩ := close n
    obtain ⟨g,hg⟩ := ha n
    refine ⟨e*a n+f*c n+g*(∑ j ∈ range n, c j),?_⟩
    rw [prod_range_succ,prod_range_succ,sum_range_succ]
    linear_combination a n*he + (∏ j ∈ range n, b j)*h n +
      4*c n*hf + 4*(∑ j ∈ range n, c j)*hg

private def lamp (x : R) (v : ℕ → R) (i j : ℕ) :=
  if i < j then (1+x^(2*j+1))^2 * v j else 1

private lemma lampDiff (x : R) (v : ℕ → R) (hv : ∀ j, (1-(x^2)^(2*j+1))*v j=1)
    (K i : ℕ) (hi : i ∈ range (K+1)) :
    (8:R) ∣ (∏ j ∈ range (K+1), lamp x v i j) -
      (∏ j ∈ range (K+1), lamp (-x) v i j) - 4*(x*tail (x^2) v K i) := by
  have e (j : ℕ) : (-x)^(2*j+1) = -x^(2*j+1) := by
    rw [pow_succ,pow_mul,neg_sq,← pow_mul,pow_succ,mul_neg]
  have g (j : ℕ) : (1-(x^(2*j+1))^2)*v j=1 := by
    rw [← pow_mul,mul_comm (2*j+1),pow_mul,hv]
  rw [tail,strictTail _ K i hi,mul_sum]
  apply diffProd
  · intro j
    rw [lamp]
    split
    · refine ⟨(x^(2*j+1)+(x^(2*j+1))^2)*v j,?_⟩
      linear_combination g j
    · simp
  · intro j
    rw [lamp,e]
    split
    · refine ⟨(-x^(2*j+1)+(x^(2*j+1))^2)*v j,?_⟩
      linear_combination g j
    · simp
  · intro j
    rw [lamp,lamp,e]
    split
    · rw [t,pow_succ x (2*j),pow_mul x 2 j]
      ring
    · ring

private def core (q : R) (v : ℕ → R) (i : ℕ) :=
  (∏ j ∈ range i, q^(j+1)*(1+q^(j+1))) * ∏ j ∈ range (i+1), v j

private lemma coreSign (q : R) (v : ℕ → R) (i : ℕ) : (2:R) ∣ core q v i - term q v 0 i := by
  have h : (2:R) ∣ 1-(-1:R)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨e,he⟩ := ih
      refine ⟨1-e,?_⟩
      rw [pow_succ]
      linear_combination -he
  unfold core term
  simp only [mul_zero,zero_add,neg_mul,prod_neg,card_range]
  rw [mul_assoc ((-1:R)^i),← one_sub_mul]
  exact dvd_mul_of_dvd_left h _

private def mixed (x : R) (v : ℕ → R) (K : ℕ) :=
  ∑ i ∈ range (K+1), core (x^2) v i * ∏ j ∈ range (K+1), lamp x v i j

private theorem mixedDiff (x : R) (v : ℕ → R) (hv : ∀ j, (1-(x^2)^(2*j+1))*v j=1)
    (K : ℕ) : (8:R) ∣ mixed x v K - mixed (-x) v K - 4*x*weighted (x^2) v K 0 := by
  rw [mixed,mixed,neg_sq,weighted,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply dvd_sum
  intro i hi
  rw [Nat.zero_add]
  obtain ⟨e,he⟩ := lampDiff x v hv K i hi
  obtain ⟨f,hf⟩ := coreSign (x^2) v i
  refine ⟨core (x^2) v i*e+x*tail (x^2) v K i*f,?_⟩
  linear_combination core (x^2) v i*he + 4*x*tail (x^2) v K i*hf
end LimitingEight.Finite
namespace LimitingEight.Finite
open Finset
variable {R : Type*} [CommRing R]
private def ratio (x : R) (K d : ℕ) := 1+2*∑ j ∈ range (2*(K+1)), x^(d*(j+1))

private lemma ratioSplit (x : R) (K m : ℕ) :
    (∏ i ∈ range (2*m), ratio x K (i+1)) =
    (∏ i ∈ range m, ratio x K (2*i+1)) * ∏ i ∈ range m, ratio x K (2*(i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,prod_range_succ _ m,prod_range_succ _ m,
      show 2*m+1+1=2*(m+1) by omega]
    ring

private lemma ratioOdd (x : R) (K : ℕ) (hx : x^(K+1)=0) (v : ℕ → R)
    (hv : ∀ j, (1-(x^2)^(2*j+1))*v j=1) (j : ℕ) :
    ratio x K (2*j+1) = (1+x^(2*j+1))^2*v j := by
  have h := hv j
  rw [← pow_mul,mul_comm 2 (2*j+1),pow_mul] at h
  have a : ratio x K (2*j+1)*(1-x^(2*j+1)) = 1+x^(2*j+1) := by
    unfold ratio
    simp_rw [pow_mul]
    apply lampOne
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by nlinarith) hx
  linear_combination (1+x^(2*j+1))*v j*a - ratio x K (2*j+1)*h

private lemma ratioEven (x : R) (K : ℕ) :
    (2:R) ∣ (∏ i ∈ range (K+1), ratio x K (2*(i+1))) - 1 := by
  unfold ratio
  obtain ⟨e,he⟩ := linearProd (fun i => ∑ j ∈ range (2*(K+1)), x^(2*(i+1)*(j+1))) (K+1)
  rw [he]
  refine ⟨(∑ i ∈ range (K+1), ∑ j ∈ range (2*(K+1)), x^(2*(i+1)*(j+1)))+2*e,?_⟩
  ring

private lemma prefixProd (x : R) (K i : ℕ) (hi : i ∈ range (K+1)) (v : ℕ → R) :
    (∏ j ∈ range (K+1), (1+x^(2*j+1))^2*v j) =
    (∏ j ∈ range (i+1), (1+x^(2*j+1)))^2 * (∏ j ∈ range (i+1), v j) *
      ∏ j ∈ range (K+1), lamp x v i j := by
  let f := fun j => (1+x^(2*j+1))^2*v j
  have a : (range (K+1)).filter (fun j => ¬ i < j) = range (i+1) := by
    simp only [mem_range] at hi
    ext j
    simp only [mem_filter,mem_range]
    omega
  have b := prod_filter_mul_prod_filter_not (range (K+1)) (fun j => i < j) f
  rw [a,prod_filter] at b
  rw [← prod_pow,← prod_mul_distrib,mul_comm]
  exact b.symm
end LimitingEight.Finite
namespace LimitingEight.Finite
open Finset PowerSeries
variable {R : Type*} [CommRing R]

private lemma baseProd (x : R) (i : ℕ) :
    (∏ j ∈ range i, (x^2)^(j+1)*(1+(x^2)^(j+1))) =
    x^(i*(i+1)) * ∏ j ∈ range i, (1+x^(2+2*j)) := by
  rw [prod_mul_distrib]
  congr 1
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [prod_range_succ,ih,← pow_mul,← pow_add]
      congr 1
      ring
  · apply prod_congr rfl
    intro j _
    rw [← pow_mul,show 2*(j+1)=2+2*j by omega]

private noncomputable def lb (K : ℕ) := lambertProd (2*(K+1))*mockB K u
private def evenPart (x : R) (K : ℕ) := ∏ i ∈ range (K+1), ratio x K (2*(i+1))

private theorem mapLB (f : PS →+* R) (K : ℕ) (hx : f X ^ (K+1)=0)
    (v : ℕ → R) (hv : ∀ j, (1-(f X^2)^(2*j+1))*v j=1) :
    f (lb K) = evenPart (f X) K * mixed (f X) v K := by
  let x := f X
  have h : f (lambertProd (2*(K+1))) =
      (∏ i ∈ range (K+1), (1+x^(2*i+1))^2*v i) * evenPart x K := by
    simp only [lambertProd,map_prod,map_add,map_one,map_mul,map_ofNat,map_sum,map_pow]
    change (∏ i ∈ range (2*(K+1)), ratio x K (i+1)) = _
    rw [ratioSplit]
    simp_rw [ratioOdd x K hx v hv]
    rfl
  rw [lb,map_mul,h,mul_comm _ (evenPart x K),mul_assoc,mockB,map_sum,mul_sum,mixed]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have a : (∏ j ∈ range (i+1), (1+x^(2*j+1))) * f (u i) = 1 := by
    have e := congrArg f (invPlus (i+1))
    simp only [plusPoch,map_mul,map_prod,map_add,map_one,map_pow,add_comm 1 (2*_)] at e
    exact e
  rw [prefixProd x K i hi,core,baseProd]
  simp only [plusPoch,map_mul,map_prod,map_add,map_one,map_pow]
  change _ * (x^(i*(i+1)) * (∏ j ∈ range i, (1+x^(2+2*j))) * f (u i)^2) = _
  let p := ∏ j ∈ range (i+1), (1+x^(2*j+1))
  let b := ∏ j ∈ range (i+1), v j
  let c := ∏ j ∈ range (K+1), lamp x v i j
  let d := x^(i*(i+1)) * ∏ j ∈ range i, (1+x^(2+2*j))
  change p^2*b*c*(d*f (u i)^2)=d*b*c
  change p*f (u i)=1 at a
  linear_combination b*c*d*(p*f (u i)+1)*a
end LimitingEight.Finite
namespace LimitingEight.Finite
open Finset PowerSeries
open OmegaOdd (cut cut_iff cut_nil)
variable {R : Type*} [CommRing R]

private lemma evenNeg (x : R) (K : ℕ) : evenPart (-x) K = evenPart x K := by
  unfold evenPart ratio
  simp only [mul_assoc 2,pow_mul,neg_sq]

private noncomputable def delta (K : ℕ) : PS :=
  lb K - rescale (-1:ℤ) (lb K) - 4*X*expand 2 (by decide) (poly K)

private theorem mapDelta (f : PS →+* R) (K : ℕ) (hx : f X ^ (K+1)=0) :
    (8:R) ∣ f (delta K) := by
  let x := f X
  let v := invGeom (x^2) K
  have hq : (x^2)^(K+1)=0 := by rw [← pow_mul,mul_comm,pow_mul]; simp [x,hx]
  have hv : ∀ j, (1-(x^2)^(2*j+1))*v j=1 := invGeomSpec _ K hq
  let g := f.comp (rescale (-1:ℤ))
  have hg : g X = -x := by simp [g,x]
  have hn : g X ^ (K+1)=0 := by rw [hg,neg_pow];simp [x,hx]
  have a := mapLB g K hn v (by rw [hg,neg_sq];exact hv)
  rw [hg,evenNeg] at a
  let p := f.comp (expand 2 (by decide) (R:=ℤ)).toRingHom
  have hp : p X=x^2 := by simp [p,x,expand_X]
  have b := polyMap p K (by rw [hp];exact hq)
  rw [hp] at b
  rw [delta,map_sub,map_sub,map_mul,map_mul,map_ofNat,mapLB f K hx v hv]
  change (8:R) ∣ evenPart x K * mixed x v K - g (lb K) - 4*x*p (poly K)
  rw [a,b]
  obtain ⟨e,he⟩ := mixedDiff x v hv K
  obtain ⟨d,hd⟩ := ratioEven x K
  change evenPart x K - 1 = 2*d at hd
  refine ⟨evenPart x K*e+d*x*weighted (x^2) v K 0,?_⟩
  change evenPart x K * mixed x v K - evenPart x K * mixed (-x) v K -
    4*x*weighted (x^2) v K 0 = _
  linear_combination evenPart x K*he + 4*x*weighted (x^2) v K 0*hd

private theorem coeffDelta (K m : ℕ) (hm : m ≤ K) : (8:ℤ) ∣ coeff m (delta K) := by
  obtain ⟨e,he⟩ := mapDelta (cut K) K (cut_nil K)
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective e
  have h : cut K (delta K) = cut K (8*b) := by rw [map_mul,map_ofNat];exact he
  rw [(cut_iff _ _ _).mp h m hm,show (8:PS) = C (8:ℤ) by simp,coeff_C_mul]
  exact dvd_mul_right _ _

private theorem lbFour (K n : ℕ) (hm : 4*n+1 ≤ K) : (4:ℤ) ∣ coeff (4*n+1) (lb K) := by
  have h := coeffDelta K (4*n+1) hm
  have a : (-1:ℤ)^(4*n+1) = -1 := by rw [pow_succ,pow_mul];simp
  have b : coeff (4*n+1) (4*X*expand 2 (by decide) (poly K)) =
      4*coeff (2*n) (poly K) := by
    rw [mul_assoc,show (4:PS) = C (4:ℤ) by simp,coeff_C_mul,
      show 4*n+1 = 2*(2*n)+1 by omega,← pow_one (X:PS),coeff_X_pow_mul,coeff_expand_mul]
  rw [delta,map_sub,map_sub,coeff_rescale,a,b] at h
  have he := polyEven n K (by omega)
  omega

end LimitingEight.Finite

open LimitingEight.Finite

/-- Coefficient of the prefactor times the signed mock series. -/
private noncomputable def contribution (m : ℕ) : ℤ :=
  coeff m (pref (m+1) * mockB (m+1) u)

/-- The entire progression 4n+1 has zero main coefficient modulo four. -/
private theorem mainDiv : ∀ n : ℕ, (4:ℤ) ∣ contribution (4*n+1) := by
  intro n
  let N := 4*n+1+1
  let g : PS := ep X 4 (N+1)
  have hg : g = expand 4 (by decide) (ep X 1 (N+1)) := by
    simp only [g,ep,map_prod,map_sub,map_one,map_pow,expand_X,one_mul,← pow_mul]
  have he : cut N (pref N * mockB N u) = cut N (g * lb N) := by
    rw [map_mul,cutPref,lb,map_mul,map_mul,mul_comm (cut N (lambertProd _)),mul_assoc]
    simp only [ep,g,map_prod,map_sub,map_one,map_pow]
  change (4:ℤ) ∣ coeff (4*n+1) (pref N * mockB N u)
  rw [(cut_iff N _ _).mp he (4*n+1) (by unfold N; omega),coeff_mul]
  apply dvd_sum
  intro z hz
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  by_cases b : 4 ∣ z.1
  · have t := lbFour N (z.2/4) (by unfold N; omega)
    rw [show 4*(z.2/4)+1=z.2 by omega] at t
    exact dvd_mul_of_dvd_right t _
  rw [hg,coeff_expand_of_not_dvd 4 (by decide) _ b,zero_mul]
  exact dvd_zero _

open OmegaZagierCount (signed correction)
namespace LimitingEight.Zagier
open PowerSeries Finset TwoColorCount TwoColorGauss

open OmegaOdd (cut cut_iff eulerEven evenProd cut_prod ws)
noncomputable section
open scoped Classical

private def T (K : ℕ) : PS := ep X 4 K ^ 2 * ws

private lemma product (K : ℕ) : positive K * evenProd K = ep (X:PS) 4 K := by
  unfold positive evenProd ep
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show 4*(i+1)= (2*i+2)*2 by omega,pow_mul,show 2*i+1+1=2*i+2 by omega]
  ring

private lemma cutT (K n : ℕ) (hn : n ≤ K) :
    cut n (T K) = cut n (tri n * (eulerEven * ws)) := by
  have e : cut n (ep (X:PS) 4 K) = cut n (ep (X:PS) 4 n) := by
    simp only [ep,map_prod,map_sub,map_one,map_pow]
    symm
    refine prod_subset (range_mono hn) ?_
    intro i _ hi
    have := mt mem_range.mpr hi
    rw [OmegaOdd.nil_ge _ (OmegaOdd.cut_nil n) (by omega : n < 4*(i+1)),sub_zero]
  rw [T,map_mul,map_pow,e,← product,map_mul,map_mul _ (tri _),gaussCut,
    map_mul _ eulerEven,cut_prod,map_mul,map_pow]
  ring

private theorem coeffT (K n : ℕ) (hn : n ≤ K) (hk : n%4=2) :

    coeff n (T K) = 2 * signed n := by
  rw [(cut_iff _ _ _).mp (cutT K n hn) n le_rfl,tri,sum_mul,map_sum,signed,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [row n i (by omega),mul_sum]
  simp only [mul_assoc]
end
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset PowerSeries

open OmegaOdd (cut cut_nil cut_iff ws)
noncomputable section

private def lam (K : ℕ) : PS := ∑ i ∈ range (K+1), ∑ j ∈ range (K+1),
  (X:PS)^(4*((i+1)*(j+1)))
private def L (K : ℕ) : PS := ∏ i ∈ range (K+1),
  (1+2*∑ j ∈ range (K+1), (X:PS)^(4*((i+1)*(j+1))))

private lemma lamCoeff (K : ℕ) (hk : K%4=2) :
    coeff K (lam K * T (K+1)) = 2*correction K := by
  simp only [lam,sum_mul,map_sum,OmegaZagierCount.correction,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [coeff_X_pow_mul']
  split
  · rw [coeffT _ _ (by omega) (by omega)]
  · rw [mul_zero]

set_option maxHeartbeats 800000 in
private lemma linear (K : ℕ) : ∃ e : PS, L K = 1+2*lam K+4*expand 4 (by decide) e := by
  obtain ⟨e,he⟩ := linearProd (fun i => ∑ j ∈ range (K+1), (X:PS)^((i+1)*(j+1))) (K+1)
  refine ⟨e,?_⟩
  have h := congrArg (expand 4 (by decide) (R:=ℤ)) he
  simp only [map_prod,map_add,map_one,map_mul,map_ofNat,map_sum,map_pow,expand_X,← pow_mul] at h
  unfold L lam
  exact h

private lemma errorEven (K : ℕ) (hk : K%4=2) (e : PS) :
    (2:ℤ) ∣ coeff K (expand 4 (by decide) e * T (K+1)) := by
  rw [coeff_mul]
  apply dvd_sum
  intro z hz
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  by_cases a : 4 ∣ z.1
  · rw [coeffT _ _ (by omega) (by omega)]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [coeff_expand_of_not_dvd 4 (by decide) _ a,zero_mul]
  exact dvd_zero _

private theorem normalized (K : ℕ) (hk : K%8=6) :
    (8:ℤ) ∣ coeff K (L K * T (K+1)) := by
  obtain ⟨e,he⟩ := linear K
  have h := errorEven K (by omega) e

  have a := OmegaZagierCount.result (K/8)
  rw [show 8*(K/8)+6=K by omega] at a
  rw [he,add_mul,add_mul,one_mul,mul_assoc,mul_assoc,show (2:PS)=C (2:ℤ) by simp,
    show (4:PS)=C (4:ℤ) by simp,map_add,map_add,coeff_C_mul,coeff_C_mul,
    lamCoeff K (by omega),coeffT _ _ (by omega) (by omega)]
  omega
end
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset PowerSeries

open OmegaOdd (cut cut_nil cut_iff ws)
noncomputable section

private lemma normalizedCut (K : ℕ) :
    cut K (L K * T (K+1)) = cut K (ep X 8 (K+1) * ws) := by
  let x := cut K (X:PS)
  have hx : (x^4)^(K+1)=0 := by
    rw [← pow_mul,mul_comm,pow_mul]
    simp [x,cut_nil]
  have h : cut K (L K) * cut K (ep (X:PS) 4 (K+1)) = cut K (pp X 4 (K+1)) := by
    simp only [L,ep,pp,map_prod,map_add,map_sub,map_one,map_mul,map_ofNat,map_sum,map_pow]
    have a := lampMany (x^4) hx (K+1) le_rfl
    simpa only [ep,pp,x,one_mul,← pow_mul] using a
  rw [T,map_mul,map_mul,map_pow,sq,← mul_assoc,← mul_assoc,h,← map_mul,epDouble,map_mul]

private theorem coeffEight (K n : ℕ) (hn : n ≤ K) (hk : n%8=6) :
    (8:ℤ) ∣ coeff n (ep X 8 (K+1) * ws) := by
  have h : cut n (ep X 8 (K+1) * ws) = cut n (L n * T (n+1)) := by
    rw [normalizedCut,map_mul,map_mul]
    congr 1
    simp only [ep,map_prod,map_sub,map_one,map_pow]
    symm
    refine prod_subset (range_mono (by omega)) ?_
    intro i _ hi
    have := mt mem_range.mpr hi
    rw [OmegaOdd.nil_ge _ (cut_nil n) (by omega : n < 8*(i+1)),sub_zero]
  rw [(cut_iff _ _ _).mp h n le_rfl]
  exact normalized n hk

private theorem omegaEight (K : ℕ) (hk : K%8=6) : (8:ℤ) ∣ coeff K ws := by
  let e : PS := ep X 1 (K+1)
  have u : e * invOne e = 1 := by
    apply mul_invOfUnit
    simp [e,ep,map_prod]
  have h : ep (X:PS) 8 (K+1) = expand 8 (by decide) e := by
    simp only [ep,e,map_prod,map_sub,map_one,map_pow,expand_X,one_mul,← pow_mul]
  have a : expand 8 (by decide) (invOne e) * (ep X 8 (K+1)*ws) = ws := by
    rw [h,← mul_assoc,← map_mul,mul_comm (invOne e),u,map_one,one_mul]
  rw [← a,coeff_mul]
  apply dvd_sum
  intro z hz
  have t := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  by_cases b : 8 ∣ z.1
  · exact dvd_mul_of_dvd_right (coeffEight K z.2 (by omega) (by omega)) _
  rw [coeff_expand_of_not_dvd 8 (by decide) _ b,zero_mul]
  exact dvd_zero _
end
end LimitingEight.Zagier

/- Apply the even-degree specialization of equation (4.1) in
Banerjee, Bringmann and El Bachraoui to the second residue class. -/
open LimitingTwoColorModFour (cCoeff)
open LimitingTwoColorModFour.TwoColorRamanujan (formula signedCoeff)
private theorem sixFormula (n : ℕ) : cCoeff (8*n+6) =
    2 * contribution (8*n+5) + OmegaOddModFour.omegaCoeff (8*n+6) := by
  have h := signedCoeff (8*n+5)
  have hp : (-1:ℤ)^(8*n+5+1) = 1 := by
    rw [show 8*n+5+1=2*(4*n+3) by omega,pow_mul]
    simp
  rw [hp,one_mul] at h
  rw [formula (8*n+5),sub_eq_add_neg,← h]
  rfl

/-- The second limiting two-color congruence of Andrews and El Bachraoui. -/
theorem result : ∀ n : ℕ, cCoeff (8*n+6) ≡ 0 [ZMOD 8] := by
  intro n
  have h := mainDiv (2*n+1)
  rw [show 4*(2*n+1)+1=8*n+5 by omega] at h
  have w : (8:ℤ) ∣ OmegaOddModFour.omegaCoeff (8*n+6) :=
    LimitingEight.Zagier.omegaEight _ (by omega)
  rw [Int.modEq_zero_iff_dvd,sixFormula]
  omega

end D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight
