/- GID: D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour
   mirror-E: none(waiver:external-partition-conjecture)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Intervals,mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset,mathlib/module/Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries,mathlib/module/Mathlib.Data.Int.ModEq,mathlib/module/Mathlib.FieldTheory.Finite.Basic,mathlib/module/Mathlib.Order.Filter.AtTopBot.Finset,mathlib/module/Mathlib.RingTheory.Ideal.Quotient.Defs,mathlib/module/Mathlib.RingTheory.Ideal.Span,mathlib/module/Mathlib.RingTheory.PowerSeries.Expand,mathlib/module/Mathlib.RingTheory.PowerSeries.Inverse,mathlib/module/Mathlib.Tactic.IntervalCases,mathlib/module/Mathlib.Tactic.Linarith,mathlib/module/Mathlib.Tactic.LinearCombination,mathlib/module/Mathlib.Tactic.Positivity,mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: A finite series transform and a fixed-point-free pairing prove the limiting congruence. -/

import D5.S3.Combinatorics.TwoColorPartition.OmegaOddModFour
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

/- Coefficient definitions adapted from the Lean4Human 9BF1 target (Apache-2.0).
https://github.com/lean4human/L4H-20261222-075320-9BF1-LimitingTwoColorPartitionSeriesCongruenceModuloFour/tree/13bb95ba408e1db252b3652f8e2ca969bd1b51be
The OmegaOdd lemmas adapt the finite Watson proof by AlyciaBHZ, reorganized and shortened here.
https://github.com/lean4human/L4H-20261222-075320-9BEF-MockThetaOmegaNotEventuallyPeriodicModuloOddPrimes/tree/072500dad99ce3703ff023131697af433be05c66/lean/proofs/proposition/Modules
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
The reduction follows Banerjee, Bringmann and El Bachraoui, arXiv:2604.02239, (4.1). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModFour

namespace OmegaOdd
open Finset PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℤ

private def cutIdeal (K : ℕ) : Ideal PS := Ideal.span {X^(K+1)}

private def cut (K : ℕ) := Ideal.Quotient.mk (cutIdeal K)

private lemma cutPower (N m : ℕ) (h : N < m) : (cut N (X : PS))^m = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow X h))

private def recip (i : ℕ) : PS := AndrewsElBachraouiDefs.geom (i+1)

private def wterm (i : ℕ) : PS := X^(2*i*(i+1)+1)*(∏ j ∈ range (i+1), recip (2*j))^2

end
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

-- Combine the finite form of (4.1) with divisibility of the mock theta contribution.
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
open OmegaOdd (cut)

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
    map_mul,map_mul,hm (X^(a+2+2*N)) (by rw [map_pow]; exact OmegaOdd.cutPower N _ (by omega)),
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
  exact OmegaOdd.cutPower N _ (by omega)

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
open OmegaOdd (cut)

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
    exact OmegaOdd.cutPower N _ (by omega)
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
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (cutFormula (m+1)))
  have t := PowerSeries.X_pow_dvd_iff.mp hd (m+1) (by omega)
  rw [map_sub,sub_eq_zero] at t
  rw [map_sum,show (X:PS) = X^1 from (pow_one _).symm,coeff_X_pow_mul,
    mul_assoc,two_mul,map_sub,map_add,← two_mul] at t
  exact t

end TwoColorRamanujan

namespace TwoColorRamanujan
open TwoColorHalf PowerSeries Finset
open OmegaOdd (wterm recip)

private lemma recipSign (i : ℕ) :
    (1 + (X:PS)^(1+2*i)) * rescale (-1:ℤ) (recip (2*i)) = 1 := by
  have hi : (1-X^(2*i+1))*recip (2*i) = 1 := by
    rw [mul_comm]
    exact AndrewsElBachraouiFiveReduction.geom_mul_one_sub _ (Nat.succ_pos _)
  have h := congrArg (rescale (-1:ℤ)) hi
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
    (-1:ℤ)^(m+1) * OmegaOddModFour.omegaCoeff (m+1) = -coeff m (negOmega (m+1)) := by
  have form (n : ℕ) : OmegaOddModFour.omegaCoeff n =
      ∑ i ∈ range (n+1), coeff n (wterm i) :=
    coeff_mk n (fun j => ∑ i ∈ range (j+1), coeff j (wterm i))
  rw [form]
  rw [mul_sum,negOmega,map_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [← coeff_rescale,signedTerm,map_neg,← coeff_X_pow_mul _ 1 m,pow_one]

private theorem fourFormula (n : ℕ) : cCoeff (8*n+4) =
      2 * coeff (8*n+3) (pref (8*n+4) * mockB (8*n+4) u) + OmegaOddModFour.omegaCoeff (8*n+4) := by
  have h := signedCoeff (8*n+3)
  have hp : (-1:ℤ)^(8*n+3+1) = 1 := by
    rw [show 8*n+3+1=2*(4*n+2) by omega,pow_mul]
    simp
  rw [hp,one_mul] at h
  rw [formula (8*n+3),sub_eq_add_neg,← h]

end TwoColorRamanujan

/-- The limiting series of Andrews and El Bachraoui vanishes modulo four at degrees 8n+4. -/
theorem result : ∀ n : ℕ, cCoeff (8 * n + 4) ≡ 0 [ZMOD 4] := by
  intro n
  apply TwoColorHalf.reduceFour n TwoColorRamanujan.u (-OmegaOddModFour.omegaCoeff (8*n+4))
  · rw [sub_neg_eq_add]; exact TwoColorRamanujan.fourFormula n
  · exact dvd_neg.mpr (OmegaOddModFour.result n)

end D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModFour
