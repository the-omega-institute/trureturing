/- GID: D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/BalaA135594/SecantDifferential
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact actual A135594 SecantDifferential link from the protected integer secant sequence. -/

import D5.S1.Recurrence.Periodic.SecantNumberPurePeriodRefutation
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S1.Recurrence.Periodic.BalaA135594.SecantDifferential
open Polynomial
open scoped BigOperators
open D5.S1.Recurrence.Periodic.SecantNumberPurePeriodRefutation

abbrev P := ℤ[X]

noncomputable def plusD (f : P) : P := X*f+(1+X^2)*derivative f

noncomputable def minusD (f : P) : P := -X*f+(1+X^2)*derivative f

noncomputable def plainD (f : P) : P := (1+X^2)*derivative f

noncomputable def secPoly : ℕ→P
  | 0 => 1
  | n+1 => plusD (secPoly n)

noncomputable def cosPoly : ℕ→P
  | 0 => 1
  | n+1 => minusD (cosPoly n)

theorem plainD_pair (f g : P) :
    plainD (f*g)=plusD f*g+f*minusD g := by
  simp [plainD,plusD,minusD,derivative_mul]
  ring

theorem plainD_nat_mul (c : ℕ) (f : P) : plainD ((c:P)*f)=(c:P)*plainD f := by
  simp [plainD,derivative_mul]
  ring

theorem plainD_sum {ι : Type*} (s : Finset ι) (f : ι→P) :
    plainD (∑ i ∈ s,f i)=∑ i ∈ s,plainD (f i) := by simp [plainD,Finset.mul_sum]

noncomputable def secCosConv (n : ℕ) : P :=
  ∑ k ∈ Finset.range (n+1), (n.choose k:P)*(secPoly (n-k)*cosPoly k)

theorem secCosConv_step (n : ℕ) : secCosConv (n+1)=plainD (secCosConv n) := by
  unfold secCosConv
  rw [plainD_sum]
  simp_rw [plainD_nat_mul,plainD_pair,←secPoly.eq_2,←cosPoly.eq_2,mul_add,Finset.sum_add_distrib]
  -- Reindex the two terms of the product rule using Pascal's identity.
  have hfirst :
      (∑ k ∈ Finset.range (n+1),(n.choose k:P)*(secPoly (n-k+1)*cosPoly k)) =
      (secPoly (n+1)*cosPoly 0)+
      ∑ k ∈ Finset.range (n+1),(n.choose (k+1):P)*(secPoly (n-k)*cosPoly (k+1)) := by
    rw [Finset.sum_range_succ' _ n,Finset.sum_range_succ _ n]
    simp
    rw [add_comm]
    apply congrArg (fun q:P=>secPoly (n+1)*cosPoly 0+q)
    apply Finset.sum_congr rfl
    intro k hk
    have h : k<n := Finset.mem_range.mp hk
    rw [show n-(k+1)+1=n-k by omega]
  rw [hfirst]
  rw [Finset.sum_range_succ' _ (n+1)]
  simp only [Nat.choose_zero_right,Nat.cast_one,tsub_zero,one_mul]
  -- Align Pascal coefficients before summation.
  rw [add_assoc,←Finset.sum_add_distrib]
  conv_lhs => rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.choose_succ_succ,Nat.cast_add,add_mul]
  simp [Nat.succ_sub_succ]
  ring

theorem secCosConv_zero (n : ℕ) (hn : 0<n) : secCosConv n=0 := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => rw [secCosConv_step]; simp [secCosConv,plainD,secPoly,cosPoly]
    | succ n ih => rw [secCosConv_step,ih (by omega)]; simp [plainD]

theorem cosPoly_even_odd (n : ℕ) :
    cosPoly (2*n)=C ((-1:ℤ)^n) ∧ cosPoly (2*n+1)= -X*C ((-1:ℤ)^n) := by
  induction n with
  | zero => simp [cosPoly,minusD]
  | succ n ih =>
    obtain ⟨he,ho⟩ := ih
    have he' : cosPoly (2*(n+1))=C ((-1:ℤ)^(n+1)) := by
      rw [show 2*(n+1)=2*n+1+1 by omega,cosPoly,ho]
      simp only [minusD,derivative_mul,derivative_X,derivative_C,mul_zero,add_zero,neg_mul,one_mul,pow_succ,map_mul,map_neg,map_one]
      ring
    have ho' : cosPoly (2*(n+1)+1)= -X*C ((-1:ℤ)^(n+1)) := by
      rw [cosPoly,he']
      simp [minusD]
    exact ⟨he',ho'⟩

noncomputable def secEven (n : ℕ) : ℤ := (secPoly (2*n)).eval 0

theorem cosPoly_eval_zero_even (n : ℕ) : (cosPoly (2*n)).eval 0=(-1:ℤ)^n := by rw [(cosPoly_even_odd n).1]; simp

theorem cosPoly_eval_zero_odd (n : ℕ) : (cosPoly (2*n+1)).eval 0=0 := by rw [(cosPoly_even_odd n).2]; simp

theorem secCosConv_eval_even (m : ℕ) :
    (secCosConv (2*m)).eval 0 =
      ∑ i ∈ Finset.range (m+1),(Nat.choose (2*m) (2*i):ℤ)*secEven (m-i)*(-1:ℤ)^i := by
  classical
  unfold secCosConv
  simp only [eval_finsetSum,eval_mul,eval_natCast]
  calc
    _ = ∑ i ∈ (Finset.range (2*m+1)).filter Even,(Nat.choose (2*m) i:ℤ)*(secPoly (2*m-i)).eval 0*(cosPoly i).eval 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases he : Even i
      · simp [he,mul_assoc]
      · obtain ⟨t,ht⟩ := Nat.not_even_iff_odd.mp he
        rw [ht,cosPoly_eval_zero_odd]
        simp
    _ = _ := by
      symm
      apply Finset.sum_bij (fun i _=>2*i)
      · intro i hi
        rw [Finset.mem_filter,Finset.mem_range]
        constructor
        · have h : i<m+1 := Finset.mem_range.mp hi
          omega
        · exact ⟨i,by ring⟩
      · intro i hi j hj h
        omega
      · intro j hj
        obtain ⟨hj',he⟩ := Finset.mem_filter.mp hj
        refine ⟨j/2,Finset.mem_range.mpr (by have h := Finset.mem_range.mp hj'; omega),?_⟩
        rw [Nat.even_iff] at he
        omega
      · intro i hi
        have h : i≤m := by simpa using hi
        rw [secEven,cosPoly_eval_zero_even,show 2*m-2*i=2*(m-i) by omega]

theorem secEven_recurrence (n : ℕ) : secEven (n+1)=
    ∑ j : Fin (n+1),(-1:ℤ)^(j.val+2)*(Nat.choose (2*(n+1)) (2*(j.val+1)):ℤ)*secEven (n-j.val) := by
  have H := secCosConv_eval_even (n+1)
  rw [secCosConv_zero _ (by omega),eval_zero,Finset.sum_range_succ' _ (n+1)] at H
  simp only [Nat.mul_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,pow_zero,mul_one] at H
  rw [add_comm] at H
  have he : secEven (n+1)= -∑ i ∈ Finset.range (n+1),(Nat.choose (2*(n+1)) (2*(i+1)):ℤ)*secEven (n+1-(i+1))*(-1:ℤ)^(i+1) :=
    eq_neg_of_add_eq_zero_left H.symm
  rw [he,←Finset.sum_neg_distrib,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.succ_sub_succ,pow_succ]
  ring

theorem actual_secant_differential (n : ℕ) : secEven n=a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [secEven,secPoly,a_recurrence.1]
    | succ n =>
      rw [secEven_recurrence,a_recurrence.2]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih _ (by omega)]

noncomputable def D : Module.End ℤ P where
  toFun := plusD
  map_add' f g := by simp [plusD,mul_add]; ring
  map_smul' c f := by simp [plusD,smul_eq_C_mul,derivative_mul]; ring

noncomputable def T {R : Type*} [CommRing R] : Module.End R R[X] where
  toFun f := X^2*f+2*X*(1+X^2)*derivative f+(1+X^2)^2*hasseDeriv 2 f
  map_add' f g := by simp [mul_add,map_add]; ring
  map_smul' c f := by
    have H : hasseDeriv 2 (C c*f)=C c*hasseDeriv 2 f := by rw [←smul_eq_C_mul,map_smul,smul_eq_C_mul]
    simp [smul_eq_C_mul,derivative_mul,H]; ring

theorem T_apply {R : Type*} [CommRing R] (f : R[X]) :
    T f=X^2*f+2*X*(1+X^2)*derivative f+(1+X^2)^2*hasseDeriv 2 f := rfl

theorem D_pow_secPoly (n : ℕ) : (D^n) 1=secPoly n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    rfl

theorem derivative_two (f : P) : derivative (derivative f)=2*hasseDeriv 2 f := by
  have H := congrFun (factorial_smul_hasseDeriv (R:=ℤ) (k:=2)) f
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,LinearMap.smul_apply] at H
  norm_num at H
  simpa [nsmul_eq_mul] using H.symm

theorem D_square_sub_one :
    D^2-1=(2:Module.End ℤ P)*T := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.sub_apply,pow_two,Module.End.mul_apply,Module.End.one_apply,Module.End.mul_apply]
  change D (D f)-f=(2:ℕ) • T f
  rw [nsmul_eq_mul]
  change plusD (plusD f)-f=2*T f
  simp only [plusD,T_apply,derivative_add,derivative_mul,derivative_X,derivative_one,
    derivative_pow, Nat.cast_ofNat,one_mul,zero_add,derivative_two,map_ofNat]
  ring

end D5.S1.Recurrence.Periodic.BalaA135594.SecantDifferential
