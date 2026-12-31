/- GID: D5/S1/Recurrence/Periodic/BalaA135594/DyadicPeriods
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/BalaA135594/DyadicPeriods
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete all powers-of-two least-period theorem for the exact integral A135594 operator using characteristic-two Hasse involution and universal polynomial power lifting. -/

import D5.S1.Recurrence.Periodic.BalaA135594.IntegralTransform
import Mathlib.Tactic.NoncommRing

namespace D5.S1.Recurrence.Periodic.BalaA135594.DyadicPeriods
open Polynomial
open scoped BigOperators
open D5.S1.Recurrence.Periodic.BalaA135594.SecantDifferential
open D5.S1.Recurrence.Periodic.BalaA135594.IntegralTransform
open D5.S1.Recurrence.Periodic.SecantNumberPurePeriodRefutation
open D5.S1.Recurrence.Periodic.BalaA135594.OddModes

abbrev P2 := (ZMod 2)[X]

theorem T_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (p : R[X]) :
    (T p).map f=T (p.map f) := by
  simp only [T_apply,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_ofNat,Polynomial.derivative_map,hasseDeriv_map]

theorem H2_mul {R : Type*} [CommRing R] (f g : R[X]) :
    hasseDeriv 2 (f*g)=f*hasseDeriv 2 g+hasseDeriv 1 f*hasseDeriv 1 g+hasseDeriv 2 f*g := by
  rw [hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem mod2_two_zero : (2:P2)=0 := by
  rw [←C_ofNat,show (2:ZMod 2)=0 by decide,C_0]

theorem T_mod2_formula (f : P2) :
    T f=X^2*f+(1+X^4)*hasseDeriv 2 f := by
  simp only [T_apply,mod2_two_zero,zero_mul,add_zero]
  have h : (1+X^2:P2)^2=1+X^4 := by linear_combination (X^2:P2)*mod2_two_zero
  rw [h]

theorem H1_X2_mod2 : hasseDeriv 1 (X^2:P2)=0 := by
  rw [hasseDeriv_one',derivative_X_pow]
  norm_num
  decide

theorem H2_X2_mod2 : hasseDeriv 2 (X^2:P2)=1 := by
  rw [X_pow_eq_monomial,hasseDeriv_monomial]
  norm_num [Nat.choose_eq_factorial_div_factorial,show (6:ZMod 2)=0 by decide]

theorem H1_X4_mod2 : hasseDeriv 1 (X^4:P2)=0 := by
  rw [hasseDeriv_one',derivative_X_pow]
  norm_num
  decide

theorem H2_X4_mod2 : hasseDeriv 2 (X^4:P2)=0 := by
  rw [X_pow_eq_monomial,hasseDeriv_monomial]
  norm_num
  decide

theorem H2_squared_mod2 (f : P2) : hasseDeriv 2 (hasseDeriv 2 f)=0 := by
  have H := LinearMap.congr_fun (hasseDeriv_comp (R:=ZMod 2) 2 2) f
  simp only [LinearMap.comp_apply,LinearMap.smul_apply] at H
  have h6 : (6:P2)=0 := by rw [←C_ofNat,show (6:ZMod 2)=0 by decide,C_0]
  norm_num [Nat.choose_eq_factorial_div_factorial,nsmul_eq_mul] at H
  rw [h6,zero_mul] at H
  exact H

theorem T_mod2_involution (f : P2) : T (T f)=f := by
  rw [T_mod2_formula,T_mod2_formula]
  rw [map_add,H2_mul,H2_mul,H1_X2_mod2,H2_X2_mod2]
  simp only [map_add,H1_X4_mod2,H2_X4_mod2,hasseDeriv_apply_one 1 (by decide : 0<1),
    hasseDeriv_apply_one 2 (by decide : 0<2),zero_mul,add_zero,one_mul,H2_squared_mod2,mul_zero]
  linear_combination ((X^2+X^6)*hasseDeriv 2 f+X^4*f)*mod2_two_zero

theorem T_square_diff_even (f : P) : C (2:ℤ) ∣ T (T f)-f := by
  let red : ℤ →+* ZMod 2 := Int.castRingHom _
  have H : (T (T f)-f).map red=0 := by rw [Polynomial.map_sub,T_map,T_map,T_mod2_involution,sub_self]
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have h := congrArg (fun g:P2=>g.coeff i) H
  rw [coeff_map,coeff_zero] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h

noncomputable def halfDiff (f : P) : P := Classical.choose (T_square_diff_even f)

theorem halfDiff_spec (f : P) : C (2:ℤ)*halfDiff f=T (T f)-f :=
  (Classical.choose_spec (T_square_diff_even f)).symm

noncomputable def U : E where
  toFun := halfDiff
  map_add' f g := by
    apply mul_left_cancel₀ (show (C (2:ℤ):P)≠0 by simp)
    rw [halfDiff_spec,mul_add,halfDiff_spec,halfDiff_spec,map_add,map_add]
    ring
  map_smul' c f := by
    apply mul_left_cancel₀ (show (C (2:ℤ):P)≠0 by simp)
    change C (2:ℤ)*halfDiff (c • f)=C (2:ℤ)*(c • halfDiff f)
    rw [halfDiff_spec,show C (2:ℤ)*(c • halfDiff f)=c • (C (2:ℤ)*halfDiff f) by
      rw [smul_eq_C_mul,smul_eq_C_mul]; ring,halfDiff_spec,map_smul,map_smul,smul_sub]

theorem T_square_equals : (T:E)^2=1+2*U := by
  apply LinearMap.ext
  intro f
  rw [pow_two,Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply]
  change T (T f)=f+(2:ℕ) • halfDiff f
  rw [nsmul_eq_mul]
  change T (T f)=f+C (2:ℤ)*halfDiff f
  rw [halfDiff_spec]
  ring

theorem universal_dyadic_power (m : ℕ) :
    ∃ v : P, (1+2*X:P)^(2^m:ℕ)=1+(2:P)^(m+1)*v := by
  induction m with
  | zero =>
    refine ⟨X,?_⟩
    norm_num
  | succ m ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+(2:P)^m*v^2,?_⟩
    rw [Nat.pow_succ,pow_mul,hv]
    simp only [pow_succ (2:P)]
    ring

theorem universal_dyadic_half_power (m : ℕ) :
    ∃ w : P, (1+2*X:P)^(2^(m+1):ℕ)=
      1+(2:P)^(m+2)*(X+X^2)+(2:P)^(m+3)*w := by
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    norm_num
    ring
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+(2:P)^m*(X+X^2)^2+(2:P)^(m+2)*(X+X^2)*w+(2:P)^(m+2)*w^2,?_⟩
    rw [show 2^(m+1+1)=2^(m+1)*2 by rw [Nat.pow_succ],pow_mul,hw]
    simp only [pow_succ (2:P)]
    ring

noncomputable def evalU : P →+* E :=
  Polynomial.eval₂RingHom' (Int.castRingHom E) U (fun _z=>Commute.intCast_left)

theorem evalU_base : evalU (1+2*X)= (T:E)^2 := by
  rw [T_square_equals]
  simp [evalU,Polynomial.eval₂RingHom']

theorem T_dyadic_power (m : ℕ) :
    ∃ v : E, (T:E)^(2^(m+1):ℕ)=1+(2:E)^(m+1)*v := by
  obtain ⟨v,hv⟩ := universal_dyadic_power m
  refine ⟨evalU v,?_⟩
  have H := congrArg evalU hv
  rw [map_pow,evalU_base,map_add,map_one,map_mul,map_pow,map_ofNat,←pow_mul] at H
  rw [show (2:ℕ)*2^m=2^(m+1) by rw [Nat.pow_succ,mul_comm]] at H
  exact H

theorem T_dyadic_half_power (m : ℕ) :
    ∃ w : E, (T:E)^(2^(m+2):ℕ)=
      1+(2:E)^(m+2)*(U+U^2)+(2:E)^(m+3)*w := by
  obtain ⟨w,hw⟩ := universal_dyadic_half_power m
  refine ⟨evalU w,?_⟩
  have H := congrArg evalU hw
  rw [map_pow,evalU_base,map_add,map_add,map_one,map_mul,map_pow,map_ofNat,map_add,map_pow,map_mul,map_pow,map_ofNat,←pow_mul] at H
  have hX : evalU X=U := by simp [evalU,Polynomial.eval₂RingHom']
  rw [hX] at H
  rw [show (2:ℕ)*2^(m+1)=2^(m+2) by rw [show m+2=(m+1)+1 by omega,Nat.pow_succ]; ring] at H
  exact H

theorem bala_dyadic_period (m n : ℕ) :
    (balaInteger (n+2^(m+1)):ZMod (2^(m+1)))=(balaInteger n:ZMod (2^(m+1))) := by
  obtain ⟨v,hv⟩ := T_dyadic_power m
  unfold balaInteger
  rw [show n+2^(m+1)=2^(m+1)+n by omega,pow_add (T:E),hv,add_mul,one_mul,LinearMap.add_apply,eval_add]
  have hx : (2:E)^(m+1)=((2^(m+1):ℕ):E) := by push_cast; rfl
  rw [hx,mul_assoc,Module.End.mul_apply,Module.End.natCast_apply,nsmul_eq_mul,eval_mul,eval_natCast]
  push_cast
  have h0 : (2:ZMod (2^(m+1)))^(m+1)=0 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(m+1))
  simp [h0]

theorem bala_small_integer_values :
    balaInteger 1=0 ∧ balaInteger 2=1 ∧ balaInteger 3=6 ∧ balaInteger 5=1380 := by
  have a0 := a_recurrence.1
  have a1 : a 1=1 := by rw [a_recurrence.2]; norm_num [Fin.sum_univ_succ,a0]
  have a2 : a 2=5 := by rw [a_recurrence.2]; norm_num [Fin.sum_univ_succ,Nat.choose_eq_factorial_div_factorial,a0,a1]
  have a3 : a 3=61 := by rw [a_recurrence.2]; norm_num [Fin.sum_univ_succ,Nat.choose_eq_factorial_div_factorial,a0,a1,a2]
  have a4 : a 4=1385 := by rw [a_recurrence.2]; norm_num [Fin.sum_univ_succ,Nat.choose_eq_factorial_div_factorial,a0,a1,a2,a3]
  have a5 : a 5=50521 := by rw [a_recurrence.2]; norm_num [Fin.sum_univ_succ,Nat.choose_eq_factorial_div_factorial,a0,a1,a2,a3,a4]
  have H1 := bala_numerator_integral 1
  have H2 := bala_numerator_integral 2
  have H3 := bala_numerator_integral 3
  have H5 := bala_numerator_integral 5
  norm_num [balaNumerator,Finset.sum_range_succ,Nat.choose_eq_factorial_div_factorial,a0,a1,a2,a3,a4,a5] at H1 H2 H3 H5
  omega

theorem U_eval_constants :
    (U (T (1:P))).eval 0=3 ∧ (U (U (T (1:P)))).eval 0=342 := by
  have hU : (2:E)*U=(T:E)^2-1 := by rw [T_square_equals]; noncomm_ring
  have h1 : (2:E)*U*T=(T:E)^3-T := by rw [hU]; noncomm_ring
  have h2 : (4:E)*U^2*T=(T:E)^5-2*T^3+T := by
    have he : (4:E)*U^2=((2:E)*U)^2 := by noncomm_ring
    rw [he,hU]
    noncomm_ring
  have H1 := congrArg (fun F:E=> (F (1:P)).eval 0) h1
  have H2 := congrArg (fun F:E=> (F (1:P)).eval 0) h2
  have hv := bala_small_integer_values
  simp only [Module.End.mul_apply,LinearMap.sub_apply,eval_sub] at H1
  change (2 • U (T (1:P))).eval 0 = balaInteger 3-balaInteger 1 at H1
  simp only [nsmul_eq_mul,eval_mul,eval_natCast] at H1
  rw [hv.1,hv.2.2.1] at H1
  simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,eval_add,eval_sub,pow_two] at H2
  change (4 • U (U (T (1:P)))).eval 0 = balaInteger 5-(2 • (T^3) (1:P)).eval 0+balaInteger 1 at H2
  simp only [nsmul_eq_mul,eval_mul,eval_natCast] at H2
  change (4:ℤ)*(U (U (T (1:P)))).eval 0=balaInteger 5-2*balaInteger 3+balaInteger 1 at H2
  rw [hv.1,hv.2.2.1,hv.2.2.2] at H2
  omega

theorem bala_half_shift_large (m : ℕ) :
    (balaInteger (1+2^(m+2)):ZMod (2^(m+3)))=2^(m+2) := by
  obtain ⟨w,hw⟩ := T_dyadic_half_power m
  have hv := bala_small_integer_values
  obtain ⟨hu,hu2⟩ := U_eval_constants
  have H1 : ((T:E) (1:P)).eval 0=0 := by simpa [balaInteger] using hv.1
  have H2 : ((U+U^2) (T (1:P))).eval 0=345 := by
    rw [LinearMap.add_apply,pow_two,Module.End.mul_apply,eval_add,hu,hu2]
    decide
  unfold balaInteger
  rw [show 1+2^(m+2)=2^(m+2)+1 by omega,pow_add (T:E),hw,pow_one,add_mul,add_mul,one_mul,
    LinearMap.add_apply,LinearMap.add_apply,eval_add,eval_add,H1]
  have hx : (2:E)^(m+2)=((2^(m+2):ℕ):E) := by push_cast; rfl
  have hy : (2:E)^(m+3)=((2^(m+3):ℕ):E) := by push_cast; rfl
  rw [hx,hy]
  simp only [Module.End.mul_apply,Module.End.natCast_apply,nsmul_eq_mul,eval_mul,eval_natCast,H2]
  push_cast
  have h0 : (2:ZMod (2^(m+3)))^(m+3)=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(m+3))
  rw [h0,zero_mul,zero_add,add_zero]
  have h0' := h0
  have hpow : (2:ZMod (2^(m+3)))^(m+3)=(2:ZMod (2^(m+3)))^(m+2)*2 := by exact pow_succ _ _
  rw [hpow] at h0'
  linear_combination 172*h0'

theorem bala_half_shift_large_nonzero (m : ℕ) :
    (balaInteger (1+2^(m+2)):ZMod (2^(m+3)))≠(balaInteger 1:ZMod (2^(m+3)) ) := by
  rw [bala_half_shift_large,bala_small_integer_values.1,Int.cast_zero]
  intro h
  have hcast : ((2^(m+2):ℕ):ZMod (2^(m+3)))=0 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hle := Nat.le_of_dvd (by positivity : 0<2^(m+2)) hdiv
  rw [show m+3=m+2+1 by omega,pow_succ] at hle
  have hpos : 0<2^(m+2) := by positivity
  omega

theorem bala_dyadic_half_failure (m : ℕ) :
    (balaInteger (1+2^m):ZMod (2^(m+1)))≠(balaInteger 1:ZMod (2^(m+1))) := by
  cases m with
  | zero => norm_num [bala_small_integer_values.1,bala_small_integer_values.2.1]; decide
  | succ m =>
    cases m with
    | zero => norm_num [bala_small_integer_values.1,bala_small_integer_values.2.2.1]; decide
    | succ m => exact bala_half_shift_large_nonzero m

def PeriodFromOne {A : Type*} (f : ℕ→A) (d : ℕ) : Prop := ∀ n : ℕ, 1≤n → f (n+d)=f n

theorem period_from_one_multiple {A : Type*} (f : ℕ→A) (d t : ℕ) (h : PeriodFromOne f d) :
    PeriodFromOne f (d*t) := by
  intro n hn
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem period_from_one_sub {A : Type*} (f : ℕ→A) (a b : ℕ) (hab : a≤b)
    (ha : PeriodFromOne f a) (hb : PeriodFromOne f b) : PeriodFromOne f (b-a) := by
  intro n hn
  calc
    f (n+(b-a)) = f (n+(b-a)+a) := (ha _ (by omega)).symm
    _ = f (n+b) := by congr 1; omega
    _ = f n := hb n hn

theorem positive_least_period_divides {A : Type*} (f : ℕ→A) (q : ℕ) (hq : 0<q)
    (Hq : PeriodFromOne f q) :
    ∃ d : ℕ, 0<d ∧ PeriodFromOne f d ∧ (∀ e : ℕ, 0<e → PeriodFromOne f e → d≤e) ∧ d∣q := by
  classical
  have hExists : ∃ d : ℕ, 0<d ∧ PeriodFromOne f d := ⟨q,hq,Hq⟩
  let d := Nat.find hExists
  obtain ⟨hd,Hp⟩ := Nat.find_spec hExists
  have hmin (e : ℕ) (he : 0<e) (hper : PeriodFromOne f e) : d≤e := Nat.find_min' hExists ⟨he,hper⟩
  have hmul := period_from_one_multiple f d (q/d) Hp
  have hle : d*(q/d)≤q := Nat.mul_div_le _ _
  have hrem : PeriodFromOne f (q%d) := by
    have H := period_from_one_sub f (d*(q/d)) q hle hmul Hq
    have he := Nat.mod_add_div q d
    simpa [show q-d*(q/d)=q%d by omega] using H
  have hz : q%d=0 := by
    by_contra he
    exact (not_le_of_gt (Nat.mod_lt _ hd)) (hmin _ (Nat.pos_of_ne_zero he) hrem)
  exact ⟨d,hd,Hp,hmin,Nat.dvd_of_mod_eq_zero hz⟩

theorem bala_dyadic_least_period (m : ℕ) :
    PeriodFromOne (fun n=>(balaInteger n:ZMod (2^(m+1)))) (2^(m+1)) ∧
    ∀ d : ℕ, 0<d → PeriodFromOne (fun n=>(balaInteger n:ZMod (2^(m+1)))) d → 2^(m+1)≤d := by
  let q := 2^(m+1)
  let f := fun n=>(balaInteger n:ZMod q)
  have Hq : PeriodFromOne f q := fun n _ => bala_dyadic_period m n
  have hq : 0<q := by dsimp [q]; positivity
  obtain ⟨d,hd,Hd,Hmin,Hdiv⟩ := positive_least_period_divides f q hq Hq
  have hde : d=q := by
    obtain ⟨k,hk,hdk⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp Hdiv
    by_contra hne
    have hkne : k≠m+1 := by intro he; apply hne; simp [q,hdk,he]
    have hk' : k≤m := by omega
    have hdiv : d∣2^m := by rw [hdk]; exact pow_dvd_pow 2 hk'
    obtain ⟨t,ht⟩ := hdiv
    have H := period_from_one_multiple f d t Hd 1 (by decide)
    rw [←ht] at H
    exact bala_dyadic_half_failure m H
  exact ⟨Hq,fun e he He=>by change q≤e; rw [←hde]; exact Hmin e he He⟩

end D5.S1.Recurrence.Periodic.BalaA135594.DyadicPeriods
