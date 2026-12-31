/- GID: D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeReciprocalMultipliers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Reciprocal actual gibonacci multiplier classification via isolated exponential leading and trailing coefficients and exact Dickson parity scaling. -/

import D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace D5.S1.Recurrence.Glampe.GlampeReciprocalMultipliers
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
open scoped BigOperators

theorem extreme_leading_isolated {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hx : 1<x) (hy : 0<y) (hxy : y<x) (k : ℕ) :
    Isolated (ExpPanel k) (ExpBase x y) ⟨k,k⟩ := by
  intro i hi h
  rcases i with ⟨i,j⟩
  have hmem := Finset.mem_sigma.mp hi
  have hj : j ≤ i := by simpa using hmem.2
  have hik : i ≤ k := by simpa using hmem.1
  have hx0 : 0<x := by linarith
  have hle : x^j*y^(i-j)≤x^i := by
    calc
      _ ≤ x^j*x^(i-j) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt hy) (le_of_lt hxy) _) (pow_nonneg (le_of_lt hx0) _)
      _ = x^i := by rw [←pow_add]; congr 1; omega
  simp only [ExpBase,Nat.sub_self,pow_zero,mul_one] at h
  have hie : i=k := by
    by_contra hn
    have hlt : i<k := by omega
    exact (not_lt_of_ge (h ▸ hle)) (pow_lt_pow_right₀ hx hlt)
  subst i
  have hje : j=k := by
    by_contra hn
    have hpos : k-j≠0 := by omega
    have hh : x^j*y^(k-j)<x^k := by
      calc
        _ < x^j*x^(k-j) := mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hxy (le_of_lt hy) hpos) (pow_pos hx0 _)
        _ = x^k := by rw [←pow_add]; congr 1; omega
    exact (ne_of_lt hh) h
  subst j
  rfl

theorem reciprocal_trailing_isolated {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hx : 1<x) (hxy : x*y=1) (k : ℕ) :
    Isolated (ExpPanel k) (ExpBase x y) ⟨k,0⟩ := by
  have hx0 : 0<x := by linarith
  have hy : y=x⁻¹ := by field_simp; linear_combination hxy
  have hy0 : 0<y := by rw [hy]; exact inv_pos.mpr hx0
  have hyx : y<x := by
    rw [hy]
    have h1 : x⁻¹<1 := by exact (inv_lt_one₀ hx0).2 hx
    linarith
  intro z hz h
  rcases z with ⟨i,j⟩
  have hmem := Finset.mem_sigma.mp hz
  have hj : j ≤ i := by simpa using hmem.2
  have hik : i ≤ k := by simpa using hmem.1
  have hm : (⟨i,i-j⟩ : Σ _ : ℕ,ℕ)∈ExpPanel k := by simp [ExpPanel,Finset.mem_sigma,hik]
  have heq : ExpBase x y ⟨i,i-j⟩=ExpBase x y ⟨k,k⟩ := by
    have hinv := congrArg Inv.inv h
    simp only [ExpBase,pow_zero,one_mul,Nat.sub_zero,Nat.sub_self,mul_one,mul_inv_rev] at hinv ⊢
    rw [←inv_pow,←inv_pow,←inv_pow,show y⁻¹=x by rw [hy,inv_inv],←hy] at hinv
    rw [show i-(i-j)=j by omega]
    simpa [mul_comm] using hinv
  have H := extreme_leading_isolated x y hx hy0 hyx k ⟨i,i-j⟩ hm heq
  have hi : i=k := congrArg Sigma.fst H
  subst i
  have hrem : k-j=k := by simpa using H
  have hj0 : j=0 := by omega
  subst j
  rfl

theorem reciprocal_power_panel_necessary {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CharZero K]
    (A B x y : K) (hA : A≠0) (hB : B≠0) (hx : 1<x) (hxy : x*y=1)
    (k : ℕ) (hk : 2≤k) (c : ℕ→K)
    (H : ∀ n : ℕ, A*(x^k)^n+B*(y^k)^n =
      ∑ i ∈ Finset.range (k+1),c i*(A*x^n+B*y^n)^i) :
    A^(k-1)=B^(k-1) := by
  have hx0 : 0<x := by linarith
  have hy : y=x⁻¹ := by field_simp; linear_combination hxy
  have hy0 : 0<y := by rw [hy]; exact inv_pos.mpr hx0
  have hyx : y<x := by
    rw [hy]
    have h1 : x⁻¹<1 := (inv_lt_one₀ hx0).2 hx
    linarith
  let p : Σ _ : ℕ, ℕ := ⟨k,k⟩
  let q : Σ _ : ℕ, ℕ := ⟨k,0⟩
  let d (z : Σ _ : ℕ, ℕ) := ExpCoeff A B c z-(if z=p then A else 0)-(if z=q then B else 0)
  have hp : p∈ExpPanel k := by simp [p,ExpPanel,Finset.mem_sigma]
  have hq : q∈ExpPanel k := by simp [q,ExpPanel,Finset.mem_sigma]
  have Hd (n : ℕ) : ∑ z ∈ ExpPanel k, d z*(ExpBase x y z)^n=0 := by
    have h := (H n).trans (panel_expand A B x y c k n)
    unfold d
    simp only [sub_mul,Finset.sum_sub_distrib]
    have hs₁ : (∑ z ∈ ExpPanel k, (if z=p then A else 0)*(ExpBase x y z)^n)=A*(x^k)^n := by
      rw [Finset.sum_eq_single p]
      · simp [p,ExpBase]
      · intro z hz hne; simp [hne]
      · simp [hp]
    have hs₂ : (∑ z ∈ ExpPanel k, (if z=q then B else 0)*(ExpBase x y z)^n)=B*(y^k)^n := by
      rw [Finset.sum_eq_single q]
      · simp [q,ExpBase]
      · intro z hz hne; simp [hne]
      · simp [hq]
    rw [hs₁,hs₂,←h]
    ring
  have hpzero := isolated_coeff_zero (ExpPanel k) (ExpBase x y) d p hp
      (extreme_leading_isolated x y hx hy0 hyx k) Hd
  have hqzero := isolated_coeff_zero (ExpPanel k) (ExpBase x y) d q hq
      (reciprocal_trailing_isolated x y hx hxy k) Hd
  have hpq : p≠q := by simp [p,q]; omega
  have h1 : c k*A^k=A := by
    apply sub_eq_zero.mp
    simpa [d,ExpCoeff,p,q,hpq] using hpzero
  have h2 : c k*B^k=B := by
    apply sub_eq_zero.mp
    simpa [d,ExpCoeff,p,q,Ne.symm hpq] using hqzero
  have h1' : c k*A^(k-1)=1 := by
    apply mul_right_cancel₀ hA
    rw [mul_assoc,←pow_succ,show k-1+1=k by omega,h1,one_mul]
  have h2' : c k*B^(k-1)=1 := by
    apply mul_right_cancel₀ hB
    rw [mul_assoc,←pow_succ,show k-1+1=k by omega,h2,one_mul]
  have hc : c k≠0 := by intro he; rw [he,zero_mul] at h1'; exact zero_ne_one h1'
  exact mul_left_cancel₀ hc (h1'.trans h2'.symm)

theorem actual_reciprocal_multiplier_necessary {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CharZero K]
    (a b r s : ℤ) (A B alpha beta : K)
    (hr : alpha^2=(r:K)*alpha+(s:K)) (hs : beta^2=(r:K)*beta+(s:K))
    (ha : (a:K)=A+B) (hb : (b:K)=A*alpha+B*beta)
    (hA : A≠0) (hB : B≠0) (hx : 1<alpha^2) (hxy : alpha^2*beta^2=1)
    (k : ℕ) (hk : 2≤k) (H : Admits K a b r s k) :
    A^(k-1)=B^(k-1) := by
  obtain ⟨c,mask,H⟩ := H
  let C : ℕ→K := fun i => if h : i<k+1 then c ⟨i,h⟩ else 0
  apply reciprocal_power_panel_necessary A B (alpha^2) (beta^2) hA hB hx hxy k hk C
  intro n
  have H' := H (2*n)
  have he : Even (2*n) := ⟨n,by ring⟩
  simp only [he.neg_one_pow,ite_self,mul_one] at H'
  rw [gib_binet_of_roots a b r s A B alpha beta hr hs ha hb (k*(2*n)),
      gib_binet_of_roots a b r s A B alpha beta hr hs ha hb (2*n)] at H'
  have hsum : ∑ i : Fin (k+1), c i*(A*alpha^(2*n)+B*beta^(2*n))^i.val =
      ∑ i ∈ Finset.range (k+1), C i*(A*alpha^(2*n)+B*beta^(2*n))^i := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [C,dite_eq_left i.isLt]
  rw [hsum] at H'
  simpa only [←pow_mul,Nat.mul_assoc,Nat.mul_left_comm k 2 n] using H'

open Polynomial

noncomputable def Dickson {K : Type*} [Field K] (q : K) : ℕ → Polynomial K
  | 0 => C 2
  | 1 => X
  | k+2 => X*Dickson q (k+1)-C q*Dickson q k

theorem dickson_eval {K : Type*} [Field K] (u v : K) (k : ℕ) :
    (Dickson (u*v) k).eval (u+v)=u^k+v^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Dickson]; ring
  | one => simp [Dickson]
  | more k hk hk1 =>
    simp only [Dickson,eval_sub,eval_mul,eval_X,eval_C,hk,hk1]
    rw [pow_succ u k,pow_succ v k,pow_succ,pow_succ v (k+1)]
    ring

theorem dickson_coeff_zero_high {K : Type*} [Field K] (q : K) (k i : ℕ) (hi : k < i) :
    (Dickson q k).coeff i=0 := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero => simp [Dickson,coeff_C,show i≠0 by omega]
  | one => simp [Dickson,coeff_X,show 1≠i by omega]
  | more k hk hk1 =>
    cases i with
    | zero => omega
    | succ i =>
      simp [Dickson,coeff_sub,coeff_X_mul,coeff_C_mul,hk (i+1) (by omega),hk1 i (by omega)]

theorem dickson_coeff_zero_parity {K : Type*} [Field K] (q : K) (k i : ℕ)
    (hi : k%2≠i%2) : (Dickson q k).coeff i=0 := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero => simp [Dickson,coeff_C,show i≠0 by omega]
  | one => simp [Dickson,coeff_X,show 1≠i by omega]
  | more k hk hk1 =>
    cases i with
    | zero => simp [Dickson,hk 0 (by omega)]
    | succ i =>
      simp [Dickson,coeff_sub,coeff_X_mul,coeff_C_mul,hk (i+1) (by omega),hk1 i (by omega)]

theorem dickson_coeff_scale {K : Type*} [Field K] (q t : K) (k i : ℕ) :
    (Dickson (q*t) k).coeff i=(Dickson q k).coeff i*t^((k-i)/2) := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero => simp [Dickson]
  | one => rw [show (1-i)/2=0 by omega]; simp [Dickson]
  | more k hk hk1 =>
    by_cases hh : k+2 < i
    · simp [dickson_coeff_zero_high _ _ _ hh]
    by_cases hp : (k+2)%2≠i%2
    · simp [dickson_coeff_zero_parity _ _ _ hp]
    cases i with
    | zero =>
      simp only [Dickson,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub]
      rw [hk 0]
      rw [show (k+2-0)/2=(k-0)/2+1 by omega,pow_succ]
      ring
    | succ i =>
      simp only [Dickson,coeff_sub,coeff_X_mul,coeff_C_mul]
      rw [hk1 i]
      by_cases hi : k < i + 1
      · rw [dickson_coeff_zero_high _ _ _ hi,dickson_coeff_zero_high _ _ _ hi]
        simp only [mul_zero,sub_zero]
        congr 2
        omega
      · rw [hk (i+1)]
        rw [show (k+2-(i+1))/2=(k+1-i)/2 by omega]
        rw [show (k+1-i)/2=(k-(i+1))/2+1 by omega,pow_succ]
        ring

theorem dickson_eval_panel {K : Type*} [Field K] (q x : K) (k : ℕ) :
    (Dickson q k).eval x = ∑ i : Fin (k+1),(Dickson q k).coeff i.val*x^i.val := by
  calc
    _ = ∑ i ∈ Finset.range (k+1),(Dickson q k).coeff i*x^i := by
      apply Polynomial.eval_eq_sum_range'
      apply Nat.lt_succ_of_le
      exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi=>dickson_coeff_zero_high q k i hi)
    _ = _ := by rw [←Fin.sum_univ_eq_sum_range]

theorem reciprocal_power_mask {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (z : K) (hz : z=1 ∨ z=-1) (m n : ℕ) :
    (z^n)^m = if z=-1 ∧ Odd m then (-1:K)^n else 1 := by
  rcases hz with rfl|rfl
  · have hn : (1:K)≠-1 := by norm_num
    simp [hn]
  · by_cases h : Odd m
    · rw [←pow_mul,Nat.mul_comm n m,pow_mul]; simp [h,h.neg_one_pow]
    · have he := Nat.not_odd_iff_even.mp h
      rw [←pow_mul,Nat.mul_comm n m,pow_mul]; simp [h,he.neg_one_pow]

theorem actual_reciprocal_multiplier_sufficient {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (A B alpha beta : K)
    (hr : alpha^2=(r:K)*alpha+(s:K)) (hs : beta^2=(r:K)*beta+(s:K))
    (ha : (a:K)=A+B) (hb : (b:K)=A*alpha+B*beta)
    (hA : A≠0) (hB : B≠0) (hu : alpha*beta=1 ∨ alpha*beta=-1)
    (k : ℕ) (hk : 0<k) (hpow : A^(k-1)=B^(k-1)) :
    Admits K a b r s k := by
  classical
  let d := (A^(k-1))⁻¹
  let c (i : Fin (k+1)) := d*(Dickson (A*B) k).coeff i.val
  let mask (i : Fin (k+1)) := decide (alpha*beta=-1 ∧ Odd ((k-i.val)/2))
  refine ⟨c, mask,?_⟩
  intro n
  have hmask (i : Fin (k+1)) :
      (if mask i then (-1:K)^n else 1)=((alpha*beta)^n)^((k-i.val)/2) := by
    simp only [mask,decide_eq_true_eq]
    exact (reciprocal_power_mask (alpha*beta) hu ((k-i.val)/2) n).symm
  let g : K := (gib a b r s n:K)
  change (gib a b r s (k*n):K)=∑ i,c i*(if mask i then (-1:K)^n else 1)*g^i.val
  simp only [c,hmask,mul_assoc]
  rw [←Finset.mul_sum]
  have hsum : (∑ i : Fin (k+1),(Dickson (A*B) k).coeff i.val*(((alpha*beta)^n)^((k-i.val)/2)*g^i.val)) =
      (Dickson ((A*B)*((alpha*beta)^n)) k).eval g := by
    rw [dickson_eval_panel]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dickson_coeff_scale (A*B) ((alpha*beta)^n),mul_assoc]
  rw [hsum]
  have hg : g=A*alpha^n+B*beta^n := gib_binet_of_roots a b r s A B alpha beta hr hs ha hb n
  rw [hg,show A*B*(alpha*beta)^n=(A*alpha^n)*(B*beta^n) by rw [mul_pow]; ring,dickson_eval]
  rw [gib_binet_of_roots a b r s A B alpha beta hr hs ha hb (k*n)]
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n k]
  rw [mul_add]
  have h1 : d*A^k=A := by
    dsimp [d]
    rw [show A^k=A^(k-1)*A by rw [←pow_succ]; congr 1; omega,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hA),one_mul]
  have h2 : d*B^k=B := by
    dsimp [d]
    rw [hpow,show B^k=B^(k-1)*B by rw [←pow_succ]; congr 1; omega,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hB),one_mul]
  rw [←mul_assoc,←mul_assoc,h1,h2]

theorem actual_reciprocal_multiplier_iff_of_roots {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CharZero K]
    (a b r s : ℤ) (alpha beta : K)
    (hr : alpha^2=(r:K)*alpha+(s:K)) (hs : beta^2=(r:K)*beta+(s:K))
    (hd : alpha≠beta) (hadd : alpha+beta=(r:K)) (hx : 1<alpha^2)
    (hu : alpha*beta=1 ∨ alpha*beta=-1)
    (hab : a≠0 ∨ b≠0) (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2))
    (k : ℕ) (hk : 2≤k) :
    Admits K a b r s k ↔ 2*b=r*a ∨ a=0 ∧ Odd k := by
  obtain ⟨A,B,ha,hb⟩ := binet_coefficients a b alpha beta hd
  obtain ⟨hA,hB⟩ := binet_coefficients_nonzero a b r s A B alpha beta hr hs ha hb hab hng
  have hxy : alpha^2*beta^2=1 := by
    rw [←mul_pow]
    rcases hu with h|h <;> norm_num [h]
  have hpow : Admits K a b r s k ↔ A^(k-1)=B^(k-1) :=
    ⟨actual_reciprocal_multiplier_necessary a b r s A B alpha beta hr hs ha hb hA hB hx hxy k hk,
    actual_reciprocal_multiplier_sufficient a b r s A B alpha beta hr hs ha hb hA hB hu k (by omega)⟩
  rw [hpow,pow_eq_pow_iff_of_ne_zero (show k-1≠0 by omega)]
  have hAB : A=B ↔ 2*b=r*a := by
    have hcalc : (A-B)*(alpha-beta)=2*(b:K)-(r:K)*(a:K) := by rw [ha,hb,←hadd]; ring
    constructor
    · intro h
      have hz : 2*(b:K)=(r:K)*(a:K) := by
        apply sub_eq_zero.mp
        rw [←hcalc,h,sub_self,zero_mul]
      exact_mod_cast hz
    · intro h
      have hz : 2*(b:K)=(r:K)*(a:K) := by exact_mod_cast h
      rw [hz,sub_self] at hcalc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcalc).resolve_right (sub_ne_zero.mpr hd))
  have hAB' : A= -B ↔ a=0 := by
    constructor
    · intro h
      have hz : (a:K)=0 := by rw [ha,h]; ring
      exact_mod_cast hz
    · intro h
      have hz : A+B=0 := by simpa [h] using ha.symm
      exact eq_neg_of_add_eq_zero_left hz
  have hpar : Even (k-1) ↔ Odd k := by
    rw [Nat.even_iff,Nat.odd_iff]
    omega
  rw [hAB,hAB',hpar]

end D5.S1.Recurrence.Glampe.GlampeReciprocalMultipliers
