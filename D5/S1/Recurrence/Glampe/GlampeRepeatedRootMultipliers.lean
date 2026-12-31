/- GID: D5/S1/Recurrence/Glampe/GlampeRepeatedRootMultipliers
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeRepeatedRootMultipliers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual gibonacci repeated-root and geometric multipliers classified by finite exponential-polynomial independence. -/

import D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace D5.S1.Recurrence.Glampe.GlampeRepeatedRootMultipliers
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open Polynomial
open scoped BigOperators

noncomputable def ShiftPoly {K : Type*} [Field K] (z v : K) (p : Polynomial K) : Polynomial K :=
  C v * p.comp (X+C 1)-C z*p

theorem shiftPoly_degree_le {K : Type*} [Field K] (z v : K) (p : Polynomial K) :
    (ShiftPoly z v p).natDegree ≤ p.natDegree := by
  unfold ShiftPoly
  apply le_trans (natDegree_sub_le _ _)
  apply max_le
  · have h := natDegree_comp_le (p:=p) (q:=X+C 1)
    rw [natDegree_X_add_C,mul_one] at h
    exact (natDegree_C_mul_le _ _).trans h
  · exact natDegree_C_mul_le _ _

theorem shiftPoly_top {K : Type*} [Field K] (z v : K) (p : Polynomial K) :
    (ShiftPoly z v p).coeff p.natDegree=(v-z)*p.leadingCoeff := by
  unfold ShiftPoly
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_natDegree]
  have h := coeff_comp_degree_mul_degree (p:=p) (q:=X+C 1) (by simp)
  simp only [natDegree_X_add_C,mul_one,leadingCoeff_X_add_C,one_pow,mul_one] at h
  rw [h]
  ring

theorem shiftPoly_nonzero {K : Type*} [Field K] (z v : K) (hne : v≠z)
    (p : Polynomial K) (hp : p≠0) : ShiftPoly z v p≠0 := by
  intro hz
  have h := shiftPoly_top z v p
  rw [hz,coeff_zero] at h
  exact (mul_ne_zero (sub_ne_zero.mpr hne) (leadingCoeff_ne_zero.mpr hp)) h.symm

theorem shiftPoly_self_drop {K : Type*} [Field K] (v : K) (p : Polynomial K)
    (hp : ShiftPoly v v p≠0) : (ShiftPoly v v p).natDegree < p.natDegree := by
  have hle := shiftPoly_degree_le v v p
  by_contra hn
  have he : (ShiftPoly v v p).natDegree=p.natDegree := by omega
  have h := shiftPoly_top v v p
  simp at h
  rw [←he, coeff_natDegree] at h
  exact hp (leadingCoeff_eq_zero.mp h)

theorem shiftPoly_zero {K : Type*} [Field K] (z v : K) : ShiftPoly z v 0=0 := by
  simp [ShiftPoly]

theorem shiftPoly_iterate_nonzero {K : Type*} [Field K] (z v : K) (hne : v≠z)
    (p : Polynomial K) (hp : p≠0) (n : ℕ) :
    (ShiftPoly z v)^[n] p≠0 := by
  induction n with
  | zero => simpa using hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact shiftPoly_nonzero z v hne _ ih

theorem shiftPoly_iterate_zero {K : Type*} [Field K] (z v : K) (n : ℕ) :
    (ShiftPoly z v)^[n] 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,shiftPoly_zero]

theorem shiftPoly_self_kill {K : Type*} [Field K] (v : K) (m : ℕ) (p : Polynomial K)
    (hp : p.natDegree < m) : (ShiftPoly v v)^[m] p=0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases hz : ShiftPoly v v p=0
    · rw [hz,shiftPoly_iterate_zero]
    · exact ih _ (lt_of_lt_of_le (shiftPoly_self_drop v p hz) (by omega))

theorem exp_poly_shift {K ι : Type*} [Field K] [CharZero K]
    (S : Finset ι) (v : ι→K) (p : ι→Polynomial K) (z : K)
    (H : ∀ n : ℕ, ∑ i ∈ S,(p i).eval (n:K)*(v i)^n=0) (n : ℕ) :
    ∑ i ∈ S,(ShiftPoly z (v i) (p i)).eval (n:K)*(v i)^n=0 := by
  calc
    _ = (∑ i ∈ S,(p i).eval ((n+1:ℕ):K)*(v i)^(n+1)) -
        z*(∑ i ∈ S,(p i).eval (n:K)*(v i)^n) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [ShiftPoly,eval_comp,Nat.cast_succ,pow_succ]
      ring
    _ = 0 := by rw [H,H,mul_zero,sub_zero]

theorem exp_poly_iterate {K ι : Type*} [Field K] [CharZero K]
    (S : Finset ι) (v : ι→K) (p : ι→Polynomial K) (z : K)
    (H : ∀ n : ℕ, ∑ i ∈ S,(p i).eval (n:K)*(v i)^n=0) (m n : ℕ) :
    ∑ i ∈ S,((ShiftPoly z (v i))^[m] (p i)).eval (n:K)*(v i)^n=0 := by
  induction m generalizing n with
  | zero => simpa using H n
  | succ m ih =>
    have h := exp_poly_shift S v (fun i => (ShiftPoly z (v i))^[m] (p i)) z ih n
    simpa only [Function.iterate_succ_apply'] using h

theorem exp_poly_independent {K ι : Type*} [Field K] [CharZero K] [DecidableEq ι]
    (S : Finset ι) (v : ι→K) (hv : Set.InjOn v (S:Set ι)) (hvn : ∀ i∈S,v i≠0)
    (p : ι→Polynomial K) (H : ∀ n : ℕ, ∑ i ∈ S,(p i).eval (n:K)*(v i)^n=0) :
    ∀ i∈S,p i=0 := by
  induction S using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a S ha ih =>
    have hvS : Set.InjOn v (S:Set ι) := fun i hi j hj h =>
      hv (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) h
    let m := (p a).natDegree+1
    let P (i : ι) := (ShiftPoly (v a) (v i))^[m] (p i)
    have hkill : P a=0 := shiftPoly_self_kill (v a) m (p a) (by dsimp [m]; omega)
    have HP (n : ℕ) : ∑ i ∈ S,(P i).eval (n:K)*(v i)^n=0 := by
      have h := exp_poly_iterate (insert a S) v p (v a) H m n
      change ∑ i ∈ insert a S,(P i).eval (n:K)*(v i)^n=0 at h
      simpa [Finset.sum_insert ha,hkill] using h
    have htail := ih hvS (fun i hi => hvn i (Finset.mem_insert_of_mem hi)) P HP
    have hzero (i : ι) (hi : i∈S) : p i=0 := by
      by_contra hn
      have hne : v i≠v a := by
        intro h
        have he := hv (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a S) h
        exact ha (he ▸ hi)
      exact shiftPoly_iterate_nonzero (v a) (v i) hne (p i) hn m (htail i hi)
    have hpa (n : ℕ) : (p a).eval (n:K)=0 := by
      have h := H n
      have ht : ∑ i ∈ S,(p i).eval (n:K)*(v i)^n=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hzero i hi, eval_zero,zero_mul]
      rw [Finset.sum_insert ha,ht,add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (hvn a (Finset.mem_insert_self a S)))
    have haz : p a=0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.infinite_of_injective_forall_mem (f := fun n:ℕ=>(n:K))
      · exact Nat.cast_injective
      · intro n; simpa using hpa n
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact haz
    · exact hzero i hi

theorem gib_repeated {K : Type*} [Field K] [CharZero K]
    (a b l : ℤ) (hl : l≠0) (n : ℕ) :
    (gib a b (2*l) (-(l^2)) n : K) =
      ((a:K)+((b:K)/(l:K)-(a:K))*(n:K))*(l:K)^n := by
  have hlK : (l:K)≠0 := Int.cast_ne_zero.mpr hl
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp
    field_simp
  | more n hn hn1 =>
    rw [gib_step,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_neg,Int.cast_pow,hn1,hn]
    simp only [Int.cast_ofNat,Nat.cast_add,Nat.cast_ofNat,pow_add,pow_one]
    ring

theorem natDegree_linear {K : Type*} [Field K] (a d : K) (hd : d≠0) :
    (C a+C d*X : Polynomial K).natDegree=1 := by
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,natDegree_C_mul hd,natDegree_X]; decide),natDegree_C_mul hd,natDegree_X]

theorem repeated_nonunit_no_multiplier {K : Type*} [Field K] [CharZero K]
    (a b l : ℤ) (hl : 2≤l.natAbs) (hngeo : b≠l*a) (k : ℕ) (hk : 2≤k) :
    ¬ Admits K a b (2*l) (-(l^2)) k := by
  have hl0 : l≠0 := by rintro rfl; simp at hl
  have hlK : (l:K)≠0 := Int.cast_ne_zero.mpr hl0
  let d : K := (b:K)/(l:K)-(a:K)
  have hd : d≠0 := by
    intro he
    have h := sub_eq_zero.mp he
    have h' := (div_eq_iff hlK).mp h
    apply hngeo
    have h'' : (b:K)=(l:K)*(a:K) := by simpa [mul_comm] using h'
    exact_mod_cast h''
  let z : K := (l:K)^2
  let P : Polynomial K := C (a:K)+C (2*d)*X
  let Q : Polynomial K := C (a:K)+C (2*d*(k:K))*X
  rintro ⟨c,mask,H⟩
  let p (i : Fin (k+1)) := C (c i)*P^i.val-(if i=Fin.last k then Q else 0)
  let v (i : Fin (k+1)) := z^i.val
  have hv : Set.InjOn v ((Finset.univ : Finset (Fin (k+1))) : Set (Fin (k+1))) := by
    intro i hi j hj h
    apply Fin.ext
    apply Int.pow_right_injective (a:=l^2) (by rw [Int.natAbs_pow]; exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hl 2))
    have h' : (((l^2:ℤ)^i.val:ℤ):K)=(((l^2:ℤ)^j.val:ℤ):K) := by
      simpa [v,z,Int.cast_pow] using h
    exact Int.cast_injective h'
  have hvn (i : Fin (k+1)) (_hi : i∈Finset.univ) : v i≠0 := pow_ne_zero _ (pow_ne_zero _ hlK)
  have HP (n : ℕ) : ∑ i ∈ Finset.univ,(p i).eval (n:K)*(v i)^n=0 := by
    have h := H (2*n)
    have he : Even (2*n) := ⟨n,by ring⟩
    simp only [he.neg_one_pow,ite_self,mul_one] at h
    rw [gib_repeated a b l hl0 (k*(2*n)),gib_repeated a b l hl0 (2*n)] at h
    have h' : ((a:K)+2*d*(k:K)*(n:K))*(z^k)^n =
        ∑ i, c i*(((a:K)+2*d*(n:K))*z^n)^i.val := by
      simp only [d,z]
      convert h using 1 <;> push_cast <;> rw [←pow_mul] <;> ring
    have hterm : (∑ i : Fin (k+1), (if i=Fin.last k then Q else 0).eval (n:K)*(v i)^n) =
        Q.eval (n:K)*(z^k)^n := by
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp [v]
      · intro i hi hne; simp [hne]
      · simp
    simp only [p,eval_sub,eval_mul,eval_C,eval_pow,sub_mul,Finset.sum_sub_distrib]
    rw [hterm]
    have heq : (∑ i : Fin (k+1), c i*(P.eval (n:K))^i.val*(v i)^n) =
        Q.eval (n:K)*(z^k)^n := by
      simp only [P,Q,eval_add,eval_mul,eval_C,eval_X,v]
      rw [h']
      apply Finset.sum_congr rfl
      intro i hi
      simp [mul_pow,←pow_mul,Nat.mul_comm n i.val]
      ring
    rw [heq,sub_self]
  have hz := exp_poly_independent Finset.univ v hv hvn p HP (Fin.last k) (by simp)
  have heq : C (c (Fin.last k))*P^k=Q := by
    apply sub_eq_zero.mp
    simpa [p] using hz
  have hP : P.natDegree=1 := natDegree_linear _ _ (mul_ne_zero (by norm_num) hd)
  have hkK : (k:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ : Q.natDegree=1 := natDegree_linear _ _ (mul_ne_zero (mul_ne_zero (by norm_num) hd) hkK)
  have hc : c (Fin.last k)≠0 := by
    intro hc
    rw [hc,C_0,zero_mul] at heq
    rw [←heq,natDegree_zero] at hQ
    omega
  have hdeg := congrArg Polynomial.natDegree heq
  rw [natDegree_C_mul hc,natDegree_pow,hP,hQ,mul_one] at hdeg
  omega

theorem linear_mask_admits {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (hk : 0<k) (c₀ c₁ : K) (e₀ e₁ : Bool)
    (H : ∀ n : ℕ, (gib a b r s (k*n):K) =
      c₀*(if e₀ then (-1:K)^n else 1)+c₁*(if e₁ then (-1:K)^n else 1)*(gib a b r s n:K)) :
    Admits K a b r s k := by
  refine ⟨fun i=> if i.val=0 then c₀ else if i.val=1 then c₁ else 0,
    fun i=>if i.val=0 then e₀ else e₁,?_⟩
  intro n
  rw [H n]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
  subst k
  rw [Nat.add_comm 1 m,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp

theorem parity_power {K : Type*} [Field K] (k n : ℕ) :
    (-1:K)^(k*n) = if Odd k then (-1:K)^n else 1 := by
  rw [pow_mul]
  by_cases h : Odd k
  · simp [h,h.neg_one_pow]
  · have he := Nat.not_odd_iff_even.mp h
    simp [h,he.neg_one_pow]

theorem repeated_unit_multiplier {K : Type*} [Field K] [CharZero K] (a b l : ℤ)
    (hl : l=1 ∨ l=-1) (k : ℕ) (hk : 0<k) :
    Admits K a b (2*l) (-(l^2)) k := by
  rcases hl with rfl|rfl
  · apply linear_mask_admits a b (2*1) (-(1^2)) k hk
      ((1-(k:K))*(a:K)) (k:K) false false
    intro n
    rw [gib_repeated a b 1 (by decide) (k*n),gib_repeated a b 1 (by decide) n]
    push_cast
    ring
  · apply linear_mask_admits a b (2*(-1)) (-((-1)^2)) k hk
      ((1-(k:K))*(a:K)) (k:K) (decide (Odd k)) (decide (Odd (k-1)))
    intro n
    simp only [decide_eq_true_eq,←parity_power]
    rw [gib_repeated a b (-1) (by decide) (k*n),gib_repeated a b (-1) (by decide) n]
    push_cast
    have hp : (-1:K)^((k-1)*n)*(-1:K)^n=(-1:K)^(k*n) := by
      rw [←pow_add]
      congr 1
      calc
        (k-1)*n+n=(k-1+1)*n := by ring
        _=k*n := by rw [Nat.sub_add_cancel (by omega)]
    rw [show (k:K)*(-1:K)^((k-1)*n)*(((a:K)+((b:K)/(-1)-(a:K))*(n:K))*(-1:K)^n)
      = (k:K)*(((a:K)+((b:K)/(-1)-(a:K))*(n:K)))*((-1:K)^((k-1)*n)*(-1:K)^n) by ring,hp]
    ring

theorem repeated_nongeometric_symbolic {K : Type*} [Field K] [CharZero K] (a b l : ℤ)
    (hl : l≠0) (hngeo : b≠l*a) (k : ℕ) (hk : 0<k) :
    Admits K a b (2*l) (-(l^2)) k ↔ k=1 ∨ l=1 ∨ l=-1 := by
  constructor
  · intro H
    by_cases h1 : k=1
    · exact Or.inl h1
    by_cases h2 : l=1 ∨ l=-1
    · exact Or.inr h2
    · have hl2 : 2≤l.natAbs := by omega
      exact False.elim (repeated_nonunit_no_multiplier a b l hl2 hngeo k (by omega) H)
  · rintro (rfl|hl')
    · apply monomialPattern_admits
      refine ⟨1,1,Or.inl rfl,?_⟩; intro n; simp
    · exact repeated_unit_multiplier a b l hl' k hk

theorem gib_geometric {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (ha : a≠0) (hgeom : b^2=r*a*b+s*a^2) (n : ℕ) :
    (gib a b r s n : K) = (a:K)*((b:K)/(a:K))^n := by
  have haK : (a:K)≠0 := Int.cast_ne_zero.mpr ha
  have hgeomK : (b:K)^2=(r:K)*(a:K)*(b:K)+(s:K)*(a:K)^2 := by exact_mod_cast hgeom
  let lam : K := (b:K)/(a:K)
  have hlam : lam^2=(r:K)*lam+(s:K) := by
    dsimp [lam]
    field_simp
    linear_combination hgeomK
  have H (n : ℕ) : (gib a b r s n : K)=(a:K)*lam^n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp [lam]
      field_simp
    | more n hn hn1 =>
      rw [gib_step,Int.cast_add,Int.cast_mul,Int.cast_mul,hn1,hn,pow_add lam n 1,pow_add lam n 2]
      rw [pow_one,hlam]
      ring
  exact H n

theorem geometric_all_multipliers {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (ha : a≠0) (hgeom : b^2=r*a*b+s*a^2) (k : ℕ) :
    Admits K a b r s k := by
  have haK : (a:K)≠0 := Int.cast_ne_zero.mpr ha
  apply monomialPattern_admits
  let c : K := (a:K)/(a:K)^k
  refine ⟨c,c,Or.inl rfl,?_⟩
  intro n
  rw [gib_geometric a b r s ha hgeom (k*n),gib_geometric a b r s ha hgeom n]
  simp only [ite_self,mul_pow,←pow_mul,Nat.mul_comm n k,c]
  field_simp

end D5.S1.Recurrence.Glampe.GlampeRepeatedRootMultipliers
