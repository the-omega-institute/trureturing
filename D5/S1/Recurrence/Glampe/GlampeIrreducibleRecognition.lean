/- GID: D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeIrreducibleRecognition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual irreducible nonunit nontorsion gibonacci obstruction via quadratic conjugation, integral torsion trace and exact trace-recursion bounds. -/

import D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
import D5.S1.Recurrence.Glampe.GlampeCoefficientDescent
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.IntervalCases

namespace D5.S1.Recurrence.Glampe.GlampeIrreducibleRecognition
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
open D5.S1.Recurrence.Glampe.GlampeCoefficientDescent
open scoped BigOperators

theorem paired_monomials_independent {K : Type*} [Field K] [CharZero K] [StarRing K]
    (x y : K) (hstar : star x=y) (hx : x≠0) (hy : y≠0)
    (q : ℚ) (hq : 1<q) (hprod : x*y=(q:K))
    (hn : ∀ m : ℕ, 0<m → (x/y)^m≠1) :
    IndepBases x y := by
  intro i j i' j' h
  have h' := congrArg star h
  have hy' : star y=x := by rw [←hstar,star_star]
  simp only [star_mul,star_pow,hstar,hy'] at h'
  have htotal : i+j=i'+j' := by
    have hmul : (x*y)^(i+j)=(x*y)^(i'+j') := by
      rw [mul_pow,mul_pow,pow_add x,pow_add y,pow_add x,pow_add y]
      calc
        _ = (x^i*y^j)*(y^i*x^j) := by ring
        _ = (x^i'*y^j')*(y^i'*x^j') := by rw [h]; rw [mul_comm (y^i) (x^j),h',mul_comm (x^j') (y^i')]
        _ = _ := by ring
    rw [hprod] at hmul
    have hqpow : q^(i+j)=q^(i'+j') := by exact_mod_cast hmul
    exact (pow_right_injective₀ (by linarith : 0<q) (by linarith : q≠1)) hqpow
  have hno (u v u' v' : ℕ) (he : x^u*y^v=x^u'*y^v') (ht : u+v=u'+v')
      (hlt : u' < u) : False := by
    let m := u-u'
    have hm : 0<m := by dsimp [m]; omega
    have hi : u=u'+m := by dsimp [m]; omega
    have hj : v'=v+m := by dsimp [m]; omega
    rw [hi,hj,pow_add,pow_add] at he
    have hz : x^m=y^m := by
      apply mul_left_cancel₀ (pow_ne_zero u' hx)
      apply mul_left_cancel₀ (pow_ne_zero v hy)
      calc
        _ = x^u'*x^m*y^v := by ring
        _ = x^u'*(y^v*y^m) := he
        _ = _ := by ring
    exact hn m hm (by rw [div_pow,hz,div_self (pow_ne_zero _ hy)])
  have hie : i=i' := by
    by_contra hne
    by_cases hlt : i' < i
    · exact hno i j i' j' h htotal hlt
    · exact hno i' j' i j h.symm htotal.symm (by omega)
  exact ⟨hie,by omega⟩

def TraceRec {K : Type*} [Ring K] (t : K) : ℕ → K
  | 0 => 2
  | 1 => t
  | n+2 => t*TraceRec t (n+1)-TraceRec t n

theorem traceRec_pair {K : Type*} [Field K] (u v : K) (h : u*v=1) (n : ℕ) :
    TraceRec (u+v) n=u^n+v^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [TraceRec]; ring
  | one => simp [TraceRec]
  | more n hn hn1 =>
    simp only [TraceRec,hn,hn1]
    rw [pow_succ u n,pow_succ v n,pow_succ u (n+1),pow_succ v (n+1)]
    linear_combination ((u^n)+(v^n))*h

theorem traceRec_rat_cast {K : Type*} [Field K] [CharZero K] (t : ℚ) (n : ℕ) :
    (↑(TraceRec t n:ℚ):K)=TraceRec (t:K) n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [TraceRec]
  | one => simp [TraceRec]
  | more n hn hn1 =>
    simp [TraceRec,hn,hn1]

theorem traceRec_pos_strict (t : ℚ) (ht : 2<t) (n : ℕ) :
    2≤TraceRec t n ∧ TraceRec t n<TraceRec t (n+1) := by
  induction n with
  | zero => simp [TraceRec]; linarith
  | succ n hn =>
    obtain ⟨h₁,h₂⟩ := hn
    constructor
    · linarith
    · simp only [TraceRec]
      have hpos : 0<TraceRec t (n+1) := by linarith
      nlinarith [mul_pos (sub_pos.mpr ht) hpos]

theorem traceRec_pos_gt_two (t : ℚ) (ht : 2<t) (n : ℕ) (hn : 0<n) :
    2<TraceRec t n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨h1,h2⟩ := traceRec_pos_strict t ht m
  linarith

theorem traceRec_neg (t : ℚ) (n : ℕ) :
    TraceRec (-t) n=(-1:ℚ)^n*TraceRec t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [TraceRec]
  | one => simp [TraceRec]
  | more n hn hn1 =>
    simp only [TraceRec,hn,hn1,pow_succ]
    ring

theorem torsion_trace_bound {K : Type*} [Field K] [CharZero K]
    (z : K) (hz : z≠0) (t : ℚ) (ht : z+z⁻¹=(t:K))
    (n : ℕ) (hn : 0<n) (hp : z^n=1) :
    -2≤t ∧ t≤2 := by
  have hpair (m : ℕ) (hm : z^m=1) : TraceRec t m=2 := by
    have h := traceRec_pair z z⁻¹ (mul_inv_cancel₀ hz) m
    rw [ht,inv_pow,hm,inv_one] at h
    apply Rat.cast_injective (α:=K)
    rw [traceRec_rat_cast]
    norm_num
    rw [h]; ring
  constructor
  · by_contra h
    have ht' : 2< -t := by linarith
    have hp' : z^(2*n)=1 := by rw [Nat.mul_comm,pow_mul,hp,one_pow]
    have H := hpair (2*n) hp'
    have HH := traceRec_neg t (2*n)
    have he : Even (2*n) := ⟨n,by ring⟩
    rw [he.neg_one_pow,one_mul,H] at HH
    exact (ne_of_gt (traceRec_pos_gt_two (-t) ht' (2*n) (by omega))) HH
  · by_contra h
    exact (ne_of_gt (traceRec_pos_gt_two t (by linarith) n hn)) (hpair n hp)

theorem torsion_trace_integer {K : Type*} [Field K] [CharZero K]
    (z : K) (t : ℚ) (ht : z+z⁻¹=(t:K))
    (n : ℕ) (hn : 0<n) (hp : z^n=1) :
    ∃ m : ℤ, t=(m:ℚ) := by
  have hz1 : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hp]; exact isIntegral_one)
  have hz2 : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hn (by rw [inv_pow,hp,inv_one]; exact isIntegral_one)
  have h : IsIntegral ℤ (t:K) := ht ▸ hz1.add hz2
  obtain ⟨m,hm⟩ := (h.mem_range_ratCast_iff.mp ⟨t,rfl⟩)
  exact ⟨m,by exact_mod_cast hm.symm⟩

theorem ratio_torsion_recognition {K : Type*} [Field K] [CharZero K]
    (r s : ℤ) (hr : r≠0) (hs : s≠0) (hD : r^2+4*s≠0)
    (alpha beta : K) (ha : alpha≠0) (hb : beta≠0)
    (hadd : alpha+beta=(r:K)) (hprod : alpha*beta= -(s:K))
    (n : ℕ) (hn : 0<n) (hp : (alpha/beta)^n=1) :
    r^2= -s ∨ r^2= -2*s ∨ r^2= -3*s := by
  let z := alpha/beta
  let t : ℚ := (r:ℚ)^2/(-(s:ℚ))-2
  have htr : z+z⁻¹=(t:K) := by
    have hsK : (s:K)≠0 := Int.cast_ne_zero.mpr hs
    dsimp [z,t]
    push_cast
    rw [←hadd,←hprod]
    field_simp [ha,hb]
    ring
  obtain ⟨hl,hu⟩ := torsion_trace_bound z (div_ne_zero ha hb) t htr n hn hp
  obtain ⟨m,hm⟩ := torsion_trace_integer z t htr n hn hp
  have hml : -2≤m := by exact_mod_cast (show (-2:ℚ)≤(m:ℚ) by rw [←hm]; exact hl)
  have hmu : m≤2 := by exact_mod_cast (show (m:ℚ)≤2 by rw [←hm]; exact hu)
  have hrat : (r:ℚ)^2=(m+2:ℤ)*(-(s:ℚ)) := by
    have hsQ : (s:ℚ)≠0 := Int.cast_ne_zero.mpr hs
    dsimp [t] at hm
    have he : (r:ℚ)^2/(-(s:ℚ))=(m:ℚ)+2 := by linarith
    have he' := (div_eq_iff (neg_ne_zero.mpr hsQ)).mp he
    push_cast
    exact he'
  have hri : r^2=(m+2)*(-s) := by exact_mod_cast hrat
  interval_cases m
  · exfalso; apply hr; simpa using hri
  · exact Or.inl (by simpa using hri)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))
  · exact False.elim (hD (by linarith))

open QuadraticAlgebra

theorem irreducible_nonunit_nontorsion_no_multiplier {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (hr : r≠0) (hs : 2≤s.natAbs)
    (hD : ¬IsSquare ((r:ℚ)^2+4*(s:ℚ)))
    (hT : ¬(r^2= -s ∨ r^2= -2*s ∨ r^2= -3*s))
    (hab : a≠0 ∨ b≠0) (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2))
    (k : ℕ) (hk : 2≤k) : ¬Admits K a b r s k := by
  let : Fact (¬IsSquare (discr (s:ℚ) (r:ℚ))) := ⟨hD⟩
  let L := QuadraticAlgebra ℚ (s:ℚ) (r:ℚ)
  let alpha : L := omega
  let beta : L := star alpha
  have ha : alpha^2=(r:L)*alpha+(s:L) := by
    dsimp [alpha,L]
    ext <;> simp [pow_two,omega_mul_omega_eq_mk]
  have hb : beta^2=(r:L)*beta+(s:L) := by
    dsimp [beta,alpha,L]
    ext <;> simp [pow_two,omega,star_mk]
  have hadd : alpha+beta=(r:L) := by
    dsimp [alpha,beta,L]
    ext <;> simp [omega,star_mk]
  have hprod : alpha*beta= -(s:L) := by
    dsimp [alpha,beta,L]
    ext <;> simp [omega,star_mk]
  have hsn : s≠0 := by omega
  have hprod0 : alpha*beta≠0 := by rw [hprod]; exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hsn)
  have ha0 : alpha≠0 := fun h=>hprod0 (by simp [h])
  have hb0 : beta≠0 := fun h=>hprod0 (by simp [h])
  have hd : alpha≠beta := by
    intro h
    have hh := congrArg QuadraticAlgebra.im h
    simp [alpha,beta,L,omega,star_mk] at hh
    norm_num at hh
  have hD0 : r^2+4*s≠0 := by
    intro h
    apply hD
    have he : (r:ℚ)^2+4*(s:ℚ)=0 := by exact_mod_cast h
    rw [he]; exact ⟨0,by ring⟩
  have hnt (m : ℕ) (hm : 0<m) : (alpha^2/beta^2)^m≠1 := by
    intro he
    apply hT
    apply ratio_torsion_recognition r s hr hsn hD0 alpha beta ha0 hb0 hadd hprod (2*m) (by omega)
    rw [pow_mul,div_pow]
    exact he
  have hsq : (alpha^2)*(beta^2)=(↑((s:ℚ)^2):L) := by
    rw [←mul_pow,hprod,Rat.cast_pow,Rat.cast_intCast]
    ring
  have hq : (1:ℚ)<(s:ℚ)^2 := by
    have he : (1:ℤ)<s^2 := by
      have hcases : 2≤s ∨ s≤-2 := by omega
      rcases hcases with h|h <;> nlinarith
    exact_mod_cast he
  have hstar : star (alpha^2)=beta^2 := by
    change star (alpha^2)=(star alpha)^2
    exact star_pow alpha 2
  have hi := paired_monomials_independent (alpha^2) (beta^2) hstar
    (pow_ne_zero _ ha0) (pow_ne_zero _ hb0) ((s:ℚ)^2) hq hsq hnt
  intro H
  have HL : Admits L a b r s k := admits_field_of_rat a b r s k (admits_rat_of_field a b r s k H)
  exact actual_independent_roots_no_multiplier a b r s alpha beta ha hb hd hi hab hng k hk HL

end D5.S1.Recurrence.Glampe.GlampeIrreducibleRecognition
