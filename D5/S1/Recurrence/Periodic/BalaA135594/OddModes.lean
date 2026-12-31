/- GID: D5/S1/Recurrence/Periodic/BalaA135594/OddModes
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/BalaA135594/OddModes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact all odd-modulus finite modes of Bala A135594 from the actual secant recurrence, prime-power periods and modulus-25 pure-period refutation. -/

import D5.S1.Recurrence.Periodic.SecantNumberPurePeriodRefutation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace D5.S1.Recurrence.Periodic.BalaA135594.OddModes
open scoped BigOperators
open D5.S1.Recurrence.Periodic.SecantNumberPurePeriodRefutation

def binomialConv {R : Type*} [CommRing R] (f g : ℕ→R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n+1),(Nat.choose n i:R)*f i*g (n-i)

def expMode {R : Type*} [CommRing R] (c : R) (n : ℕ) : R := c^n

def oddAlternatingModes {R : Type*} [CommRing R] (q : ℕ) (n : ℕ) : R :=
  ∑ j ∈ Finset.range q,(-1:R)^j*(2*(j:R)+1)^n

theorem conv_exp_modes {R : Type*} [CommRing R] (c d : R) (n : ℕ) :
    binomialConv (expMode c) (expMode d) n=(c+d)^n := by
  rw [add_pow]
  unfold binomialConv expMode
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem conv_add_right {R : Type*} [CommRing R] (f g h : ℕ→R) (n : ℕ) :
    binomialConv f (fun i=>g i+h i) n=binomialConv f g n+binomialConv f h n := by
  simp [binomialConv,mul_add,Finset.sum_add_distrib]

theorem conv_odd_modes {R : Type*} [CommRing R] (q : ℕ) (c : R) (n : ℕ) :
    binomialConv (oddAlternatingModes q) (expMode c) n =
      ∑ j ∈ Finset.range q,(-1:R)^j*(2*(j:R)+1+c)^n := by
  unfold binomialConv oddAlternatingModes
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [expMode]
  ring

theorem alternating_telescoping {R : Type*} [CommRing R] (q : ℕ) (f : ℕ→R) :
    (∑ j ∈ Finset.range q,(-1:R)^j*(f (j+1)+f j)) =
      f 0-(-1:R)^q*f q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

theorem conv_odd_modes_cosh {R : Type*} [CommRing R] (q : ℕ) (n : ℕ)
    (hq : Odd q) (hchar : (q:R)=0) :
    binomialConv (oddAlternatingModes q) (fun i=>expMode (1:R) i+expMode (-1:R) i) n =
      2*expMode (0:R) n := by
  rw [conv_add_right,conv_odd_modes,conv_odd_modes,←Finset.sum_add_distrib]
  have heq : (∑ j ∈ Finset.range q,((-1:R)^j*(2*(j:R)+1+1)^n+(-1:R)^j*(2*(j:R)+1+(-1))^n)) =
      ∑ j ∈ Finset.range q,(-1:R)^j*((2*((j+1:ℕ):R))^n+(2*(j:R))^n) := by
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    rw [show 2*(j:R)+1+1=2*((j:R)+1) by ring,show 2*(j:R)+1+(-1)=2*(j:R) by ring]
    ring
  rw [heq,alternating_telescoping q (fun i=>(2*(i:R))^n)]
  simp [expMode,hchar,hq.neg_one_pow]
  ring

theorem conv_cosh_even {R : Type*} [CommRing R] (f : ℕ→R) (m : ℕ) :
    binomialConv f (fun i=>expMode (1:R) i+expMode (-1:R) i) (2*m) =
      2*(∑ i ∈ Finset.range (m+1),(Nat.choose (2*m) (2*i):R)*f (2*i)) := by
  classical
  unfold binomialConv
  calc
    _ = ∑ i ∈ (Finset.range (2*m+1)).filter Even, (Nat.choose (2*m) i:R)*f i*2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i≤2*m := by simpa using hi
      by_cases he : Even i
      · have h' : Even (2*m-i) := Nat.even_iff.mpr (by rw [Nat.even_iff] at he; omega)
        simp [he,expMode,h'.neg_one_pow]; ring
      · have ho : Odd i := Nat.not_even_iff_odd.mp he
        have h' : Odd (2*m-i) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
        simp [he,expMode,h'.neg_one_pow]
    _ = ∑ i ∈ Finset.range (m+1),(Nat.choose (2*m) (2*i):R)*f (2*i)*2 := by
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
      · intro i hi; rfl
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring

theorem secant_signed_step {R : Type*} [CommRing R] (m : ℕ) :
    (-1:R)^(m+1)*(a (m+1):R) =
      -∑ i ∈ Finset.range (m+1),(Nat.choose (2*(m+1)) (2*i):R)*((-1:R)^i*(a i:R)) := by
  rw [a_recurrence.2]
  push_cast
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  calc
    _ = ∑ j ∈ Finset.range (m+1),(-1:R)^(m+1)*((-1:R)^(j+2)*(Nat.choose (2*(m+1)) (2*(j+1)):R)*(a (m-j):R)) := by
      rw [←Fin.sum_univ_eq_sum_range]
    _ = ∑ j ∈ Finset.range (m+1), -((Nat.choose (2*(m+1)) (2*(m-j)):R)*((-1:R)^(m-j)*(a (m-j):R))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j≤m := by simpa using hj
      have hc : Nat.choose (2*(m+1)) (2*(j+1))=Nat.choose (2*(m+1)) (2*(m-j)) := by
        rw [←Nat.choose_symm (show 2*(j+1)≤2*(m+1) by omega)]
        congr 1
        omega
      rw [hc,←mul_assoc,←mul_assoc,←pow_add]
      rw [show m+1+(j+2)=(m-j)+(2*j+3) by omega,pow_add]
      have ho : Odd (2*j+3) := ⟨j+1,by ring⟩
      rw [ho.neg_one_pow]
      ring
    _ = _ := by
      simpa using Finset.sum_range_reflect (fun i=> -((Nat.choose (2*(m+1)) (2*i):R)*((-1:R)^i*(a i:R)))) (m+1)

theorem odd_modes_even_sum {R : Type*} [CommRing R] (q : ℕ) (hq : Odd q)
    (hchar : (q:R)=0) (htwo : IsUnit (2:R)) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1),(Nat.choose (2*m) (2*i):R)*oddAlternatingModes q (2*i)) =
      expMode (0:R) (2*m) := by
  apply htwo.mul_right_injective
  change 2*(∑ i ∈ Finset.range (m+1), (Nat.choose (2*m) (2*i):R)*oddAlternatingModes q (2*i)) = 2*expMode (0:R) (2*m)
  rw [←conv_cosh_even,conv_odd_modes_cosh q (2*m) hq hchar]

theorem signed_secant_eq_odd_modes {R : Type*} [CommRing R] (q : ℕ) (hq : Odd q)
    (hchar : (q:R)=0) (htwo : IsUnit (2:R)) (m : ℕ) :
    oddAlternatingModes q (2*m)=(-1:R)^m*(a m:R) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have H := odd_modes_even_sum q hq hchar htwo m
    cases m with
    | zero => simpa [expMode,a_recurrence.1] using H
    | succ m =>
      rw [Finset.sum_range_succ] at H
      have hzero : expMode (0:R) (2*(m+1))=0 := by
        simp [expMode,zero_pow (by omega : 2*(m+1)≠0)]
      rw [hzero,Nat.choose_self] at H
      push_cast at H
      rw [one_mul] at H
      have H' : oddAlternatingModes q (2*(m+1)) =
          -∑ i ∈ Finset.range (m+1),(Nat.choose (2*(m+1)) (2*i):R)*oddAlternatingModes q (2*i) := by
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact H)
      rw [H',secant_signed_step]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]

def balaNumerator (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1),(-1:ℤ)^(n-i)*(Nat.choose n i:ℤ)*a i

theorem bala_numerator_odd_modes {R : Type*} [CommRing R] (q : ℕ) (hq : Odd q)
    (hchar : (q:R)=0) (htwo : IsUnit (2:R)) (n : ℕ) :
    (balaNumerator n:R) =
      ∑ j ∈ Finset.range q,(-1:R)^j*(-((2*(j:R)+1)^2+1))^n := by
  unfold balaNumerator
  push_cast
  calc
    _ = ∑ i ∈ Finset.range (n+1),(-1:R)^n*(Nat.choose n i:R)*oddAlternatingModes q (2*i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i≤n := by simpa using hi
      rw [signed_secant_eq_odd_modes q hq hchar htwo]
      have hsign : (-1:R)^n*(-1:R)^i=(-1:R)^(n-i) := by
        rw [←pow_add,show n+i=n-i+2*i by omega,pow_add]
        have he : Even (2*i) := ⟨i,by ring⟩
        rw [he.neg_one_pow,mul_one]
      rw [show (-1:R)^n*(Nat.choose n i:R)*((-1:R)^i*(a i:R)) =
          ((-1:R)^n*(-1:R)^i)*(Nat.choose n i:R)*(a i:R) by ring,hsign]
    _ = _ := by
      unfold oddAlternatingModes
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      conv_rhs => rw [neg_pow ((2*(j:R)+1)^2+1) n,add_pow ((2*(j:R)+1)^2) 1 n]
      simp only [Finset.mul_sum,one_pow]
      apply Finset.sum_congr rfl
      intro i hi
      simp [←pow_mul]
      ring

theorem bala_normalized_odd_modes {R : Type*} [CommRing R] (q : ℕ) (hq : Odd q)
    (hchar : (q:R)=0) (u : Rˣ) (hu : (u:R)=2) (n : ℕ) :
    ((↑u⁻¹:R)^n)*(balaNumerator n:R) =
      ∑ j ∈ Finset.range q,(-1:R)^j*((↑u⁻¹:R)*(-((2*(j:R)+1)^2+1)))^n := by
  have htwo : IsUnit (2:R) := ⟨u,hu⟩
  rw [bala_numerator_odd_modes q hq hchar htwo,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow]
  ring

def balaLambda (j : ℕ) : ℤ := -(2*(j:ℤ)^2+2*(j:ℤ)+1)

def balaOddResidue (q n : ℕ) : ZMod q :=
  ((2:ZMod q)⁻¹)^n*(balaNumerator n:ZMod q)

def balaModeSum (q n : ℕ) : ZMod q :=
  ∑ j ∈ Finset.range q,(-1:ZMod q)^j*(balaLambda j:ZMod q)^n

theorem bala_odd_residue_modes (q n : ℕ) (hq : Odd q) :
    balaOddResidue q n=balaModeSum q n := by
  have htwo : IsUnit (2:ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hq.coprime_two_left
  obtain ⟨u,hu⟩ := htwo
  have H := bala_normalized_odd_modes q hq (by simp : (q:ZMod q)=0) u hu n
  have hU : (↑u⁻¹:ZMod q)=(2:ZMod q)⁻¹ := by
    rw [←ZMod.inv_coe_unit,hu]
  rw [hU] at H
  unfold balaOddResidue balaModeSum
  rw [H]
  apply Finset.sum_congr rfl
  intro j hj
  have he : ((2:ZMod q)⁻¹)*(-((2*(j:ZMod q)+1)^2+1))=(balaLambda j:ZMod q) := by
    have hu2 : (2:ZMod q)*(2:ZMod q)⁻¹=1 := ZMod.mul_inv_of_unit _ ⟨u,hu⟩
    unfold balaLambda
    push_cast
    calc
      _ = ((2:ZMod q)⁻¹)*((2:ZMod q)*(-(2*(j:ZMod q)^2+2*(j:ZMod q)+1))) := by ring
      _ = _ := by rw [←mul_assoc,mul_comm ((2:ZMod q)⁻¹),hu2,one_mul]
  rw [he]

theorem bala_mod25_exact_counterexample :
    balaOddResidue 25 1=0 ∧ balaOddResidue 25 21=20 := by
  rw [bala_odd_residue_modes 25 1 (by decide),bala_odd_residue_modes 25 21 (by decide)]
  decide

theorem bala_mod25_no_totient_divisor_period :
    ¬∃ d : ℕ, 0<d ∧ d∣Nat.totient 25 ∧ ∀ n : ℕ, 1≤n → balaOddResidue 25 (n+d)=balaOddResidue 25 n := by
  rintro ⟨d,hd,hdiv,H⟩
  obtain ⟨m,hm⟩ := hdiv
  have hiter (t : ℕ) : balaOddResidue 25 (1+d*t)=balaOddResidue 25 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,H _ (by omega),ih]
  have htot : Nat.totient 25=20 := by decide
  rw [htot] at hm
  have he := hiter m
  rw [←hm] at he
  have h := bala_mod25_exact_counterexample
  rw [h.1,h.2] at he
  exact (by decide : (20:ZMod 25)≠0) he

theorem zmod_unit_pow_totient (q : ℕ) [NeZero q] (x : ZMod q) (hu : IsUnit x) :
    x^(Nat.totient q)=1 := by
  obtain ⟨u,hu⟩ := hu
  rw [←hu,←Units.val_pow_eq_pow_val,←ZMod.card_units_eq_totient]
  simp

def balaMagnitude (j : ℕ) : ℕ := 2*j^2+2*j+1

theorem bala_lambda_magnitude (j : ℕ) : balaLambda j= -(balaMagnitude j:ℤ) := by
  simp [balaLambda,balaMagnitude]

theorem mode_prime_power_shift (p r n j : ℕ) (hp : p.Prime) (hr : 0<r)
    (h : r≤n ∨ ¬p∣balaMagnitude j) :
    (balaLambda j:ZMod (p^r))^(n+Nat.totient (p^r)) =
      (balaLambda j:ZMod (p^r))^n := by
  let : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hdiv : p∣balaMagnitude j
  · have hn : r≤n := h.resolve_right (fun he=> he hdiv)
    obtain ⟨w,hw⟩ := hdiv
    have hnil : (balaLambda j:ZMod (p^r))^r=0 := by
      rw [bala_lambda_magnitude,hw]
      push_cast
      rw [neg_pow,mul_pow,←Nat.cast_pow]
      simp
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm]
    rw [show r+m+Nat.totient (p^r)=r+(m+Nat.totient (p^r)) by omega,
        pow_add (balaLambda j:ZMod (p^r)) r (m+Nat.totient (p^r)),pow_add (balaLambda j:ZMod (p^r)) r m,hnil]
    simp
  · have hu : IsUnit (balaLambda j:ZMod (p^r)) := by
      rw [bala_lambda_magnitude]
      push_cast
      exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hdiv).neg
    rw [pow_add,zmod_unit_pow_totient _ _ hu,mul_one]

theorem bala_prime_power_eventual_period (p r n : ℕ) (hp : p.Prime) (hpo : Odd p)
    (hr : 0<r) (hn : r≤n) :
    balaOddResidue (p^r) (n+Nat.totient (p^r))=balaOddResidue (p^r) n := by
  rw [bala_odd_residue_modes _ _ (hpo.pow),bala_odd_residue_modes _ _ (hpo.pow)]
  unfold balaModeSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [mode_prime_power_shift p r n j hp hr (Or.inl hn)]

theorem prime_three_mod_four_magnitude_unit (p j : ℕ) (hp : p.Prime) (h4 : p%4=3) :
    ¬p∣balaMagnitude j := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have H : (balaMagnitude j:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have H' : (2*(j:ZMod p)+1)^2= -1 := by
    unfold balaMagnitude at H
    push_cast at H
    linear_combination 2*H
  have hsq : IsSquare (-1:ZMod p) := ⟨2*(j:ZMod p)+1,by simpa [pow_two] using H'.symm⟩
  exact ((FiniteField.isSquare_neg_one_iff.mp hsq) (by simpa [ZMod.card] using h4))

theorem bala_prime_three_mod_four_pure (p r n : ℕ) (hp : p.Prime) (h4 : p%4=3)
    (hr : 0<r) :
    balaOddResidue (p^r) (n+Nat.totient (p^r))=balaOddResidue (p^r) n := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  rw [bala_odd_residue_modes _ _ (hpo.pow),bala_odd_residue_modes _ _ (hpo.pow)]
  unfold balaModeSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [mode_prime_power_shift p r n j hp hr (Or.inr (prime_three_mod_four_magnitude_unit p j hp h4))]

end D5.S1.Recurrence.Periodic.BalaA135594.OddModes
