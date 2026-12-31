/- GID: D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact all prime-square pure-period obstruction for Bala A135594 at primes congruent to one modulo four, descending to every bad odd modulus. -/

import D5.S1.Recurrence.Periodic.BalaA135594.OddModes
import Mathlib.Tactic.FieldSimp

namespace D5.S1.Recurrence.Periodic.BalaA135594.BadPrimeSquare
open scoped BigOperators
open D5.S1.Recurrence.Periodic.BalaA135594.OddModes

theorem prime_square_difference (p : ℕ) (hp : p.Prime) (hpo : Odd p) :
    balaOddResidue (p^2) (1+Nat.totient (p^2))-balaOddResidue (p^2) 1 =
      -∑ j ∈ Finset.range (p^2), (if p∣balaMagnitude j then (-1:ZMod (p^2))^j*(balaLambda j:ZMod (p^2)) else 0) := by
  rw [bala_odd_residue_modes _ _ hpo.pow,bala_odd_residue_modes _ _ hpo.pow]
  unfold balaModeSum
  rw [←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : p∣balaMagnitude j
  · have hnil : (balaLambda j:ZMod (p^2))^2=0 := by
      obtain ⟨w,hw⟩ := h
      rw [bala_lambda_magnitude,hw]
      push_cast
      rw [neg_pow,mul_pow,←Nat.cast_pow]
      simp
    have ht : 1≤Nat.totient (p^2) := Nat.totient_pos.mpr (pow_pos hp.pos _)
    have hz : (balaLambda j:ZMod (p^2))^(1+Nat.totient (p^2))=0 := by
      rw [show 1+Nat.totient (p^2)=2+(Nat.totient (p^2)-1) by omega,pow_add,hnil,zero_mul]
    simp [h,hz]
  · have he := mode_prime_power_shift p 2 1 j hp (by decide) (Or.inr h)
    simp [h,he]

theorem sum_square_blocks {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 0<p) (f : ℕ→R) :
    (∑ j ∈ Finset.range (p^2), f j) =
      ∑ i ∈ Finset.range p, ∑ t ∈ Finset.range p, f (i+p*t) := by
  symm
  calc
    _ = ∑ z ∈ (Finset.range p ×ˢ Finset.range p), f (z.1+p*z.2) := by rw [Finset.sum_product]
    _ = _ := by
      apply Finset.sum_bij (fun z _=>z.1+p*z.2)
      · intro z hz
        obtain ⟨hi,ht⟩ := Finset.mem_product.mp hz
        rw [Finset.mem_range] at hi ht ⊢
        have h1 : p*z.2≤p*(p-1) := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · intro x hx y hy h
        obtain ⟨hxi,hxt⟩ := Finset.mem_product.mp hx
        obtain ⟨hyi,hyt⟩ := Finset.mem_product.mp hy
        rw [Finset.mem_range] at hxi hxt hyi hyt
        have hi := congrArg (fun n=>n%p) h
        simp [Nat.add_mod,Nat.mod_eq_of_lt hxi,Nat.mod_eq_of_lt hyi] at hi
        have ht : x.2=y.2 := by
          rw [hi] at h
          exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
        exact Prod.ext hi ht
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine ⟨⟨j%p,j/p⟩,?_,?_⟩
        · apply Finset.mem_product.mpr
          constructor
          · exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
          · apply Finset.mem_range.mpr
            rw [Nat.div_lt_iff_lt_mul hp]
            simpa [pow_two] using hj'
        · exact Nat.mod_add_div j p
      · intro z hz; rfl

theorem alternating_sum_odd {R : Type*} [CommRing R] (m : ℕ) :
    (∑ t ∈ Finset.range (2*m+1),(-1:R)^t)=1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have he : Even (2*m+1+1) := ⟨m+1,by ring⟩
    have ho : Odd (2*m+1) := ⟨m,by ring⟩
    rw [he.neg_one_pow,ho.neg_one_pow]
    ring

theorem alternating_weighted_sum_odd {R : Type*} [CommRing R] (m : ℕ) :
    (∑ t ∈ Finset.range (2*m+1),(-1:R)^t*(t:R))=(m:R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have he : Even (2*m+1+1) := ⟨m+1,by ring⟩
    have ho : Odd (2*m+1) := ⟨m,by ring⟩
    rw [he.neg_one_pow,ho.neg_one_pow]
    push_cast
    ring

theorem magnitude_mod_block (p i t : ℕ) :
    p∣balaMagnitude (i+p*t) ↔ p∣balaMagnitude i := by
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff]
  unfold balaMagnitude
  push_cast
  simp

theorem bala_lambda_cast {R : Type*} [CommRing R] (j : ℕ) :
    (balaLambda j:R)= -(2*(j:R)^2+2*(j:R)+1) := by simp [balaLambda]

theorem nat_cast_odd_decomposition {R : Type*} [CommRing R] (p m : ℕ) (hm : p=2*m+1) :
    (p:R)=2*(m:R)+1 := by
  calc
    _ = ((2*m+1:ℕ):R) := congrArg (fun n : ℕ => (n:R)) hm
    _ = _ := by push_cast; rfl

theorem nat_mul_cast {R : Type*} [CommRing R] (p t : ℕ) : ((p*t:ℕ):R)=(p:R)*(t:R) := Nat.cast_mul p t

theorem lambda_block_sum (p i : ℕ) (hpo : Odd p) :
    (∑ t ∈ Finset.range p,(-1:ZMod (p^2))^(i+p*t)*(balaLambda (i+p*t):ZMod (p^2))) =
      (-1:ZMod (p^2))^i*((balaLambda i:ZMod (p^2))+(p:ZMod (p^2))*(2*(i:ZMod (p^2))+1)) := by
  obtain ⟨m,hm⟩ := hpo
  let R := ZMod (p^2)
  have hp2 : (p:R)^2=0 := by
    rw [←Nat.cast_pow]
    simp [R]
  have he (t : ℕ) : (-1:R)^(i+p*t)*(balaLambda (i+p*t):R) =
      (-1:R)^i*((-1:R)^t*((balaLambda i:R)-2*(p:R)*(2*(i:R)+1)*(t:R))) := by
    rw [pow_add,pow_mul,(show Odd p from ⟨m,hm⟩).neg_one_pow]
    rw [bala_lambda_cast,bala_lambda_cast]
    simp only [Nat.cast_add]
    rw [nat_mul_cast (R:=R) p t]
    linear_combination -2*((-1:R)^i)*((-1:R)^t)*(t:R)^2*hp2
  change (∑ t ∈ Finset.range p,(-1:R)^(i+p*t)*(balaLambda (i+p*t):R))=_
  simp_rw [he]
  rw [←Finset.mul_sum]
  congr 1
  simp only [mul_sub,Finset.sum_sub_distrib]
  have hRange : Finset.range p=Finset.range (2*m+1) := congrArg Finset.range hm
  have H1 : (∑ t ∈ Finset.range p,(-1:R)^t*(balaLambda i:R))=(balaLambda i:R) := by
    rw [←Finset.sum_mul,hRange,alternating_sum_odd,one_mul]
  rw [H1]
  have H2 : (∑ t ∈ Finset.range p,(-1:R)^t*(2*(p:R)*(2*(i:R)+1)*(t:R))) =
      (2*(p:R)*(2*(i:R)+1))*(m:R) := by
    calc
      _ = (2*(p:R)*(2*(i:R)+1))*(∑ t ∈ Finset.range p,(-1:R)^t*(t:R)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        ring
      _ = _ := by rw [hRange,alternating_weighted_sum_odd]
  rw [H2]
  have hmR : (p:R)=2*(m:R)+1 := nat_cast_odd_decomposition p m hm
  linear_combination (p:R)*(2*(i:R)+1)*hmR-(2*(i:R)+1)*hp2

def twinIndex (p j : ℕ) := p-1-j

theorem twin_cast (p j : ℕ) (hj : j<p) :
    (twinIndex p j:ZMod p)= -1-(j:ZMod p) := by
  have h : twinIndex p j+j+1=p := by unfold twinIndex; omega
  have h' := congrArg (fun n:ℕ=>(n:ZMod p)) h
  push_cast at h'
  simp only [ZMod.natCast_self] at h'
  linear_combination h'

theorem magnitude_root_iff (p j : ℕ) (hp : p.Prime) (hpo : Odd p) :
    p∣balaMagnitude j ↔ (2*(j:ZMod p)+1)^2= -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2:ZMod p)≠0 := (ZMod.isUnit_iff_coprime 2 p).mpr hpo.coprime_two_left |>.ne_zero
  rw [←ZMod.natCast_eq_zero_iff]
  unfold balaMagnitude
  push_cast
  constructor
  · intro h; linear_combination 2*h
  · intro h
    apply mul_left_cancel₀ htwo
    linear_combination h

theorem cast_index_injective (p i j : ℕ) (hi : i<p) (hj : j<p)
    (h : (i:ZMod p)=(j:ZMod p)) : i=j := by
  have H := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using H

theorem bad_root_pair (p : ℕ) (hp : p.Prime) (h4 : p%4=1) :
    ∃ j : ℕ, j<p ∧ twinIndex p j<p ∧ j≠twinIndex p j ∧
      ∀ i : ℕ, i<p → (p∣balaMagnitude i ↔ i=j ∨ i=twinIndex p j) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have htwo : (2:ZMod p)≠0 := (ZMod.isUnit_iff_coprime 2 p).mpr hpo.coprime_two_left |>.ne_zero
  have hsq : IsSquare (-1:ZMod p) := FiniteField.isSquare_neg_one_iff.mpr (by simp [ZMod.card,h4])
  obtain ⟨x,hx⟩ := hsq
  let j := ((x-1)/2).val
  have hj : j<p := ZMod.val_lt _
  have hjcast : (j:ZMod p)=(x-1)/2 := ZMod.natCast_zmod_val _
  have hz : 2*(j:ZMod p)+1=x := by rw [hjcast]; field_simp; ring
  have hx2 : x^2= -1 := by simpa [pow_two] using hx.symm
  let t := twinIndex p j
  have ht : t<p := by dsimp [t,twinIndex]; omega
  have htcast : (t:ZMod p)= -1-(j:ZMod p) := twin_cast p j hj
  have htz : 2*(t:ZMod p)+1= -x := by rw [htcast,←hz]; ring
  have hneq : j≠t := by
    intro h
    have hz' : x= -x := by
      calc
        x = 2*(j:ZMod p)+1 := hz.symm
        _ = 2*(t:ZMod p)+1 := by rw [h]
        _ = -x := htz
    have hzero : x=0 := by
      apply mul_left_cancel₀ htwo
      linear_combination hz'
    rw [hzero,zero_pow (by decide : (2:ℕ)≠0)] at hx2
    exact (neg_ne_zero.mpr one_ne_zero) hx2.symm
  refine ⟨j,hj,ht,hneq,?_⟩
  intro i hi
  rw [magnitude_root_iff p i hp hpo]
  constructor
  · intro he
    have hfactor : ((2*(i:ZMod p)+1)-x)*((2*(i:ZMod p)+1)+x)=0 := by linear_combination he-hx2
    rcases mul_eq_zero.mp hfactor with H|H
    · left
      apply cast_index_injective p i j hi hj
      apply mul_left_cancel₀ htwo
      linear_combination H+ (hz.symm)
    · right
      apply cast_index_injective p i t hi ht
      apply mul_left_cancel₀ htwo
      linear_combination H-htz
  · rintro (rfl|rfl)
    · rw [hz,hx2]
    · rw [htz,neg_sq,hx2]

theorem twin_block_value (p j : ℕ) (hj : j<p) (hpo : Odd p) :
    (-1:ZMod (p^2))^(twinIndex p j)*
      ((balaLambda (twinIndex p j):ZMod (p^2))+(p:ZMod (p^2))*(2*(twinIndex p j:ZMod (p^2))+1)) =
    (-1:ZMod (p^2))^j*
      ((balaLambda j:ZMod (p^2))+(p:ZMod (p^2))*(2*(j:ZMod (p^2))+1)) := by
  let t := twinIndex p j
  have ht : j+t+1=p := by dsimp [t,twinIndex]; omega
  have htc : (t:ZMod (p^2))=(p:ZMod (p^2))-1-(j:ZMod (p^2)) := by
    have H := congrArg (fun n:ℕ=>(n:ZMod (p^2))) ht
    push_cast at H
    linear_combination H
  have hp2 : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow]; simp
  have hpar : (-1:ZMod (p^2))^t=(-1:ZMod (p^2))^j := by
    have hpo' := Nat.odd_iff.mp hpo
    by_cases he : Even j
    · have ht' : Even t := Nat.even_iff.mpr (by rw [Nat.even_iff] at he; omega)
      rw [he.neg_one_pow,ht'.neg_one_pow]
    · have ho := Nat.not_even_iff_odd.mp he
      have ht' : Odd t := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
      rw [ho.neg_one_pow,ht'.neg_one_pow]
  change (-1:ZMod (p^2))^t*((balaLambda t:ZMod (p^2))+(p:ZMod (p^2))*(2*(t:ZMod (p^2))+1))=_
  rw [hpar,bala_lambda_cast,bala_lambda_cast,htc]
  ring

theorem bad_nonunit_block_sum (p j : ℕ) (hp : 0<p) (hpo : Odd p)
    (hj : j<p) (ht : twinIndex p j<p) (hneq : j≠twinIndex p j)
    (hroot : ∀ i : ℕ, i<p → (p∣balaMagnitude i ↔ i=j ∨ i=twinIndex p j)) :
    (∑ i ∈ Finset.range (p^2), (if p∣balaMagnitude i then (-1:ZMod (p^2))^i*(balaLambda i:ZMod (p^2)) else 0)) =
      2*((-1:ZMod (p^2))^j*((balaLambda j:ZMod (p^2))+(p:ZMod (p^2))*(2*(j:ZMod (p^2))+1))) := by
  classical
  rw [sum_square_blocks p hp]
  let F (i : ℕ) : ZMod (p^2) := (-1:ZMod (p^2))^i*((balaLambda i:ZMod (p^2))+(p:ZMod (p^2))*(2*(i:ZMod (p^2))+1))
  have hrow (i : ℕ) : (∑ t ∈ Finset.range p, (if p∣balaMagnitude (i+p*t) then (-1:ZMod (p^2))^(i+p*t)*(balaLambda (i+p*t):ZMod (p^2)) else 0)) =
      if p∣balaMagnitude i then F i else 0 := by
    simp_rw [magnitude_mod_block]
    by_cases h : p∣balaMagnitude i
    · simpa [h,F] using lambda_block_sum p i hpo
    · simp [h]
  simp_rw [hrow]
  have hsplit : (∑ i ∈ Finset.range p, (if p∣balaMagnitude i then F i else 0)) =
      (∑ i ∈ Finset.range p, (if i=j then F i else 0))+
      (∑ i ∈ Finset.range p, (if i=twinIndex p j then F i else 0)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hroot i (Finset.mem_range.mp hi)]
    by_cases h1 : i=j
    · subst i; simp [hneq]
    · by_cases h2 : i=twinIndex p j <;> simp [h1,h2,Ne.symm hneq]
  rw [hsplit]
  have hsingle (i : ℕ) (hi : i<p) : (∑ z ∈ Finset.range p, if z=i then F z else 0)=F i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro z hz hne; simp [hne]
    · simp [Finset.mem_range.mpr hi]
  rw [hsingle j hj,hsingle (twinIndex p j) ht]
  have he : F (twinIndex p j)=F j := twin_block_value p j hj hpo
  rw [he]
  dsimp [F]
  ring

theorem bala_prime_square_symbolic_counterexample (p : ℕ) (hp : p.Prime) (h4 : p%4=1) :
    balaOddResidue (p^2) (1+Nat.totient (p^2)) ≠ balaOddResidue (p^2) 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨j,hj,ht,hneq,hroot⟩ := bad_root_pair p hp h4
  have H := prime_square_difference p hp hpo
  rw [bad_nonunit_block_sum p j hp.pos hpo hj ht hneq hroot] at H
  have hp2 : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow]; simp
  have H' : balaOddResidue (p^2) (1+Nat.totient (p^2))-balaOddResidue (p^2) 1 =
    (-1:ZMod (p^2))^j*((2*(j:ZMod (p^2))+1-(p:ZMod (p^2)))^2+1) := by
    rw [H,bala_lambda_cast]
    linear_combination -(-1:ZMod (p^2))^j*hp2
  let x : ℤ := 2*(j:ℤ)+1-(p:ℤ)
  have hlo : -(p:ℤ)<x := by dsimp [x]; omega
  have hhi : x<(p:ℤ) := by dsimp [x]; omega
  have hpp : 1<(p:ℤ) := by exact_mod_cast hp.one_lt
  have hx1 : 0<x^2+1 := by positivity
  have hx2 : x^2+1<(p:ℤ)^2 := by nlinarith [mul_nonneg (show 0≤(p:ℤ)-1-x by omega) (show 0≤(p:ℤ)-1+x by omega)]
  have hnd : ¬((p^2:ℕ):ℤ)∣x^2+1 := by
    intro h
    have Hle := Int.le_of_dvd hx1 h
    push_cast at Hle
    omega
  have hcast : ((x^2+1:ℤ):ZMod (p^2))≠0 :=
    fun h=>hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  intro h
  rw [h,sub_self] at H'
  have hzero : (-1:ZMod (p^2))^j*((x^2+1:ℤ):ZMod (p^2))=0 := by
    dsimp [x]
    push_cast
    exact H'.symm
  exact hcast (by apply (isUnit_neg_one.pow j).mul_right_injective; simpa using hzero)

theorem bala_prime_square_no_pure_period (p : ℕ) (hp : p.Prime) (h4 : p%4=1) :
    ¬∃ d : ℕ, 0<d ∧ ∀ n : ℕ, 1≤n → balaOddResidue (p^2) (n+d)=balaOddResidue (p^2) n := by
  rintro ⟨d,hd,H⟩
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have he := bala_prime_power_eventual_period p 2 (1+d) hp hpo (by decide) (by omega)
  have h1 := H (1+Nat.totient (p^2)) (by omega)
  have h2 := H 1 (by decide)
  rw [show 1+d+Nat.totient (p^2)=1+Nat.totient (p^2)+d by omega,h1,h2] at he
  exact bala_prime_square_symbolic_counterexample p hp h4 he

theorem bala_odd_residue_reduces (m q n : ℕ) (hdiv : m∣q) (hm : Odd m) (hq : Odd q) :
    ZMod.castHom hdiv (ZMod m) (balaOddResidue q n)=balaOddResidue m n := by
  let f := ZMod.castHom hdiv (ZMod m)
  let u : ZMod q := 2
  have hU : IsUnit u := (ZMod.isUnit_iff_coprime 2 q).mpr hq.coprime_two_left
  have hV : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hm.coprime_two_left
  have hi : f (u⁻¹)=(2:ZMod m)⁻¹ := by
    apply hV.mul_right_injective
    change (2:ZMod m)*f u⁻¹=(2:ZMod m)*(2:ZMod m)⁻¹
    have H := congrArg f (ZMod.mul_inv_of_unit u hU)
    have hfu : f u=(2:ZMod m) := by dsimp [u]; exact map_ofNat f 2
    rw [map_mul,hfu,map_one] at H
    rw [H,ZMod.mul_inv_of_unit _ hV]
  unfold balaOddResidue
  change f (u⁻¹^n*(balaNumerator n:ZMod q))=_
  rw [map_mul,map_pow,hi,map_intCast]

theorem bala_bad_odd_modulus_no_pure_period (q p : ℕ) (hq : Odd q)
    (hp : p.Prime) (h4 : p%4=1) (hdiv : p^2∣q) :
    ¬∃ d : ℕ, 0<d ∧ ∀ n : ℕ, 1≤n → balaOddResidue q (n+d)=balaOddResidue q n := by
  rintro ⟨d,hd,H⟩
  apply bala_prime_square_no_pure_period p hp h4
  refine ⟨d,hd,?_⟩
  intro n hn
  have hpo : Odd (p^2) := (Nat.odd_iff.mpr (by omega) : Odd p).pow
  have he := congrArg (ZMod.castHom hdiv (ZMod (p^2))) (H n hn)
  rw [bala_odd_residue_reduces _ _ _ hdiv hpo hq,bala_odd_residue_reduces _ _ _ hdiv hpo hq] at he
  exact he

end D5.S1.Recurrence.Periodic.BalaA135594.BadPrimeSquare
