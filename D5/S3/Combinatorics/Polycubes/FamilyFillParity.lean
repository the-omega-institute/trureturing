/- GID: D5/S3/Combinatorics/Polycubes/FamilyFillParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FamilyFillParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact width- and parity-dependent optimum for a family of asymmetric margins. -/
import D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FamilyFillParity

open scoped BigOperators

private theorem summed_probe_bound {m : ℕ} (hm : 3 ≤ m) (y0 p q : ℤ) (y : Fin m → ℤ)
    (hq : ∀ j, q ≤ y j) (hp : ∀ j, p ≤ y0 + 2*y j - ∑ i, y i) :
    ((m : ℤ)-2)*q+p ≤ y0 := by
  let H := ∑ i, y i
  have hH : (m : ℤ)*q ≤ H := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hq j)
    simpa [H] using hs
  have hsum : (m : ℤ)*p ≤ m*y0+2*H-m*H := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    simpa [H] using hs
  have hm0 : (0:ℤ) < m := by omega
  have hm2 : 0 ≤ (m:ℤ)-2 := by omega
  have hmul := mul_le_mul_of_nonneg_left hH hm2
  have hbound : (m:ℤ)*(((m:ℤ)-2)*q+p) ≤ m*y0 := by nlinarith
  exact (mul_le_mul_iff_of_pos_left hm0).mp hbound

private theorem all_light_ge {m : ℕ} (y0 p : ℤ) (y : Fin m → ℤ)
    (hs : p ≤ (∑ i, y i)-y0) (hp : ∀ j, p ≤ y0+2*y j-∑ i,y i) : ∀ j, p ≤ y j := by
  intro j
  have hj := hp j
  omega

private theorem even_small_positive_bound {m : ℕ} (hm : 3 ≤ m) (r y0 : ℤ) (y : Fin m → ℤ)
    (hy0 : y0 ≤ r) (hy : ∀ j, 1 ≤ y j) : ∃ j, y0+2*y j-∑ i,y i ≤ r+2-m := by
  classical
  have hm0 : 0 < m := by omega
  let : Nonempty (Fin m) := ⟨⟨0,hm0⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) y Finset.univ_nonempty
  refine ⟨j,?_⟩
  have hH : (m:ℤ)*y j ≤ ∑ i, y i := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hj i hi)
    simpa using hs
  have hpos := hy j
  have hmul := mul_nonneg (show (0:ℤ) ≤ m-2 by omega) (show 0 ≤ y j-1 by omega)
  nlinarith


def parityLevel (m r : ℕ) : ℤ :=
  if Even r then 2 * ((r/2)/(m-1) : ℕ) else
  if r < m-2 then (r : ℤ)+2-m else
  if Even m then 2*((r-(m-1))/(2*(m-1)) : ℕ)+1 else
    2*((r-(m-2))/(2*(m-1)) : ℕ)

private theorem parityLevel_even_r {m r : ℕ} (hr : Even r) : parityLevel m r = 2*((r/2)/(m-1) : ℕ) := by
  simp [parityLevel,hr]

private theorem bounded_even_r {m h : ℕ} (hm : 3 ≤ m) (p : ℤ) (hp : Even p)
    (hbound : ((m : ℤ)-1)*p ≤ 2*h) : p ≤ parityLevel m (2*h) := by
  obtain ⟨q,hq⟩ := hp
  rw [parityLevel_even_r (m := m) (r := 2*h) (by use h; omega)]
  have hM : (0:ℤ) < m-1 := by omega
  have hw : (2*h)/2 = h := by omega
  simp only [hw]
  have hbound' : ((m:ℤ)-1)*q ≤ h := by rw [hq] at hbound; linarith
  have hcast : ((m-1 : ℕ) : ℤ) = (m : ℤ)-1 := by omega
  have hcap : q ≤ (h/(m-1) : ℕ) := by
    by_cases hq0 : q < 0
    · exact (le_of_lt hq0).trans (Nat.cast_nonneg _)
    · have hqnat : 0 ≤ q := by omega
      have hqnatCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqnat
      have hprod : q.toNat * (m-1) ≤ h := by
        have hi : (q.toNat : ℤ) * ((m-1 : ℕ):ℤ) ≤ h := by rw [hqnatCast,hcast,mul_comm]; exact hbound'
        exact_mod_cast hi
      have hdiv : q.toNat ≤ h/(m-1) := (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mpr hprod
      rw [← hqnatCast]
      exact_mod_cast hdiv
  omega

private theorem bounded_odd_r_even_m {m r : ℕ} (hm : 3 ≤ m) (hr : ¬ Even r) (he : Even m)
    (hr' : m-2 ≤ r) (p : ℤ) (hp : Odd p) (hb : ((m:ℤ)-1)*p ≤ r) :
    p ≤ parityLevel m r := by
  obtain ⟨q,hq⟩ := hp
  have hr1 : m-1 ≤ r := by
    by_contra h
    have he' : Even (m-2) := by obtain ⟨a,ha⟩:=he; use a-1; omega
    have heq : r=m-2 := by omega
    exact hr (heq ▸ he')
  have hM : (0:ℤ) < (m:ℤ)-1 := by omega
  have hbound : (2*((m:ℤ)-1))*q ≤ (r:ℤ)-((m:ℤ)-1) := by rw [hq] at hb; nlinarith
  have hcap : q ≤ ((r-(m-1))/(2*(m-1)) : ℕ) := by
    by_cases hq0 : q < 0
    · exact (le_of_lt hq0).trans (Nat.cast_nonneg _)
    · have hqnatCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
      have hcast : ((m-1 : ℕ) : ℤ) = (m : ℤ)-1 := by omega
      have hsub : ((r-(m-1) : ℕ) : ℤ) = (r:ℤ)-((m-1:ℕ):ℤ) := by omega
      have hprod : q.toNat*(2*(m-1)) ≤ r-(m-1) := by
        have hi : (q.toNat : ℤ)*(2*((m-1:ℕ):ℤ)) ≤ ((r-(m-1):ℕ):ℤ) := by rw [hqnatCast,hsub,hcast,mul_comm]; exact hbound
        exact_mod_cast hi
      have hdiv : q.toNat ≤ (r-(m-1))/(2*(m-1)) := (Nat.le_div_iff_mul_le (by omega : 0 < 2*(m-1))).mpr hprod
      rw [← hqnatCast]
      exact_mod_cast hdiv
  rw [parityLevel, ite_eq_right hr, ite_eq_right (not_lt.mpr hr'), ite_eq_left he, hq]
  have hm2 := mul_le_mul_of_nonneg_left hcap (by norm_num : (0:ℤ) ≤ 2)
  omega
private theorem bounded_odd_r_odd_m {m r : ℕ} (hr : ¬ Even r) (hm : 3 ≤ m) (ho : ¬ Even m)
    (hr' : m-2 ≤ r) (p : ℤ) (hp : Even p)
    (hb : ((m:ℤ)-1)*p+((m:ℤ)-2) ≤ r) : p ≤ parityLevel m r := by
  obtain ⟨q,hq⟩ := hp
  have hbound : (2*((m:ℤ)-1))*q ≤ (r:ℤ)-((m:ℤ)-2) := by rw [hq] at hb; nlinarith
  have hcap : q ≤ ((r-(m-2))/(2*(m-1)) : ℕ) := by
    by_cases hq0 : q < 0
    · exact (le_of_lt hq0).trans (Nat.cast_nonneg _)
    · have hqnatCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
      have hcast : ((m-1 : ℕ) : ℤ) = (m : ℤ)-1 := by omega
      have hsub : ((r-(m-2) : ℕ) : ℤ) = (r:ℤ)-((m:ℤ)-2) := by omega
      have hprod : q.toNat*(2*(m-1)) ≤ r-(m-2) := by
        have hi : (q.toNat : ℤ)*(2*((m-1:ℕ):ℤ)) ≤ ((r-(m-2):ℕ):ℤ) := by rw [hqnatCast,hsub,hcast,mul_comm]; exact hbound
        exact_mod_cast hi
      have hdiv : q.toNat ≤ (r-(m-2))/(2*(m-1)) := (Nat.le_div_iff_mul_le (by omega : 0 < 2*(m-1))).mpr hprod
      rw [← hqnatCast]
      exact_mod_cast hdiv
  rw [parityLevel, ite_eq_right hr, ite_eq_right (not_lt.mpr hr'), ite_eq_right ho, hq]
  omega
private def centeredAt (r : ℕ) (z : ℤ) : Prop :=
  -(r : ℤ) ≤ z ∧ z ≤ r ∧ z % 2 = (r : ℤ) % 2

private theorem centeredAt_iff {r : ℕ} {z : ℤ} : centeredAt r z ↔
    ∃ t : Fin (r+1), z = 2*(t.val : ℤ)-r := by
  unfold centeredAt
  constructor
  · rintro ⟨hl,hu,hp⟩
    let q := (z+r)/2
    have hq : 0 ≤ q := by dsimp [q]; omega
    have hqval : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    have ht : q.toNat < r+1 := by dsimp [q] at hqval; omega
    refine ⟨⟨q.toNat,ht⟩,?_⟩
    change z=2*(q.toNat:ℤ)-r
    rw [hqval]
    dsimp [q]
    omega
  · rintro ⟨t,rfl⟩
    have ht := t.isLt
    omega

private theorem equal_light_probe {m r : ℕ} (hm : 3 ≤ m) :
    ∃ y0 q : ℤ, centeredAt r y0 ∧ centeredAt r q ∧ 0 ≤ q ∧
      parityLevel m r ≤ (m:ℤ)*q-y0 ∧
      parityLevel m r ≤ y0+(2-(m:ℤ))*q := by
  by_cases hr : Even r
  · obtain ⟨h,hh⟩ := hr
    have hre : r=2*h := by omega
    rw [hre]
    let q : ℤ := 2*(h/(m-1) : ℕ)
    let y0 := ((m:ℤ)-1)*q
    have hq : 0 ≤ q := by positivity
    have hz : y0 ≤ 2*(h:ℤ) := by
      have hn := Nat.div_mul_le_self h (m-1)
      have hn' : ((h/(m-1) : ℕ):ℤ)*((m-1:ℕ):ℤ) ≤ h := by exact_mod_cast hn
      have hcast : ((m-1:ℕ):ℤ)=(m:ℤ)-1 := by omega
      rw [hcast] at hn'
      dsimp [y0,q]
      nlinarith
    have hqz : q ≤ y0 := by
      have hmul := mul_nonneg (show 0 ≤ (m:ℤ)-2 by omega) hq
      dsimp [y0]
      nlinarith
    have hlevel : parityLevel m (2*h) = q := by
      rw [parityLevel_even_r (by use h; omega)]
      have he : (2*h)/2=h := by omega
      simp [he,q]
    have hqeven : q % 2 = 0 := by dsimp [q]; omega
    have hzeven : y0 % 2 = 0 := by
      dsimp [y0,q]
      rw [← mul_assoc, mul_comm ((m:ℤ)-1) 2, mul_assoc]
      omega
    refine ⟨y0,q,?_,?_,hq,?_,?_⟩
    · unfold centeredAt
      constructor
      · have hz0 := hq.trans hqz
        omega
      · exact ⟨by omega,by omega⟩
    · unfold centeredAt
      exact ⟨by omega,by omega,by omega⟩
    · rw [hlevel]
      dsimp [y0]
      nlinarith
    · rw [hlevel]
      dsimp [y0]
      nlinarith
  · have hrOdd : r % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hr)
    have hrOdd' : (r:ℤ)%2=1 := by omega
    by_cases hsmall : r < m-2
    · have hr1 : 1 ≤ r := by omega
      have hlevel : parityLevel m r = (r:ℤ)+2-m := by simp [parityLevel,hr,hsmall]
      refine ⟨r,1,?_,?_,by norm_num,?_,?_⟩
      · unfold centeredAt; omega
      · unfold centeredAt; omega
      · rw [hlevel]; omega
      · rw [hlevel]; omega
    · have hlarge := Nat.le_of_not_gt hsmall
      by_cases hmEven : Even m
      · have hr1 : m-1 ≤ r := by
          by_contra h
          obtain ⟨a,ha⟩:=hmEven
          omega
        let u := (r-(m-1))/(2*(m-1))
        let q : ℤ := 2*(u:ℤ)+1
        let y0 := ((m:ℤ)-1)*q
        have hq : 0 ≤ q := by dsimp [q]; positivity
        have hlevel : parityLevel m r = q := by simp [parityLevel,hr,hsmall,hmEven,q,u]
        have hqz : q ≤ y0 := by
          have hmul := mul_nonneg (show 0 ≤ (m:ℤ)-2 by omega) hq
          dsimp [y0]; nlinarith
        have hz : y0 ≤ r := by
          have h := Nat.div_mul_le_self (r-(m-1)) (2*(m-1))
          have h' : (u:ℤ)*(2*((m-1:ℕ):ℤ)) ≤ ((r-(m-1):ℕ):ℤ) := by exact_mod_cast h
          have hcast : ((m-1:ℕ):ℤ)=(m:ℤ)-1 := by omega
          have hcast' : ((r-(m-1):ℕ):ℤ)=(r:ℤ)-((m:ℤ)-1) := by omega
          rw [hcast,hcast'] at h'
          dsimp [y0,q]; nlinarith
        have hqodd : q % 2 = 1 := by dsimp [q]; omega
        have hmOdd : (((m:ℤ)-1)%2)=1 := by obtain ⟨a,ha⟩:=hmEven; omega
        have hzodd : y0 % 2=1 := by dsimp [y0]; rw [Int.mul_emod, hmOdd, hqodd]; decide
        refine ⟨y0,q,?_,?_,hq,?_,?_⟩
        · unfold centeredAt; omega
        · unfold centeredAt; omega
        · rw [hlevel]; dsimp [y0]; nlinarith
        · rw [hlevel]; dsimp [y0]; nlinarith
      · let u := (r-(m-2))/(2*(m-1))
        let p : ℤ := 2*(u:ℤ)
        let q := p+1
        let y0 := ((m:ℤ)-2)*q+p
        have hp : 0 ≤ p := by positivity
        have hq : 0 ≤ q := by dsimp [q]; positivity
        have hlevel : parityLevel m r = p := by simp [parityLevel,hr,hsmall,hmEven,p,u]
        have hqz : q ≤ y0 := by
          have hmul := mul_nonneg (show 0 ≤ (m:ℤ)-3 by omega) hq
          dsimp [y0]; nlinarith
        have hz : y0 ≤ r := by
          have h := Nat.div_mul_le_self (r-(m-2)) (2*(m-1))
          have h' : (u:ℤ)*(2*((m-1:ℕ):ℤ)) ≤ ((r-(m-2):ℕ):ℤ) := by exact_mod_cast h
          have hcast : ((m-1:ℕ):ℤ)=(m:ℤ)-1 := by omega
          have hcast' : ((r-(m-2):ℕ):ℤ)=(r:ℤ)-((m:ℤ)-2) := by omega
          rw [hcast,hcast'] at h'
          dsimp [y0,q,p]; nlinarith
        have hpeven : p % 2 = 0 := by dsimp [p]; omega
        have hqodd : q % 2 = 1 := by dsimp [q]; omega
        have hmOdd : (((m:ℤ)-2)%2)=1 := by
          have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hmEven)
          omega
        have hzodd : y0 % 2=1 := by dsimp [y0]; rw [Int.add_emod, Int.mul_emod, hmOdd, hqodd, hpeven]; decide
        refine ⟨y0,q,?_,?_,hq,?_,?_⟩
        · unfold centeredAt; omega
        · unfold centeredAt; omega
        · rw [hlevel]; dsimp [y0,q]; nlinarith
        · rw [hlevel]; dsimp [y0]; nlinarith
private def familySigns {m : ℕ} (first : Bool) (lights : Fin m → Bool) : Prop :=
  (first = false ∧ ∀ j, lights j = true) ∨
    (first = true ∧ ∃ j, lights j = true)

private def signInt (s : Bool) : ℤ := if s then 1 else -1

private def probeDot {m : ℕ} (y0 : ℤ) (y : Fin m → ℤ) (first : Bool) (lights : Fin m → Bool) : ℤ :=
  signInt first*y0+∑ j, signInt (lights j)*y j

private theorem dot_star {m : ℕ} (y0 : ℤ) (y : Fin m → ℤ) :
    probeDot y0 y false (fun _ => true) = (∑ j,y j)-y0 := by
  simp [probeDot,signInt]
  omega

private theorem dot_pick {m : ℕ} (y0 : ℤ) (y : Fin m → ℤ) (j : Fin m) :
    probeDot y0 y true (fun i => decide (i=j)) = y0+2*y j-∑ i,y i := by
  classical
  unfold probeDot signInt
  have he : (∑ i : Fin m, ((if decide (i=j) then (1:ℤ) else -1)*y i)) =
      ∑ i : Fin m, ((if i=j then 2*y j else 0)-y i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i=j
    · subst i; simp; omega
    · simp [hij]
  simp only [ite_true,one_mul]
  rw [he,Finset.sum_sub_distrib]
  simp
  omega

private theorem even_probe_parity {m r : ℕ} (y0 : ℤ) (y : Fin m → ℤ) (hy0 : centeredAt r y0)
    (hy : ∀ j, centeredAt r (y j)) (first : Bool) (lights : Fin m → Bool) :
    probeDot y0 y first lights % 2 = ((m:ℤ)+1)*(r:ℤ)%2 := by
  unfold centeredAt at hy0 hy
  have hsign (s : Bool) (z : ℤ) : signInt s*z%2=z%2 := by cases s <;> simp [signInt]
  have hsum : (∑ j, signInt (lights j)*y j) % 2 = (∑ _j : Fin m, (r:ℤ)) % 2 := by
    calc
      _ = (∑ j, (signInt (lights j)*y j)%2) % 2 := Finset.sum_int_mod _ _ _
      _ = (∑ _j : Fin m, (r:ℤ)%2) % 2 := congrArg (· % 2)
        (Finset.sum_congr rfl fun j _ => (hsign _ _).trans (hy j).2.2)
      _ = _ := (Finset.sum_int_mod _ _ _).symm
  unfold probeDot
  rw [Int.add_emod, hsign, hy0.2.2, hsum, ← Int.add_emod]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [add_mul, one_mul, add_comm]

private theorem dot_negative_lights {m : ℕ} (y0 : ℤ) (y : Fin m → ℤ) :
    probeDot y0 y true (fun i => decide (y i<0)) = y0-∑ i, |y i| := by
  unfold probeDot signInt
  have he : (∑ i : Fin m, ((if decide (y i<0) then (1:ℤ) else -1)*y i)) = ∑ i, -|y i| := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : y i < 0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]
  rw [he,Finset.sum_neg_distrib]
  simp
  omega

private theorem uniform_probe_dominates {m : ℕ} (first : Bool) (lights : Fin m → Bool)
    (h : familySigns first lights) (y0 q : ℤ) (hq : 0 ≤ q) :
    min ((m:ℤ)*q-y0) (y0+(2-(m:ℤ))*q) ≤ probeDot y0 (fun _ => q) first lights := by
  rcases h with ⟨rfl,hall⟩|⟨rfl,⟨j,hj⟩⟩
  · have e : lights = fun _ => true := funext hall
    rw [e,dot_star]
    simp
  · have hle : (∑ i : Fin m, signInt (decide (i=j))*q) ≤ ∑ i, signInt (lights i)*q := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hij : i=j
      · subst i; simp [hj]
      · cases lights i
        · simp [signInt,hij]
        · simp [signInt,hij]
          omega
    have hdot : probeDot y0 (fun _ => q) true (fun i => decide (i=j)) ≤ probeDot y0 (fun _ => q) true lights := by
      unfold probeDot
      exact add_le_add_right hle _
    rw [dot_pick] at hdot
    simp at hdot
    exact (min_le_right _ _).trans (by linarith)
private theorem grid_upper_level {m r : ℕ} (hm : 3 ≤ m) (y0 : ℤ) (y : Fin m → ℤ)
    (hy0 : centeredAt r y0) (hy : ∀ j, centeredAt r (y j)) :
    ∃ first lights, familySigns first lights ∧ probeDot y0 y first lights ≤ parityLevel m r := by
  classical
  by_contra! h
  let p := parityLevel m r+1
  have hstar : p ≤ (∑ i,y i)-y0 := by
    have hs := h false (fun _ => true) (Or.inl ⟨rfl,fun _ => rfl⟩)
    rw [dot_star] at hs
    omega
  have hpick (j : Fin m) : p ≤ y0+2*y j-∑ i,y i := by
    have hj := h true (fun i => decide (i=j)) (Or.inr ⟨rfl,⟨j,by simp⟩⟩)
    rw [dot_pick] at hj
    omega
  have hpr (n : ℤ) (hpar : ∀ first lights, probeDot y0 y first lights % 2 = n % 2)
      (hn : (parityLevel m r)%2=n%2) :
      (parityLevel m r)+2 ≤ (∑ i,y i)-y0 ∧
        ∀ j, (parityLevel m r)+2 ≤ y0+2*y j-∑ i,y i := by
    have hstarpar := hpar false (fun _ => true)
    rw [dot_star] at hstarpar
    refine ⟨by omega,?_⟩
    intro j
    have hparj := hpar true (fun i => decide (i=j))
    rw [dot_pick] at hparj
    have := hpick j
    omega
  have hpar := even_probe_parity y0 y hy0 hy
  by_cases hr : Even r
  · obtain ⟨a,ha⟩ := hr
    have hre : r=2*a := by omega
    have hlev : parityLevel m r % 2 = 0 := by rw [hre,parityLevel_even_r (by use a; omega)]; omega
    have hprod : ((m:ℤ)+1)*(r:ℤ)%2=0 := by rw [hre, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm _ (2:ℤ), mul_assoc]; omega
    have ⟨hs,hp⟩ := hpr 0 (fun s l => (hpar s l).trans (by rw [hprod]; decide)) (by simpa using hlev)
    have hlight := all_light_ge y0 _ y hs hp
    have hsum := summed_probe_bound hm y0 (parityLevel m r+2) (parityLevel m r+2) y hlight hp
    have hb : ((m:ℤ)-1)*(parityLevel m r+2) ≤ 2*(a:ℤ) := by
      have hz := hy0.2.1
      rw [hre, Nat.cast_mul, Nat.cast_ofNat] at hz
      nlinarith
    have hP : Even (parityLevel m r+2) := by rw [Int.even_iff]; omega
    have hk := bounded_even_r hm _ hP hb
    rw [← hre] at hk
    omega
  · have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hr)
    have hrmod : (r:ℤ)%2=1 := by omega
    by_cases hsmall : r < m-2
    · have hlev : parityLevel m r = (r:ℤ)+2-m := by simp [parityLevel,hr,hsmall]
      by_cases hpos : ∀ j, 1 ≤ y j
      · obtain ⟨j,hj⟩ := even_small_positive_bound hm r y0 y hy0.2.1 hpos
        have hge := hpick j
        dsimp [p] at hge
        rw [hlev] at hge
        omega
      · push Not at hpos
        obtain ⟨j,hj⟩ := hpos
        have hneg : y j < 0 := by have := (hy j).2.2; omega
        have hlt := h true (fun i => decide (y i<0)) (Or.inr ⟨rfl,⟨j,by simp [hneg]⟩⟩)
        rw [dot_negative_lights] at hlt
        rw [hlev] at hlt
        have hs : (m:ℤ) ≤ ∑ i, |y i| := by
          have hpoint (i : Fin m) : (1:ℤ) ≤ |y i| := by
            have hi := (hy i).2.2
            by_cases hle : 0 ≤ y i
            · rw [abs_of_nonneg hle]
              omega
            · rw [abs_of_neg (lt_of_not_ge hle)]
              omega
          simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i))
        have hz := hy0.2.1
        omega
    · have hlarge := Nat.le_of_not_gt hsmall
      by_cases hme : Even m
      · have hm0 : (m:ℤ)%2=0 := by obtain ⟨a,ha⟩ := hme; omega
        have hprod : ((m:ℤ)+1)*(r:ℤ)%2=1 := by rw [Int.mul_emod,Int.add_emod,hm0,hrmod]; decide
        have hlev : parityLevel m r % 2=1 := by simp only [parityLevel,ite_eq_right hr,ite_eq_right hsmall,ite_eq_left hme]; omega
        have ⟨hs,hp⟩ := hpr 1 (fun s l => (hpar s l).trans (by rw [hprod]; decide)) (by simpa using hlev)
        have hlight := all_light_ge y0 _ y hs hp
        have hsum := summed_probe_bound hm y0 (parityLevel m r+2) (parityLevel m r+2) y hlight hp
        have hb : ((m:ℤ)-1)*(parityLevel m r+2) ≤ r := by
          have hz := hy0.2.1
          nlinarith
        have hP : Odd (parityLevel m r+2) := by rw [Int.odd_iff]; omega
        have hk := bounded_odd_r_even_m hm hr hme hlarge _ hP hb
        omega
      · have hm0 : (m:ℤ)%2=1 := by have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hme); omega
        have hprod : ((m:ℤ)+1)*(r:ℤ)%2=0 := by rw [Int.mul_emod,Int.add_emod,hm0,hrmod]; decide
        have hlev : parityLevel m r % 2=0 := by simp only [parityLevel,ite_eq_right hr,ite_eq_right hsmall,ite_eq_right hme]; omega
        have ⟨hs,hp⟩ := hpr 0 (fun s l => (hpar s l).trans (by rw [hprod]; decide)) (by simpa using hlev)
        have hlight := all_light_ge y0 _ y hs hp
        have hlight' (j : Fin m) : parityLevel m r+3 ≤ y j := by
          have := hlight j
          have := (hy j).2.2
          omega
        have hsum := summed_probe_bound hm y0 (parityLevel m r+2) (parityLevel m r+3) y hlight' hp
        have hb : ((m:ℤ)-1)*(parityLevel m r+2)+((m:ℤ)-2) ≤ r := by
          have hz := hy0.2.1
          nlinarith
        have hP : Even (parityLevel m r+2) := by rw [Int.even_iff]; omega
        have hk := bounded_odd_r_odd_m hr hm hme hlarge _ hP hb
        omega

private theorem exact_family_grid_level {m r : ℕ} (hm : 3 ≤ m) :
    (∀ y0 y, centeredAt r y0 → (∀ j : Fin m, centeredAt r (y j)) →
      ∃ first lights, familySigns first lights ∧ probeDot y0 y first lights ≤ parityLevel m r) ∧
    ∃ y0 y, centeredAt r y0 ∧ (∀ j : Fin m, centeredAt r (y j)) ∧
      ∀ first lights, familySigns first lights → parityLevel m r ≤ probeDot y0 y first lights := by
  refine ⟨fun y0 y hy0 hy => grid_upper_level hm y0 y hy0 hy,?_⟩
  obtain ⟨y0,q,hy0,hq,hq0,hstar,hpick⟩ := equal_light_probe (r := r) hm
  refine ⟨y0,fun _ => q,hy0,fun _ => hq,fun first lights hs => ?_⟩
  exact (le_min hstar hpick).trans (uniform_probe_dominates first lights hs y0 q hq0)

#print axioms exact_family_grid_level
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity

private def familyL (m : ℕ) : Fin (m+1) → ℕ := fun _ => 1
private def familyR (m : ℕ) : Fin (m+1) → ℕ := Fin.cons m (fun _ => 2)

private theorem all_bilateral {m : ℕ} (hm : 3 ≤ m) : bilateralAxes (familyL m) (familyR m) = Finset.univ := by
  ext i
  simp only [bilateralAxes,Finset.mem_filter,Finset.mem_univ,true_and,familyL,Nat.zero_lt_one,familyR]
  refine ⟨fun _ => trivial,fun _ => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (by omega : 0 < m)
  · simp

private theorem feasible_family {m : ℕ} (hm : 3 ≤ m) (σ : Fin (m+1) → Bool) :
    feasible (familyL m) (familyR m) (2*m+1) σ ↔ familySigns (σ 0) (fun j => σ j.succ) := by
  classical
  simp only [feasible,orientedCapacity,all_bilateral hm,Finset.mem_univ,ite_true]
  rw [Fin.sum_univ_succ]
  simp only [familyL,familyR,Fin.cons_zero,Fin.cons_succ]
  let P := Finset.univ.filter (fun j : Fin m => σ j.succ = true)
  have he : (∑ j : Fin m, if σ j.succ then (2:ℕ) else 1) = m+P.card := by
    have eq : (fun j : Fin m => if σ j.succ then (2:ℕ) else 1) =
        fun j => 1+(if σ j.succ then 1 else 0) := by
      funext j
      by_cases hj : σ j.succ = true <;> simp [hj]
    rw [eq,Finset.sum_add_distrib,← Finset.sum_filter]
    simp [P]
  rw [he]
  have hp : P.card ≤ m := by
    simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin m)))
  by_cases hsig : σ 0 = true
  · simp only [hsig,ite_true,familySigns,Bool.true_eq_false,false_and,false_or,true_and]
    constructor
    · intro h
      have hnon : P.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j,hj⟩ := hnon
      exact ⟨j,(Finset.mem_filter.mp hj).2⟩
    · rintro ⟨j,hj⟩
      have hnon : P.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      have := hnon.card_pos
      omega
  · have hf : σ 0 = false := Bool.eq_false_iff.mpr hsig
    simp only [hf,familySigns,Bool.false_eq_true,ite_false,false_and,or_false,true_and]
    constructor
    · intro h j
      have hc : P.card = (Finset.univ : Finset (Fin m)).card := by simp; omega
      have heq : P = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hc.ge
      have hj : j ∈ P := heq.symm ▸ Finset.mem_univ _
      exact (Finset.mem_filter.mp hj).2
    · intro hall
      have hP : P=Finset.univ := by ext j; simp [P,hall j]
      rw [hP]
      simp
      omega

private theorem net_saving_family {m w : ℕ} (hm : 3 ≤ m) (hw : 0 < w)
    (σ : Fin (m+1) → Bool) (t : Point (m+1) w) :
    2*((∑ i ∈ bilateralAxes (familyL m) (familyR m), probeValue σ t i : ℕ):ℤ) =
      ((m:ℤ)+1)*((w:ℤ)-1) - probeDot ((w:ℤ)-1-2*(t 0).val)
        (fun i => (w:ℤ)-1-2*(t i.succ).val) (σ 0) (fun i => σ i.succ) := by
  rw [all_bilateral hm, Nat.cast_sum, Finset.mul_sum]
  have heq : (∑ i : Fin (m+1), 2*(probeValue σ t i : ℤ)) =
      ∑ i : Fin (m+1), ((w:ℤ)-1-signInt (σ i)*((w:ℤ)-1-2*(t i).val)) := by
    apply Finset.sum_congr rfl
    intro i _
    have ht := (t i).isLt
    by_cases hσ : σ i = true
    · simp [probeValue,signInt,hσ]
    · have ht' : (t i).val ≤ w-1 := by omega
      have hw' : 1 ≤ w := hw
      simp [probeValue,signInt,hσ,Nat.cast_sub ht',Nat.cast_sub hw']
      omega
  rw [heq,Finset.sum_sub_distrib,Fin.sum_univ_succ (f := fun i => signInt (σ i)*((w:ℤ)-1-2*(t i).val))]
  simp [probeDot]
  rw [mul_sub, mul_one]
def tickFormula (m w : ℕ) : ℕ :=
  w*(2*m+1) - (((m:ℤ)+1)*((w:ℤ)-1)-parityLevel m (w-1)).toNat/2

/-- The asymmetric family has an exact width- and parity-dependent minimum full-target tick. -/
theorem family_exact_tick {m w : ℕ} (hm : 3 ≤ m) (hw : 0 < w) :
    (∃ S : Set (Offset (m+1)),
      (∀ s ∈ S, coarseBox (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) s) ∧
      Closest S (2*m+1) ∧
      FullAfter (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) w S (tickFormula m w)) ∧
    ∀ n, (∃ S : Set (Offset (m+1)),
      (∀ s ∈ S, coarseBox (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) s) ∧
      Closest S (2*m+1) ∧ FullAfter (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) w S n) →
      tickFormula m w ≤ n := by
  change (∃ S, (∀ s ∈ S, coarseBox (familyL m) (familyR m) s) ∧
    Closest S (2*m+1) ∧ FullAfter (familyL m) (familyR m) w S (tickFormula m w)) ∧
    ∀ n, (∃ S, (∀ s ∈ S, coarseBox (familyL m) (familyR m) s) ∧
      Closest S (2*m+1) ∧ FullAfter (familyL m) (familyR m) w S n) → tickFormula m w ≤ n
  classical
  let r := w-1
  have hr : w=r+1 := by dsimp [r]; omega
  have hc : (r:ℤ)=(w:ℤ)-1 := by dsimp [r]; omega
  let q := parityLevel m r
  let k := m+1
  let D := 2*m+1
  let savingBound := ((k:ℤ)*(r:ℤ)-q).toNat/2
  have htick : tickFormula m w = w*D-savingBound := by
    unfold tickFormula D savingBound k q
    rw [Nat.cast_add, Nat.cast_one, hc]
  have hD : (bilateralAxes (familyL m) (familyR m)).card ≤ D := by
    rw [all_bilateral hm]; simp [D]; omega
  have ⟨hupper, y0,y,hy0,hy,hbest⟩ := exact_family_grid_level (r := r) hm
  have hfin0 := centeredAt_iff.mp hy0
  choose u hu using fun i => centeredAt_iff.mp (hy i)
  obtain ⟨u0,hu0⟩ := hfin0
  let tstar : Point (m+1) w := Fin.cons
    ⟨r-u0.val, by have h := u0.isLt; omega⟩
    (fun i => ⟨r-(u i).val, by have h := (u i).isLt; omega⟩)
  have ht0 : (w:ℤ)-1-2*(tstar 0).val=y0 := by
    simp only [tstar,Fin.cons_zero]
    have h := u0.isLt
    omega
  have htt (i : Fin m) : (w:ℤ)-1-2*(tstar i.succ).val=y i := by
    simp only [tstar,Fin.cons_succ]
    have h := (u i).isLt
    have hh := hu i
    omega
  have eqstar (σ : Fin (m+1) → Bool) :
      2*((∑ i ∈ bilateralAxes (familyL m) (familyR m), probeValue σ tstar i : ℕ):ℤ) =
        (k:ℤ)*(r:ℤ) - probeDot y0 y (σ 0) (fun i => σ i.succ) := by
    have h := net_saving_family hm hw σ tstar
    rw [ht0, show (fun i : Fin m => (w:ℤ)-1-2*(tstar i.succ).val)=y from funext htt, ← hc] at h
    simpa only [k,Nat.cast_add,Nat.cast_one] using h
  constructor
  · apply (timing_criterion hw _ _ D _ hD).mpr
    intro t
    let y0' := (w:ℤ)-1-2*(t 0).val
    let y' : Fin m → ℤ := fun i => (w:ℤ)-1-2*(t i.succ).val
    have hin (i : Fin (m+1)) : centeredAt r ((w:ℤ)-1-2*(t i).val) := by
      unfold centeredAt
      have h := (t i).isLt
      omega
    obtain ⟨first,lights,hfeas,hlevel⟩ := hupper y0' y' (hin 0) (fun i => hin i.succ)
    let σ : Fin (m+1) → Bool := Fin.cons first lights
    have hσ : feasible (familyL m) (familyR m) D σ :=
      (feasible_family hm σ).mpr (by simpa [σ] using hfeas)
    have heq := net_saving_family hm hw σ t
    change probeDot y0' y' (σ 0) (fun i => σ i.succ) ≤ q at hlevel
    change 2*((∑ i ∈ bilateralAxes (familyL m) (familyR m), probeValue σ t i : ℕ):ℤ) =
      (k:ℤ)*((w:ℤ)-1)-probeDot y0' y' (σ 0) (fun i => σ i.succ) at heq
    rw [← hc] at heq
    have hsave : savingBound ≤ ∑ i ∈ bilateralAxes (familyL m) (familyR m), probeValue σ t i := by
      unfold savingBound
      omega
    refine ⟨σ,hσ,?_⟩
    rw [htick]
    omega
  · intro n hA
    obtain ⟨σ,hσ,ht⟩ := (timing_criterion hw _ _ D n hD).mp hA tstar
    have hσ' := (feasible_family hm σ).mp hσ
    have hdot := hbest _ _ hσ'
    have heq := eqstar σ
    have hsave : (∑ i ∈ bilateralAxes (familyL m) (familyR m), probeValue σ tstar i) ≤ savingBound := by
      unfold savingBound
      omega
    rw [htick]
    omega

#print axioms family_exact_tick

end D5.S3.Combinatorics.Polycubes.FamilyFillParity
