/- GID: D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual unit-modulus gibonacci recurrences have exact symbolic polynomial multiplier classification. -/

import D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers

namespace D5.S1.Recurrence.Glampe.GlampePeriodicUnitMultipliers
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open scoped BigOperators

theorem gib_unit_period (a b r : ℤ) (hr : r^2=1) (n : ℕ) :
    gib a b r (-1) n = gib a b r (-1) (n%6) := by
  have hshift (i : ℕ) : gib a b r (-1) (i+6)=1*gib a b r (-1) i := by
    simpa using torsion_three_shift a b r 1 hr i
  have h := gib_shift_mul a b r (-1) 1 6 hshift (n%6) (n/6)
  simpa [Nat.mod_add_div] using h

theorem gib_unit_even (a b r : ℤ) (hr : r^2=1) (n : ℕ) (he : Even n) :
    gib a b r (-1) n = if n%6=0 then a else if n%6=2 then r*b-a else -r*b := by
  rw [gib_unit_period a b r hr n]
  have hlt : n%6<6 := Nat.mod_lt _ (by decide)
  have hn : n%6%2=0 := by rw [Nat.even_iff] at he; omega
  generalize n%6=j at *
  interval_cases j <;> norm_num at hn <;> norm_num
  · simpa using gib_two a b r 1
  · have h := gib_four a b r 1
    rw [pow_succ r 2,hr] at h
    simp at h
    linear_combination h

theorem even_pair (a b r : ℤ) (hr : r^2=1) (n k : ℕ) (he : Even n) :
    (gib a b r (-1) n = a ∧ gib a b r (-1) (k*n)=a) ∨
    (gib a b r (-1) n = r*b-a ∧
      gib a b r (-1) (k*n)= if k%3=0 then a else if k%3=1 then r*b-a else -r*b) ∨
    (gib a b r (-1) n = -r*b ∧
      gib a b r (-1) (k*n)= if k%3=0 then a else if k%3=1 then -r*b else r*b-a) := by
  rw [gib_unit_even a b r hr n he, gib_unit_even a b r hr (k*n) (he.mul_left k)]
  have hlt : n%6<6 := Nat.mod_lt _ (by decide)
  have hn : n%6%2=0 := by rw [Nat.even_iff] at he; omega
  have hkl : k%6<6 := Nat.mod_lt _ (by decide)
  have hkm : k%3=k%6%3 := by omega
  rw [Nat.mul_mod k n,hkm]
  generalize n%6=j at *
  generalize k%6=i at *
  interval_cases j <;> norm_num at hn <;>
    interval_cases i <;> norm_num

/-- A quadratic interpolates the swap of two points while fixing the third. -/
theorem quadratic_swap {K : Type*} [Field K] (x y z : K) (hxy : x≠y) (hxz : x≠z) :
    ∃ c₀ c₁ c₂ : K, c₀+c₁*x+c₂*x^2=x ∧ c₀+c₁*y+c₂*y^2=z ∧ c₀+c₁*z+c₂*z^2=y := by
  by_cases hyz : y=z
  · exact ⟨0,1,0,by simp,by simp [hyz],by simp [hyz]⟩
  let A := -1/(y-x)
  let B := -1/(z-x)
  refine ⟨A*x*z+B*x*y,1-A*(x+z)-B*(x+y),A+B,?_⟩
  have hxy' : y-x≠0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hxz' : z-x≠0 := sub_ne_zero.mpr (Ne.symm hxz)
  constructor
  · ring
  constructor
  · dsimp [A,B]; field_simp; ring
  · dsimp [A,B]; field_simp; ring

def Quad (K : Type*) [Field K] (c₀ c₁ c₂ t : K) : K :=
  c₀+c₁*t+c₂*t^2

theorem even_quadratic_exists {K : Type*} [Field K] [CharZero K] (a b r : ℤ) (k : ℕ)
    (hr : r^2=1) (h : k%3≠2 ∨ (b≠2*r*a ∧ b≠ -r*a)) :
    ∃ c₀ c₁ c₂ : K, ∀ n : ℕ, Even n →
      (gib a b r (-1) (k*n):K) = Quad K c₀ c₁ c₂ (gib a b r (-1) n:K) := by
  let x : K := a
  let y : K := (r*b-a : ℤ)
  let z : K := (-r*b : ℤ)
  have hklt := Nat.mod_lt k (by decide : 0<3)
  have hs : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases hs with hk|hk|hk
  · refine ⟨x,0,0,?_⟩
    intro n he
    rcases even_pair a b r hr n k he with h'|h'|h' <;> simp [Quad,x,h'.2,hk]
  · refine ⟨0,1,0,?_⟩
    intro n he
    rcases even_pair a b r hr n k he with h'|h'|h' <;> simp [Quad,h'.1,h'.2,hk]
  · have hb := h.resolve_left (by simp [hk])
    have hxy : x≠y := by
      intro he; have hi : a=r*b-a := by dsimp [x,y] at he; exact_mod_cast he
      apply hb.1
      linear_combination -r*hi- b*hr
    have hxz : x≠z := by
      intro he; have hi : a= -r*b := by dsimp [x,z] at he; exact_mod_cast he
      apply hb.2
      linear_combination r*hi - b*hr
    obtain ⟨c₀,c₁,c₂,hx,hy,hz⟩ := quadratic_swap x y z hxy hxz
    refine ⟨c₀,c₁,c₂,?_⟩
    intro n he
    rcases even_pair a b r hr n k he with h'|h'|h'
    · simpa [Quad,h'.1,h'.2,x] using hx.symm
    · simpa [Quad,h'.1,h'.2,hk,y,z] using hy.symm
    · simpa [Quad,h'.1,h'.2,hk,y,z] using hz.symm

def quadCoeffs {K : Type*} [Field K] (k : ℕ) (c₀ c₁ c₂ : K) (i : Fin (k+1)) : K :=
  if i.val=0 then c₀ else if i.val=1 then c₁ else if i.val=2 then c₂ else 0

theorem quadCoeffs_sum {K : Type*} [Field K] (k : ℕ) (hk : 2≤k) (c₀ c₁ c₂ x : K) :
    (∑ i : Fin (k+1), quadCoeffs k c₀ c₁ c₂ i*x^i.val) = Quad K c₀ c₁ c₂ x := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  subst k
  rw [Nat.add_comm 2 m]
  unfold quadCoeffs
  rw [show m+2+1=m+1+1+1 by omega]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [Quad]
  rw [Nat.mod_eq_of_lt (show 2<m+1+1+1 by omega)]
  norm_num
  ring

theorem even_sum_admits {K : Type*} [Field K] [CharZero K] (a b r : ℤ) (k : ℕ)
    (hr : r^2=1) (c : Fin (k+1) → K)
    (H : ∀ n : ℕ, Even n → (gib a b r (-1) (k*n):K) =
      ∑ i, c i * (gib a b r (-1) n : K)^i.val) :
    Admits K a b r (-1) k := by
  have hr' : r=1 ∨ r=-1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hr)
  rcases hr' with rfl|rfl
  · refine ⟨c,fun i => decide (Odd (k+i.val)),?_⟩
    intro n
    by_cases he : Even n
    · simpa [he.neg_one_pow] using H n he
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have hem : Even (n+3) := Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
      have hshift (j : ℕ) : gib a b 1 (-1) (j+3)=(-1)*gib a b 1 (-1) j := by
        simpa using torsion_three_half_shift a b 1 1 (by decide) j
      have hm := H (n+3) hem
      rw [show k*(n+3)=k*n+3*k by ring,
        gib_shift_mul a b 1 (-1) (-1) 3 hshift (k*n) k, hshift n] at hm
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_pow] at hm
      have hkk : (-1:K)^(k+k)=1 := (show Even (k+k) from ⟨k,rfl⟩).neg_one_pow
      calc
        (gib a b 1 (-1) (k*n):K) = (-1:K)^k*((-1:K)^k*(gib a b 1 (-1) (k*n):K)) := by
          rw [←mul_assoc,←pow_add,hkk,one_mul]
        _ = (-1:K)^k * ∑ i, c i*((-1:K)^i.val*(gib a b 1 (-1) n:K)^i.val) := by rw [hm]
        _ = ∑ i, c i*((-1:K)^(k+i.val))*(gib a b 1 (-1) n:K)^i.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [pow_add]
          ring
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hio : Odd (k+i.val)
          · simp [hio,hio.neg_one_pow,ho.neg_one_pow]
          · have hie : Even (k+i.val) := Nat.not_odd_iff_even.mp hio
            simp [hio,hie.neg_one_pow]
  · refine ⟨c,fun _ => false,?_⟩
    intro n
    by_cases he : Even n
    · simpa using H n he
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have hem : Even (n+3) := Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
      have hshift (j : ℕ) : gib a b (-1) (-1) (j+3)=1*gib a b (-1) (-1) j := by
        simpa using torsion_three_half_shift a b (-1) 1 (by decide) j
      have hm := H (n+3) hem
      rw [show k*(n+3)=k*n+3*k by ring,
        gib_shift_mul a b (-1) (-1) 1 3 hshift (k*n) k,hshift n] at hm
      simpa using hm

theorem unit_periodic_suff {K : Type*} [Field K] [CharZero K] (a b r : ℤ) (k : ℕ)
    (hr : r^2=1) (hk : 2≤k) (h : k%3≠2 ∨ (b≠2*r*a ∧ b≠ -r*a)) :
    Admits K a b r (-1) k := by
  obtain ⟨c₀,c₁,c₂,H⟩ := even_quadratic_exists (K:=K) a b r k hr h
  apply even_sum_admits a b r k hr (quadCoeffs k c₀ c₁ c₂)
  intro n he
  rw [quadCoeffs_sum k hk]
  exact H n he

theorem unit_periodic_necessary {K : Type*} [Field K] [CharZero K] (a b r : ℤ) (k : ℕ)
    (hr : r^2=1) (hab : a≠0 ∨ b≠0) (H : Admits K a b r (-1) k) :
    k%3≠2 ∨ (b≠2*r*a ∧ b≠ -r*a) := by
  by_cases hk : k%3=2
  · right; constructor
    · intro hb
      have ha : a≠0 := by intro hz; apply hab.resolve_left (fun h=>h hz); rw [hb,hz]; ring
      have h2 : gib a b r (-1) 2=a := by rw [gib_two,hb]; linear_combination (2*a)*hr
      have ht : gib a b r (-1) (k*2)= -2*a := by
        rw [gib_unit_even a b r hr (k*2) (show Even (k*2) from ⟨k,by ring⟩),show (k*2)%6=4 by omega]
        simp [hb]
        linear_combination (2*a)*hr
      obtain ⟨c,mask,H⟩ := H
      have H0 := H 0
      have H2 := H 2
      simp [h2,ht,(show Even (2:ℕ) by decide).neg_one_pow] at H0 H2
      have hEq : (a:K)=-(2*(a:K)) := H0.trans H2.symm
      have hI : a=-(2*a) := by exact_mod_cast hEq
      omega
    · intro hb
      have ha : a≠0 := by intro hz; apply hab.resolve_left (fun h=>h hz); rw [hb,hz]; ring
      have h4 : gib a b r (-1) 4=a := by
        rw [gib_unit_even a b r hr 4 (by decide)]
        norm_num
        rw [hb]
        linear_combination a*hr
      have ht : gib a b r (-1) (k*4)= -2*a := by
        rw [gib_unit_even a b r hr (k*4) (show Even (k*4) from ⟨2*k,by ring⟩),show (k*4)%6=2 by omega]
        simp [hb]
        linear_combination (-a)*hr
      obtain ⟨c,mask,H⟩ := H
      have H0 := H 0
      have H4 := H 4
      simp [h4,ht,(show Even (4:ℕ) by decide).neg_one_pow] at H0 H4
      have hEq : (a:K)=-(2*(a:K)) := H0.trans H4.symm
      have hI : a=-(2*a) := by exact_mod_cast hEq
      omega
  · left; exact hk

theorem admits_unit_periodic_symbolic {K : Type*} [Field K] [CharZero K] (a b r : ℤ) (k : ℕ)
    (hr : r^2=1) (hab : a≠0 ∨ b≠0) (hk : 0<k) :
    Admits K a b r (-1) k ↔ k%3≠2 ∨ (b≠2*r*a ∧ b≠ -r*a) := by
  constructor
  · exact unit_periodic_necessary a b r k hr hab
  · intro h
    by_cases h1 : k=1
    · rw [h1]; exact admits_one a b r (-1)
    · exact unit_periodic_suff a b r k hr (by omega) h

end D5.S1.Recurrence.Glampe.GlampePeriodicUnitMultipliers

