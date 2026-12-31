/- GID: D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeUnitRootMultipliers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: All multipliers for every actual integer gibonacci with a characteristic root plus or minus one. -/

import D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
import D5.S1.Recurrence.Glampe.GlampeRepeatedRootMultipliers

namespace D5.S1.Recurrence.Glampe.GlampeUnitRootMultipliers
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
open D5.S1.Recurrence.Glampe.GlampeRepeatedRootMultipliers
open scoped BigOperators

theorem unit_power_mask {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (beta : K) (hb : beta=1 ∨ beta=-1) (m n : ℕ) :
    beta^(m*n) = if beta=-1 ∧ Odd m then (-1:K)^n else 1 := by
  classical
  rcases hb with rfl|rfl
  · have hn : (1:K) ≠ -1 := by norm_num
    simp [hn]
  · simp only [true_and,eq_self]
    exact parity_power m n

theorem binet_unit_multiplier {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (A B alpha beta : K)
    (ha : (a:K)=A+B) (hb : (b:K)=A*alpha+B*beta)
    (hr : alpha^2=(r:K)*alpha+(s:K)) (hs : beta^2=(r:K)*beta+(s:K))
    (hbeta : beta=1 ∨ beta=-1) (hA : A≠0) (k : ℕ) :
    Admits K a b r s k := by
  classical
  let d : K := A/A^k
  let c (i : Fin (k+1)) : K := d*(Nat.choose k i.val:K)*(-B)^(k-i.val) + if i.val=0 then B else 0
  let mask (i : Fin (k+1)) := decide (beta=-1 ∧ Odd (k-i.val))
  refine ⟨c, mask,?_⟩
  intro n
  let g : K := (gib a b r s n:K)
  have hpow (i : Fin (k+1)) : (if mask i then (-1:K)^n else 1)=beta^((k-i.val)*n) := by
    simp only [mask,decide_eq_true_eq]
    exact (unit_power_mask beta hbeta (k-i.val) n).symm
  change (gib a b r s (k*n):K)=∑ i,c i*(if mask i then (-1:K)^n else 1)*g^i.val
  simp only [hpow,c,add_mul,Finset.sum_add_distrib]
  have hspecial : (∑ i : Fin (k+1), (if i.val=0 then B else 0)*beta^((k-i.val)*n)*g^i.val)=B*beta^(k*n) := by
    rw [Finset.sum_eq_single (0:Fin (k+1))]
    · simp
    · intro i hi hne
      have hne' : i.val≠0 := fun h=>hne (Fin.ext h)
      simp [hne']
    · simp
  rw [hspecial]
  have hmain : (∑ i : Fin (k+1), d*(Nat.choose k i.val:K)*(-B)^(k-i.val)*beta^((k-i.val)*n)*g^i.val)=d*(g+(-B)*beta^n)^k := by
    rw [add_pow,Finset.mul_sum,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,←pow_mul,Nat.mul_comm n (k-i.val)]
    ring
  rw [hmain]
  have hg : g=A*alpha^n+B*beta^n := gib_binet_of_roots a b r s A B alpha beta hr hs ha hb n
  rw [gib_binet_of_roots a b r s A B alpha beta hr hs ha hb (k*n),hg]
  rw [show A*alpha^n+B*beta^n+(-B)*beta^n=A*alpha^n by ring]
  rw [mul_pow,←pow_mul,Nat.mul_comm n k]
  dsimp [d]
  field_simp

theorem actual_unit_root_all_multipliers {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (hab : a≠0 ∨ b≠0) (k : ℕ) (hk : 0<k)
    (hu : 1-r-s=0 ∨ 1+r-s=0) :
    Admits K a b r s k := by
  classical
  by_cases hg : a≠0 ∧ b^2=r*a*b+s*a^2
  · exact geometric_all_multipliers a b r s hg.1 hg.2 k
  obtain ⟨u,hu',hue⟩ : ∃ u : ℤ, (u=1 ∨ u=-1) ∧ u^2=r*u+s := by
    rcases hu with h|h
    · exact ⟨1,Or.inl rfl,by omega⟩
    · exact ⟨-1,Or.inr rfl,by omega⟩
  let v := r-u
  have hve : v^2=r*v+s := by dsimp [v]; linear_combination hue
  by_cases hd : v=u
  · have hr : r=2*u := by dsimp [v] at hd; omega
    have hs : s=-(u^2) := by rw [hr] at hue; linear_combination -hue
    rw [hr,hs]
    exact repeated_unit_multiplier a b u hu' k hk
  · have hdu : (v:K)≠(u:K) := by exact_mod_cast hd
    have hveK : (v:K)^2=(r:K)*(v:K)+(s:K) := by exact_mod_cast hve
    have hueK : (u:K)^2=(r:K)*(u:K)+(s:K) := by exact_mod_cast hue
    obtain ⟨A,B,hA,hB⟩ := binet_coefficients a b (v:K) (u:K) hdu
    have hn := (binet_coefficients_nonzero a b r s A B (v:K) (u:K) hveK hueK hA hB hab hg).1
    have hunit : (u:K)=1 ∨ (u:K)= -1 := by rcases hu' with h|h <;> simp [h]
    exact binet_unit_multiplier a b r s A B (v:K) (u:K) hA hB hveK hueK hunit hn k

end D5.S1.Recurrence.Glampe.GlampeUnitRootMultipliers
