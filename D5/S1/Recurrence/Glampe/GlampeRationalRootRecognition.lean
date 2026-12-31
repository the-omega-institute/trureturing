/- GID: D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeRationalRootRecognition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual repeated and split rational characteristic-root gibonacci recognition using integral root reconstruction. -/

import D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
import D5.S1.Recurrence.Glampe.GlampeRepeatedRootMultipliers
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace D5.S1.Recurrence.Glampe.GlampeRationalRootRecognition
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
open D5.S1.Recurrence.Glampe.GlampeRepeatedRootMultipliers
open Polynomial

theorem rational_root_integral (r s : ℤ) (q : ℚ) (hq : q^2=(r:ℚ)*q+(s:ℚ)) :
    ∃ m : ℤ, q=(m:ℚ) := by
  have hi : IsIntegral ℤ q := by
    refine ⟨X^2-C r*X-C s,?_,?_⟩
    · rw [sub_sub]
      apply monic_X_pow_sub
      apply lt_of_le_of_lt (degree_add_le _ _)
      apply max_lt
      · exact lt_of_le_of_lt (degree_C_mul_X_le r) (by decide)
      · exact lt_of_le_of_lt degree_C_le (by decide)
    · change eval₂ (Int.castRingHom ℚ) q (X^2-C r*X-C s)=0
      simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,Int.coe_castRingHom,hq]
      ring

  obtain ⟨m,hm⟩ := hi.mem_range_ratCast_iff.mp ⟨q,by simp⟩
  exact ⟨m,hm.symm⟩

theorem repeated_root_integer (r s : ℤ) (hD : r^2+4*s=0) (hr : r≠0) :
    ∃ l : ℤ, l≠0 ∧ r=2*l ∧ s=-(l^2) := by
  have hq : ((r:ℚ)/2)^2=(r:ℚ)*((r:ℚ)/2)+(s:ℚ) := by
    have he : (r:ℚ)^2+4*(s:ℚ)=0 := by exact_mod_cast hD
    linear_combination -he/4
  obtain ⟨l,hl⟩ := rational_root_integral r s ((r:ℚ)/2) hq
  have hr' : r=2*l := by
    have he : (r:ℚ)=2*(l:ℚ) := by linarith
    exact_mod_cast he
  have hs' : s=-(l^2) := by
    rw [hr'] at hD
    nlinarith
  exact ⟨l,by intro h; simp [h] at hr'; exact hr hr',hr',hs'⟩

theorem repeated_discriminant_all_fields_iff {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (hr : r≠0) (hD : r^2+4*s=0)
    (hab : a≠0 ∨ b≠0) (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2))
    (k : ℕ) (hk : 2≤k) :
    Admits K a b r s k ↔ (r=2 ∨ r=-2) := by
  obtain ⟨l,hl,hr',hs'⟩ := repeated_root_integer r s hD hr
  have hna : b≠l*a := by
    intro hb
    have hanz : a≠0 := by
      intro hz
      have hbz : b=0 := by simp [hb,hz]
      exact (hab.resolve_left (fun h=>h hz)) hbz
    apply hng
    refine ⟨hanz,?_⟩
    rw [hb,hr',hs']
    ring
  rw [hr',hs',repeated_nongeometric_symbolic a b l hl hna k (by omega)]
  omega

theorem rational_square_roots_integer (r s : ℤ) (hD : IsSquare ((r:ℚ)^2+4*(s:ℚ)))
    (hd : r^2+4*s≠0) :
    ∃ u v : ℤ, u≠v ∧ u+v=r ∧ u*v= -s ∧ u^2=r*u+s ∧ v^2=r*v+s := by
  obtain ⟨t,ht⟩ := hD
  have ht0 : t≠0 := by
    intro h
    apply hd
    have hh : (r:ℚ)^2+4*(s:ℚ)=0 := by simpa [h] using ht
    exact_mod_cast hh
  let x : ℚ := ((r:ℚ)+t)/2
  let y : ℚ := ((r:ℚ)-t)/2
  have hx : x^2=(r:ℚ)*x+(s:ℚ) := by dsimp [x]; linear_combination -ht/4
  have hy : y^2=(r:ℚ)*y+(s:ℚ) := by dsimp [y]; linear_combination -ht/4
  obtain ⟨u,hu⟩ := rational_root_integral r s x hx
  obtain ⟨v,hv⟩ := rational_root_integral r s y hy
  have hx' : (u:ℚ)^2=(r:ℚ)*(u:ℚ)+(s:ℚ) := by simpa [hu] using hx
  have hy' : (v:ℚ)^2=(r:ℚ)*(v:ℚ)+(s:ℚ) := by simpa [hv] using hy
  have hs : (u:ℚ)+(v:ℚ)=(r:ℚ) := by rw [←hu,←hv]; dsimp [x,y]; ring
  have hp : (u:ℚ)*(v:ℚ)=-(s:ℚ) := by rw [←hu,←hv]; dsimp [x,y]; linear_combination ht/4
  refine ⟨u,v,?_,by exact_mod_cast hs,by exact_mod_cast hp,by exact_mod_cast hx',by exact_mod_cast hy'⟩
  intro h
  have he : x=y := by rw [hu,hv,h]
  apply ht0
  dsimp [x,y] at he
  linarith

theorem rational_square_nonunit_no_multiplier {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (hr : r≠0) (hs : s≠0) (hd : r^2+4*s≠0)
    (hD : IsSquare ((r:ℚ)^2+4*(s:ℚ))) (hn : ¬(1-r-s=0 ∨ 1+r-s=0))
    (hab : a≠0 ∨ b≠0) (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2))
    (k : ℕ) (hk : 2≤k) : ¬Admits K a b r s k := by
  obtain ⟨u,v,huv,hsum,hprod,hu,hv⟩ := rational_square_roots_integer r s hD hd
  have hroot (m : ℤ) (hm : m^2=r*m+s) (hm0 : m≠0) : 1<m^2 := by
    have hp : m≠1 := by intro h; apply hn; left; rw [h] at hm; linarith
    have hq : m≠-1 := by intro h; apply hn; right; rw [h] at hm; linarith
    have cases : m≤-2 ∨ 2≤m := by omega
    rcases cases with h|h <;> nlinarith
  have hu0 : u≠0 := by intro h; simp [h] at hprod; exact hs (by omega)
  have hv0 : v≠0 := by intro h; simp [h] at hprod; exact hs (by omega)
  have hu1 := hroot u hu hu0
  have hv1 := hroot v hv hv0
  have hneq : u^2≠v^2 := by
    intro h
    have hp : (u-v)*(u+v)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with h'|h'
    · exact huv (by omega)
    · exact hr (by omega)
  have huQ : (u:ℚ)^2=(r:ℚ)*(u:ℚ)+(s:ℚ) := by exact_mod_cast hu
  have hvQ : (v:ℚ)^2=(r:ℚ)*(v:ℚ)+(s:ℚ) := by exact_mod_cast hv
  rcases lt_or_gt_of_ne hneq with hlt|hlt
  · exact actual_ordered_rational_roots_no_multiplier a b r s (v:ℚ) (u:ℚ) hvQ huQ
      (by exact_mod_cast hu1) (by exact_mod_cast hlt) hab hng k hk
  · exact actual_ordered_rational_roots_no_multiplier a b r s (u:ℚ) (v:ℚ) huQ hvQ
      (by exact_mod_cast hv1) (by exact_mod_cast hlt) hab hng k hk

end D5.S1.Recurrence.Glampe.GlampeRationalRootRecognition
