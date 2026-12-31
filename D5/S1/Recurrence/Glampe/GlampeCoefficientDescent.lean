/- GID: D5/S1/Recurrence/Glampe/GlampeCoefficientDescent
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeCoefficientDescent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual gibonacci polynomial multiplier existence is independent of the characteristic-zero coefficient field by a rational linear retraction. -/

import D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Cast.Lemmas

namespace D5.S1.Recurrence.Glampe.GlampeCoefficientDescent
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open scoped BigOperators

theorem admits_rat_of_field {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (H : Admits K a b r s k) :
    Admits ℚ a b r s k := by
  let f : ℚ →ₗ[ℚ] K := Algebra.linearMap ℚ K
  have hf : LinearMap.ker f=⊥ := LinearMap.ker_eq_bot.mpr (by
    intro x y h
    exact Rat.cast_injective h)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  have hg' (q : ℚ) : g (q:K)=q := by
    have h := LinearMap.congr_fun hg q
    exact h
  obtain ⟨c,mask,H⟩ := H
  refine ⟨fun i=>g (c i),mask,?_⟩
  intro n
  have H' := congrArg g (H n)
  rw [←Rat.cast_intCast,hg',map_sum] at H'
  rw [H']
  apply Finset.sum_congr rfl
  intro i hi
  let q : ℚ := (if mask i then (-1:ℚ)^n else 1)*(gib a b r s n:ℚ)^i.val
  have hcast : (q:K)=(if mask i then (-1:K)^n else 1)*(gib a b r s n:K)^i.val := by
    by_cases h : mask i = true <;> simp [q,h]
  change g (c i*(if mask i then (-1:K)^n else 1)*(gib a b r s n:K)^i.val) =
    g (c i)*(if mask i then (-1:ℚ)^n else 1)*(gib a b r s n:ℚ)^i.val
  rw [mul_assoc,←hcast,mul_comm,←Rat.smul_def,map_smul,Rat.smul_def,Rat.cast_id,mul_comm]
  dsimp [q]
  ring

theorem admits_field_of_rat {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (H : Admits ℚ a b r s k) :
    Admits K a b r s k := by
  obtain ⟨c,mask,H⟩ := H
  refine ⟨fun i=>(c i:K),mask,?_⟩
  intro n
  have H' := congrArg (Rat.cast : ℚ → K) (H n)
  push_cast at H'
  rw [H']
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : mask i = true <;> simp [h]

theorem admits_field_iff_rat {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) : Admits K a b r s k ↔ Admits ℚ a b r s k :=
  ⟨admits_rat_of_field a b r s k,admits_field_of_rat a b r s k⟩

end D5.S1.Recurrence.Glampe.GlampeCoefficientDescent
