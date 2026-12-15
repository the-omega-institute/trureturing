/- GID: D5/S3/Quantum/AURICOmega/NativeOrthogonalSplice
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeOrthogonalSplice
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The signed orthogonal direct splice has an exact two-dimensional native half-guard fibre. -/

import D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact fixed-address splice geometry on the full rational quaternion space. -/

open scoped Quaternion

namespace D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice

open HurwitzGateRelation (Gate left right rotor action)
open HurwitzPrimeRegisterSplice (address)
open HurwitzChiralParity (doubledRotor)
open NativeCyclicSpinObstruction (twoSided)

private theorem first_formula (q : ℍ[ℚ]) :
    action 38 q =
      ⟨(q.re-q.imI-q.imJ-q.imK)/2, (q.imI-q.imJ-q.imK-q.re)/2,
        (q.imI-q.imJ+q.imK+q.re)/2, (-q.imI-q.imJ+q.imK-q.re)/2⟩ := by
  ext <;> norm_num [action, rotor, left, right, doubledRotor, twoSided,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private theorem second_formula (q : ℍ[ℚ]) :
    action 41 q =
      ⟨(q.imI+q.imJ+q.imK+q.re)/2, (-q.imI+q.imJ+q.imK-q.re)/2,
        (-q.imI+q.imJ-q.imK+q.re)/2, (-q.imI-q.imJ+q.imK+q.re)/2⟩ := by
  ext <;> norm_num [action, rotor, left, right, doubledRotor, twoSided,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private theorem direct_formula (q : ℍ[ℚ]) :
    action 9 q = ⟨q.re, q.imJ, -q.imK, -q.imI⟩ := by
  ext <;> norm_num [action, rotor, left, right, doubledRotor, twoSided,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private theorem folded_formula (q : ℍ[ℚ]) :
    action 41 (action 38 q) = ⟨-q.imJ, q.imK, q.re, -q.imI⟩ := by
  rw [second_formula, first_formula]
  ext <;> simp <;> ring

/-- The exact signed coincidence fibre of the native word of addresses 195,231
and the direct address 462 consists of precisely a two-dimensional linear plane. -/
theorem signed_splice_iff (q : ℍ[ℚ]) :
    address (38 : Gate) = 195 ∧ address (41 : Gate) = 231 ∧ address (9 : Gate) = 462 ∧
      (action 41 (action 38 q) = action 9 q ↔ q.imJ = -q.re ∧ q.imK = -q.re) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [folded_formula, direct_formula]
  constructor
  · intro h
    have hr := congrArg (fun z : ℍ[ℚ] => z.re) h
    have hk := congrArg (fun z : ℍ[ℚ] => z.imJ) h
    simp at hr hk
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hJ, hK⟩
    ext <;> simp [hJ,hK]

/-- Every unit quaternion in the coincidence fibre has two positive half overlaps
and an orthogonal direct overlap, with exact unit intermediate and terminal normals. -/
theorem signed_splice_guards (q : ℍ[ℚ]) (h : action 41 (action 38 q) = action 9 q)
    (hn : Quaternion.normSq q = 1) :
    Quaternion.normSq (action 38 q) = 1 ∧ Quaternion.normSq (action 9 q) = 1 ∧
    (star q * action 38 q).re = 1/2 ∧
    (star (action 38 q) * action 9 q).re = 1/2 ∧
    (star q * action 9 q).re = 0 := by
  obtain ⟨hJ,hK⟩ := (signed_splice_iff q).2.2.2.mp h
  have hn' : q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 = 1 := by
    simpa [Quaternion.normSq_def'] using hn
  rw [first_formula, direct_formula]
  simp [Quaternion.normSq_def', Quaternion.re_mul, hJ,hK] at hn' ⊢
  constructor
  · nlinarith only [hn']
  constructor
  · nlinarith only [hn']
  constructor
  · nlinarith only [hn']
  constructor
  · nlinarith only [hn']
  · ring

end D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice
