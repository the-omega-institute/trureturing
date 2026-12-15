/- GID: D5/S3/Quantum/AURICOmega/HurwitzChiralParity
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/HurwitzChiralParity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The exact integer domain of each chiral Hurwitz half-unit is the even-sum lattice, which each transition preserves. -/

module

public import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

open scoped Quaternion

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.HurwitzChiralParity

/-- Quaternion coordinates of even sum form the common integer domain. -/
def evenSum (q : ℍ[ℤ]) : Prop :=
  (q.re + q.imI + q.imJ + q.imK) % 2 = 0

private def signedUnit (positive : Bool) : ℤ := if positive then 1 else -1

/-- The doubled rotor of a scalar-positive Hurwitz half-unit. -/
def doubledRotor (i j k : Bool) : ℍ[ℤ] :=
  ⟨1, signedUnit i, signedUnit j, signedUnit k⟩

/-- Integer numerator for the specified chiral multiplication. -/
def chiralNumerator (left i j k : Bool) (q : ℍ[ℤ]) : ℍ[ℤ] :=
  if left then doubledRotor i j k * q else q * doubledRotor i j k

/-- Componentwise multiplication by the central denominator two. -/
def twice (q : ℍ[ℤ]) : ℍ[ℤ] :=
  ⟨2 * q.re, 2 * q.imI, 2 * q.imJ, 2 * q.imK⟩

private def halve (q : ℍ[ℤ]) : ℍ[ℤ] :=
  ⟨q.re / 2, q.imI / 2, q.imJ / 2, q.imK / 2⟩

/-- A chiral Hurwitz step has an integer output exactly for inputs of even coordinate sum. -/
theorem integerOutput_iff_evenSum (left i j k : Bool) (q : ℍ[ℤ]) :
    (∃ z, chiralNumerator left i j k q = twice z) ↔ evenSum q := by
  constructor
  · rintro ⟨z, hz⟩
    have hr := congrArg (fun x : ℍ[ℤ] => x.re) hz
    cases left <;> cases i <;> cases j <;> cases k <;>
      simp [chiralNumerator, doubledRotor, signedUnit, twice, Quaternion.re_mul, evenSum] at hr ⊢ <;>
      omega
  · intro h
    refine ⟨halve (chiralNumerator left i j k q), ?_⟩
    apply Quaternion.ext <;>
      cases left <;> cases i <;> cases j <;> cases k <;>
      simp [chiralNumerator, doubledRotor, signedUnit, twice, halve, evenSum, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h ⊢ <;>
      omega

/-- Every exact integer output of the chiral step again has even coordinate sum. -/
theorem evenSum_of_integerOutput (left i j k : Bool) (q z : ℍ[ℤ])
    (h : chiralNumerator left i j k q = twice z) : evenSum z := by
  have hr := congrArg (fun x : ℍ[ℤ] => x.re) h
  have hi := congrArg (fun x : ℍ[ℤ] => x.imI) h
  have hj := congrArg (fun x : ℍ[ℤ] => x.imJ) h
  have hk := congrArg (fun x : ℍ[ℤ] => x.imK) h
  cases left <;> cases i <;> cases j <;> cases k <;>
    simp [chiralNumerator, doubledRotor, signedUnit, twice, evenSum, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at hr hi hj hk ⊢ <;>
    omega

end D5.S3.Quantum.AURICOmega.HurwitzChiralParity
