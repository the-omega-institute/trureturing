/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Two native Hurwitz letters realize each signed coordinate half-turn and one common probe separates all single letters. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation

open scoped Quaternion

namespace D5.S3.Quantum.AURICOmega.Hurwitz.NativeBalancedMask

open HurwitzGateRelation (Gate action left right rotor)
open NativeCyclicSpinObstruction (axisI axisJ axisK twoSided)

local instance : DecidableEq ℍ[ℚ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun ⟨hr, hi, hj, hk⟩ => Quaternion.ext a b hr hi hj hk, by
      intro h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩⟩

def axis : Fin 3 → ℍ[ℚ] := ![axisI, axisJ, axisK]

def first : Fin 3 → Gate := ![27, 45, 54]

def second : Fin 3 → Gate := ![18, 9, 36]

def probe : ℍ[ℚ] := ⟨1, 2, 3, 4⟩

private theorem spinProducts : ∀ index : Fin 3,
    rotor (left (second index)) * rotor (left (first index)) = axis index ∧
      rotor (right (second index)) * rotor (right (first index)) = axis index := by
  decide +kernel

/-- Each signed coordinate half-turn is a two-letter action on all rational quaternions. -/
theorem action_pair (index : Fin 3) (q : ℍ[ℚ]) :
    action (second index) (action (first index) q) = twoSided (axis index) (axis index) q := by
  calc
    action (second index) (action (first index) q) =
        twoSided (rotor (left (second index)) * rotor (left (first index)))
          (rotor (right (second index)) * rotor (right (first index))) q := by
      simp only [action, twoSided, star_mul, mul_assoc]
    _ = twoSided (axis index) (axis index) q := by
      rw [(spinProducts index).1, (spinProducts index).2]

set_option maxRecDepth 4096 in
/-- The same rational probe separates every half-turn from every single letter. -/
theorem action_probe_ne : ∀ (index : Fin 3) (gate : Gate),
    action gate probe ≠ twoSided (axis index) (axis index) probe := by
  decide +kernel

def reflectScalar (q : ℍ[ℚ]) : ℍ[ℚ] := -star q

/-- Two scalar-line reflections convert left multiplication to right multiplication. -/
theorem reflect_left (b q : ℍ[ℚ]) : reflectScalar (b * reflectScalar q) = q * star b := by
  simp only [reflectScalar, star_mul, star_neg, star_star, neg_mul, neg_neg]

end D5.S3.Quantum.AURICOmega.Hurwitz.NativeBalancedMask
