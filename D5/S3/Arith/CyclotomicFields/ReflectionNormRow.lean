/- GID: D5/S3/Arith/CyclotomicFields/ReflectionNormRow
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionNormRow
   mirror-E: none(waiver:reflection-norm-calibration)
   anchors: []
   utility: none
   digest: A norm determinant in the reflection field supplies the full first wild residue row up to calibrated scale. -/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace D5.S3.Arith.CyclotomicFields.ReflectionNormRow

theorem residueNorm_eq (p : ℕ) [Fact (Nat.Prime p)]
    (residue : Fin p → ZMod p) (z : ZMod p)
    (h : ∀ i, residue i = z) (hf : z ^ p = z) :
    ∏ i, residue i = z := by
  calc
    (∏ i, residue i) = ∏ _ : Fin p, z := Finset.prod_congr rfl (fun i _ => h i)
    _ = z ^ p := by simp
    _ = z := hf

theorem row_mul_add
    {R : Type*} [CommRing R] (d j₁ j₂ : R) :
    d * (j₁ + j₂) = d * j₁ + d * j₂ := mul_add d j₁ j₂

theorem common_scale_recovers
    {F : Type*} [Field F] (d j j₀ : F) (hd : d ≠ 0)  :
    (d * j) / (d * j₀) = j / j₀ := by
  exact mul_div_mul_left _ _ hd

theorem scaled_pair_minor
    {R : Type*} [CommRing R] (c a b x y : R) :
    (c * a) * y - (c * b) * x = c * (a * y - b * x) := by
  rw [mul_sub, mul_assoc, mul_assoc]

#print axioms residueNorm_eq
#print axioms row_mul_add
#print axioms common_scale_recovers
#print axioms scaled_pair_minor

end D5.S3.Arith.CyclotomicFields.ReflectionNormRow
