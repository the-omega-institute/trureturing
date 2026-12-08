/- GID: D5/S3/Geometry/AngularReadouts/CompactBoxConstantBits
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CompactBoxConstantBits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed substitution by two gives a compact-box constant with exponential output length and too many units for polynomially many binary witness bits. -/
import D5.S3.Geometry.AngularReadouts.CompactBoxSlotPower

namespace D5.S3.Geometry.AngularReadouts.CompactBoxConstantBits
open CompactBoxSlotPower Polynomial
set_option autoImplicit false

def value (m : ℕ) : ℕ := 2^(2^m)

theorem specialize (m : ℕ) : (boxSum m).eval 2=(value m : ℚ) := by
  simp [box_exact,value]

theorem output_bits (m : ℕ) : (value m).size=2^m+1 := Nat.size_pow

theorem circuit (m : ℕ) : value 0=2 ∧ value (m+1)=value m*value m := by
  simp [value,pow_succ _ m,mul_two,pow_add]

/-- Even allowing every bit string to count once cannot recover this rational
    specialization with any fixed polynomial bound on the number of bits. -/
theorem more_than_all_witnesses (C d : ℕ) :
    ∃ m, ∀ k≤C*(inputSize m)^d, ∀ S : Finset (Fin k → Bool), S.card<value m := by
  obtain ⟨m,bound⟩ := degree_obstruction C d
  rw [box_exact,natDegree_X_pow] at bound
  refine ⟨m,fun k hk S => ?_⟩
  have small : S.card≤2^k := by simpa using Finset.card_le_univ S
  exact small.trans_lt (Nat.pow_lt_pow_right (by decide) (hk.trans_lt bound))

end D5.S3.Geometry.AngularReadouts.CompactBoxConstantBits
