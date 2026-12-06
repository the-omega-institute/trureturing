/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal
   mirror-E: none(waiver:principal-character-identity)
   anchors: []
   utility: none
   digest: The principal character sum equals the strict triangular Mangoldt sum. -/

import D5.S3.Arith.PrimitiveRoot.CharacterSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators

namespace D5.S3.Weil.Mertens.IntegratedExplicit.Triangular.Principal

/-- The strict-cutoff triangular Mangoldt sum, also at integer endpoints. -/
def smoothedMangoldt (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)

theorem principal_smoothedCharacterSum_eq {p : ℕ} (hp : p.Prime) :
    (D5.S3.Arith.PrimitiveRoot.CharacterSieve.smoothedCharacterSum p 1).re =
      smoothedMangoldt p := by
  classical
  unfold D5.S3.Arith.PrimitiveRoot.CharacterSieve.smoothedCharacterSum smoothedMangoldt
  rw [Nat.ceil_natCast, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hu : IsUnit (n : ZMod p) :=
    (ZMod.isUnit_iff_coprime n p).2
      (Nat.coprime_of_lt_prime hn0 (Finset.mem_range.mp hn) hp).symm
  rw [MulChar.one_apply hu, mul_one]
  simp

end D5.S3.Weil.Mertens.IntegratedExplicit.Triangular.Principal
