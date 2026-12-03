/- GID: D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive
   mirror-E: none(waiver:pointwise-foatic-telescoping-identity)
   anchors: [D5/S3/Combinatorics/FundamentalBijection/MaoFoatic]
   utility: none
   digest: The first fixed-point indicator telescopes the endpoint difference under inversion followed by Foata inversion and rotation. -/

import D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

/-! The pointwise identity in Peter Mao's *Foatic Homomesy*, arXiv:2610.40882v1,
§7, Table 4, row 5. Paper size is `n + 1`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive

open Equiv MaoFoatic

/-- The Foatic action `I–Q²`, applying the Foata map first. -/
def inversionRotation {n : ℕ} (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  complement (reversal (foataInverse (foataForward p).symm))

/-- Mao's proposed telescoping function for row 5 is the first fixed-point indicator. -/
theorem table4_row5 {n : ℕ} (p : Perm (Fin (n + 1))) :
    fix p 0 - fix p (Fin.last n) = fix p 0 - fix (inversionRotation p) 0 := by
  have hrotation : inversionRotation p 0 = 0 ↔
      foataInverse (foataForward p).symm (Fin.last n) = Fin.last n := by
    change (foataInverse (foataForward p).symm (0 : Fin (n + 1)).rev).rev = 0 ↔ _
    rw [Fin.rev_zero, ← Fin.rev_last n, Fin.rev_injective.eq_iff]
  have hinverse : (foataForward p).symm (Fin.last n) = Fin.last n ↔
      foataForward p (Fin.last n) = Fin.last n := by
    rw [Equiv.symm_apply_eq, eq_comm]
  have hfixed : inversionRotation p 0 = 0 ↔ p (Fin.last n) = Fin.last n := by
    rw [hrotation, ← canonical_ends_max_iff_fixes_max,
      foataForward_foataInverse, hinverse, canonical_ends_max_iff_fixes_max]
  simp only [fix, hfixed]

end D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive
