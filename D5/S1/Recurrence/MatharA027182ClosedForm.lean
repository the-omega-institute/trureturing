/- GID: D5/S1/Recurrence/MatharA027182ClosedForm
   generality: G
   mirror-B: D5/B/S1/Recurrence/MatharA027182ClosedForm
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: The A027182 self-convolution has a closed form in central binomials and powers of two. -/

import D5.S1.Recurrence.MatharA027182SelfConvolution

/-! # Closed form of the A027182 self-convolution

The middle coefficient `a n = [x^n] g_n(x)^2` of the squared row polynomial equals
`4 C(2n+4, n+2) + 4 C(2n+2, n+1) + C(2n, n) - 72 * 2^n + 16 n + 40` for every `n`.
-/

namespace D5.S1.Recurrence.MatharA027182ClosedForm

open D5.S1.Recurrence.MatharA027182SelfConvolution

/-- For every natural `n`, the self-convolution coefficient `a n` equals
`4 C(2n+4, n+2) + 4 C(2n+2, n+1) + C(2n, n) - 72 * 2^n + 16 n + 40`. -/
theorem closed_form (n : ℕ) :
    (a n : ℤ) = 4 * ((2 * n + 4).choose (n + 2) : ℤ) + 4 * ((2 * n + 2).choose (n + 1) : ℤ)
      + ((2 * n).choose n : ℤ) - 72 * 2 ^ n + 16 * n + 40 := by
  rw [MatharA027182SelfConvolution.self_convolution_closed_form n, show 2 * (n + 2) = 2 * n + 4 by ring,
    show 2 * (n + 1) = 2 * n + 2 by ring]

end D5.S1.Recurrence.MatharA027182ClosedForm
