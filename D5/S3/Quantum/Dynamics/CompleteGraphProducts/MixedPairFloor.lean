/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A degree-nine positivity certificate gives the mixed pair a uniform one-ninth floor. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorReduction

/-! The exceptional pair of complete graphs of orders three and four. -/

set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

private def pairFloorPolynomial (x : ℝ) : ℝ :=
  6336 +
      -31104 * x ^ 2 +
      -46656 * x ^ 3 +
      93312 * x ^ 4 +
      155520 * x ^ 5 +
      -124416 * x ^ 6 +
      -186624 * x ^ 7 +
      62208 * x ^ 8 +
      82944 * x ^ 9

private theorem pairFloorPolynomial_nonneg (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1) :
    0 ≤ pairFloorPolynomial x := by
  by_cases h0 : x ≤ 0
  ·
    have hL : 0 ≤ x - (-1 : ℝ) := by linarith
    have hR : 0 ≤ (0 : ℝ) - x := by linarith
    rw [show pairFloorPolynomial x =
        1152 * (x - (-1 : ℝ)) ^ 0 * ((0 : ℝ) - x) ^ 9 +
        25920 * (x - (-1 : ℝ)) ^ 1 * ((0 : ℝ) - x) ^ 8 +
        88128 * (x - (-1 : ℝ)) ^ 2 * ((0 : ℝ) - x) ^ 7 +
        563328 * (x - (-1 : ℝ)) ^ 3 * ((0 : ℝ) - x) ^ 6 +
        720576 * (x - (-1 : ℝ)) ^ 4 * ((0 : ℝ) - x) ^ 5 +
        518400 * (x - (-1 : ℝ)) ^ 5 * ((0 : ℝ) - x) ^ 4 +
        361152 * (x - (-1 : ℝ)) ^ 6 * ((0 : ℝ) - x) ^ 3 +
        196992 * (x - (-1 : ℝ)) ^ 7 * ((0 : ℝ) - x) ^ 2 +
        57024 * (x - (-1 : ℝ)) ^ 8 * ((0 : ℝ) - x) ^ 1 +
        6336 * (x - (-1 : ℝ)) ^ 9 * ((0 : ℝ) - x) ^ 0 by unfold pairFloorPolynomial; ring]
    positivity
  · by_cases hhalf : x ≤ 1 / 2
    ·
      have hL : 0 ≤ x - (0 : ℝ) := by linarith
      have hR : 0 ≤ ((1 / 2) : ℝ) - x := by linarith
      rw [show pairFloorPolynomial x =
          3244032 * (x - (0 : ℝ)) ^ 0 * (((1 / 2) : ℝ) - x) ^ 9 +
          29196288 * (x - (0 : ℝ)) ^ 1 * (((1 / 2) : ℝ) - x) ^ 8 +
          112803840 * (x - (0 : ℝ)) ^ 2 * (((1 / 2) : ℝ) - x) ^ 7 +
          241643520 * (x - (0 : ℝ)) ^ 3 * (((1 / 2) : ℝ) - x) ^ 6 +
          310210560 * (x - (0 : ℝ)) ^ 4 * (((1 / 2) : ℝ) - x) ^ 5 +
          242030592 * (x - (0 : ℝ)) ^ 5 * (((1 / 2) : ℝ) - x) ^ 4 +
          112250880 * (x - (0 : ℝ)) ^ 6 * (((1 / 2) : ℝ) - x) ^ 3 +
          29445120 * (x - (0 : ℝ)) ^ 7 * (((1 / 2) : ℝ) - x) ^ 2 +
          3939840 * (x - (0 : ℝ)) ^ 8 * (((1 / 2) : ℝ) - x) ^ 1 +
          216576 * (x - (0 : ℝ)) ^ 9 * (((1 / 2) : ℝ) - x) ^ 0 by unfold pairFloorPolynomial; ring]
      positivity
    · by_cases hthree : x ≤ 3 / 4
      ·
        have hL : 0 ≤ x - ((1 / 2) : ℝ) := by linarith
        have hR : 0 ≤ ((3 / 4) : ℝ) - x := by linarith
        rw [show pairFloorPolynomial x =
            110886912 * (x - ((1 / 2) : ℝ)) ^ 0 * (((3 / 4) : ℝ) - x) ^ 9 +
            488374272 * (x - ((1 / 2) : ℝ)) ^ 1 * (((3 / 4) : ℝ) - x) ^ 8 +
            647626752 * (x - ((1 / 2) : ℝ)) ^ 2 * (((3 / 4) : ℝ) - x) ^ 7 +
            284884992 * (x - ((1 / 2) : ℝ)) ^ 3 * (((3 / 4) : ℝ) - x) ^ 6 +
            1279328256 * (x - ((1 / 2) : ℝ)) ^ 4 * (((3 / 4) : ℝ) - x) ^ 5 +
            4547985408 * (x - ((1 / 2) : ℝ)) ^ 5 * (((3 / 4) : ℝ) - x) ^ 4 +
            6497722368 * (x - ((1 / 2) : ℝ)) ^ 6 * (((3 / 4) : ℝ) - x) ^ 3 +
            4655812608 * (x - ((1 / 2) : ℝ)) ^ 7 * (((3 / 4) : ℝ) - x) ^ 2 +
            1700434944 * (x - ((1 / 2) : ℝ)) ^ 8 * (((3 / 4) : ℝ) - x) ^ 1 +
            259024896 * (x - ((1 / 2) : ℝ)) ^ 9 * (((3 / 4) : ℝ) - x) ^ 0 by unfold pairFloorPolynomial; ring]
        positivity
      ·
        have hL : 0 ≤ x - ((3 / 4) : ℝ) := by linarith
        have hR : 0 ≤ (1 : ℝ) - x := by linarith
        rw [show pairFloorPolynomial x =
            259024896 * (x - ((3 / 4) : ℝ)) ^ 0 * ((1 : ℝ) - x) ^ 9 +
            2962013184 * (x - ((3 / 4) : ℝ)) ^ 1 * ((1 : ℝ) - x) ^ 8 +
            14748438528 * (x - ((3 / 4) : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 7 +
            42299670528 * (x - ((3 / 4) : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 6 +
            78062911488 * (x - ((3 / 4) : ℝ)) ^ 4 * ((1 : ℝ) - x) ^ 5 +
            97865957376 * (x - ((3 / 4) : ℝ)) ^ 5 * ((1 : ℝ) - x) ^ 4 +
            84927578112 * (x - ((3 / 4) : ℝ)) ^ 6 * ((1 : ℝ) - x) ^ 3 +
            49856643072 * (x - ((3 / 4) : ℝ)) ^ 7 * ((1 : ℝ) - x) ^ 2 +
            18006147072 * (x - ((3 / 4) : ℝ)) ^ 8 * ((1 : ℝ) - x) ^ 1 +
            3019898880 * (x - ((3 / 4) : ℝ)) ^ 9 * ((1 : ℝ) - x) ^ 0 by unfold pairFloorPolynomial; ring]
        positivity

set_option maxHeartbeats 2000000 in
private theorem pairFloorPolynomial_identity (z : ℂ) (hz : ‖z‖ = 1) :
    81 * ‖2 + 3 * z + 6 * z ^ 4 + z ^ 9‖ ^ 2 - 144 = pairFloorPolynomial z.re := by
  let x := z.re
  let y := z.im
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    have hh := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at hh
    dsimp [x, y]
    nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold pairFloorPolynomial
  change 81 * ((2 + 3 * z + 6 * z ^ 4 + z ^ 9).re *
      (2 + 3 * z + 6 * z ^ 4 + z ^ 9).re +
    (2 + 3 * z + 6 * z ^ 4 + z ^ 9).im *
      (2 + 3 * z + 6 * z ^ 4 + z ^ 9).im) - 144 = _
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, zero_add, add_zero]
  linear_combination (6156 +
      5427 * y ^ 2 +
      3483 * y ^ 4 +
      3483 * y ^ 6 +
      567 * y ^ 8 +
      81 * y ^ 10 +
      81 * y ^ 12 +
      81 * y ^ 14 +
      81 * y ^ 16 +
      -972 * x ^ 1 +
      -972 * x ^ 1 * y ^ 2 +
      7776 * x ^ 1 * y ^ 4 +
      7776 * x ^ 1 * y ^ 6 +
      4860 * x ^ 1 * y ^ 8 +
      4860 * x ^ 1 * y ^ 10 +
      -25677 * x ^ 2 +
      -8586 * x ^ 2 * y ^ 2 +
      -5103 * x ^ 2 * y ^ 4 +
      -13284 * x ^ 2 * y ^ 6 +
      405 * x ^ 2 * y ^ 8 +
      486 * x ^ 2 * y ^ 10 +
      567 * x ^ 2 * y ^ 12 +
      648 * x ^ 2 * y ^ 14 +
      -47628 * x ^ 3 +
      -42768 * x ^ 3 * y ^ 2 +
      -34992 * x ^ 3 * y ^ 4 +
      4860 * x ^ 3 * y ^ 8 +
      65691 * x ^ 4 +
      57105 * x ^ 4 * y ^ 2 +
      34506 * x ^ 4 * y ^ 4 +
      810 * x ^ 4 * y ^ 6 +
      1215 * x ^ 4 * y ^ 8 +
      1701 * x ^ 4 * y ^ 10 +
      2268 * x ^ 4 * y ^ 12 +
      104976 * x ^ 5 +
      62208 * x ^ 5 * y ^ 2 +
      -13608 * x ^ 5 * y ^ 4 +
      -13608 * x ^ 5 * y ^ 6 +
      -58725 * x ^ 6 +
      -13284 * x ^ 6 * y ^ 2 +
      810 * x ^ 6 * y ^ 4 +
      1620 * x ^ 6 * y ^ 6 +
      2835 * x ^ 6 * y ^ 8 +
      4536 * x ^ 6 * y ^ 10 +
      -81648 * x ^ 7 +
      -7776 * x ^ 7 * y ^ 2 +
      -21384 * x ^ 7 * y ^ 4 +
      567 * x ^ 8 +
      405 * x ^ 8 * y ^ 2 +
      1215 * x ^ 8 * y ^ 4 +
      2835 * x ^ 8 * y ^ 6 +
      5670 * x ^ 8 * y ^ 8 +
      972 * x ^ 9 +
      -6804 * x ^ 9 * y ^ 2 +
      81 * x ^ 10 +
      486 * x ^ 10 * y ^ 2 +
      1701 * x ^ 10 * y ^ 4 +
      4536 * x ^ 10 * y ^ 6 +
      972 * x ^ 11 +
      81 * x ^ 12 +
      567 * x ^ 12 * y ^ 2 +
      2268 * x ^ 12 * y ^ 4 +
      81 * x ^ 14 +
      648 * x ^ 14 * y ^ 2 +
      81 * x ^ 16) * hunit

private theorem phase_one_power (t : ℝ) (k : ℕ) :
    phase t 1 ^ k = phase t k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- The mixed pair is uniformly bounded below by one ninth. The positive
degree-nine polynomial is checked by four exact Bernstein interval identities. -/
theorem mixedPairFloor : MixedPairFloor := by
  intro u t
  let z := phase t 1
  have hz : ‖z‖ = 1 := by simpa [z] using phase_norm t 1
  have hm (e : ℂ) : phase t 3 * phase t e = phase t (3 + e) := (phase_add t 3 e).symm
  have hshift : phase t 3 * (12 * amplitude (pairGraph 2 3) u t) =
      2 + 3 * z + 6 * z ^ 4 + z ^ 9 := by
    rw [pairGraph, pair_amplitude]
    norm_num
    have he : phase t 3 * (12 * ((phase t 6 + 3 * phase t (-2) +
        2 * phase t (-3) + 6 * phase t 1) / 12)) =
        phase t 3 * phase t 6 + 3 * (phase t 3 * phase t (-2)) +
          2 * (phase t 3 * phase t (-3)) + 6 * (phase t 3 * phase t 1) := by ring
    rw [he, hm, hm, hm, hm]
    norm_num
    have h4 : z ^ 4 = phase t 4 := by simpa [z] using phase_one_power t 4
    have h9 : z ^ 9 = phase t 9 := by simpa [z] using phase_one_power t 9
    rw [h4, h9, show phase t 0 = 1 by simp [phase]]
    ring
  have hnorm := congrArg norm hshift
  rw [norm_mul, show ‖phase t 3‖ = 1 by simpa using phase_norm t 3, one_mul,
    norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num] at hnorm
  have hx := Complex.abs_re_le_norm z
  rw [hz] at hx
  have hp := pairFloorPolynomial_nonneg z.re (abs_le.mp hx).1 (abs_le.mp hx).2
  rw [← pairFloorPolynomial_identity z hz, ← hnorm] at hp
  nlinarith [norm_nonneg (amplitude (pairGraph 2 3) u t)]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
