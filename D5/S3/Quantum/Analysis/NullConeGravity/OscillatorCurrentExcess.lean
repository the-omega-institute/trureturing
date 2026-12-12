/- GID: D5/S3/Quantum/Analysis/NullConeGravity/OscillatorCurrentExcess
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/OscillatorCurrentExcess
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed oscillator current, exact pairing factor and sharp positively oriented energy equality. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Omega original.

The real phase-space identities for a complex oscillator mode split the
energy into the signed current contribution and the oriented square.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess

/-- Real quadratures of position and velocity at a supplied frequency. -/
structure Quadratures where
  frequency : ℝ
  positionRe : ℝ
  positionIm : ℝ
  velocityRe : ℝ
  velocityIm : ℝ

/-- Signed current −2 Im(conj(z) v), positive for v = −i w z and z nonzero. -/
def current (d : Quadratures) : ℝ :=
  2 * (d.positionIm * d.velocityRe - d.positionRe * d.velocityIm)

/-- Instantaneous energy coefficient |v|² + w² |z|². -/
def energy (d : Quadratures) : ℝ :=
  d.velocityRe ^ 2 + d.velocityIm ^ 2 +
    d.frequency ^ 2 * (d.positionRe ^ 2 + d.positionIm ^ 2)

/-- Squared modulus of the pair coefficient v² + w² z² in real coordinates. -/
def pairingNormSq (d : Quadratures) : ℝ :=
  (d.velocityRe ^ 2 - d.velocityIm ^ 2 +
    d.frequency ^ 2 * (d.positionRe ^ 2 - d.positionIm ^ 2)) ^ 2 +
  (2 * (d.velocityRe * d.velocityIm +
    d.frequency ^ 2 * d.positionRe * d.positionIm)) ^ 2

/-- The pair coefficient factors into the two oriented energy squares.
At positive frequency and current, zero excess and zero pair coefficient
both characterize the positively oriented quadratures. -/
theorem oscillator_current_excess :
    let observe := pairingNormSq
    ∀ d : Quadratures,
      let w := d.frequency
      let j := current d
      let G := energy d
      let a := d.positionRe
      let b := d.positionIm
      let x := d.velocityRe
      let y := d.velocityIm
      G - w * j = (x - w * b) ^ 2 + (y + w * a) ^ 2 ∧
      G + w * j = (x + w * b) ^ 2 + (y - w * a) ^ 2 ∧
      observe d = (G - w * j) * (G + w * j) ∧
      observe d = G ^ 2 - w ^ 2 * j ^ 2 ∧
      (0 < w → 0 < j →
        w * j ≤ G ∧
        (G = w * j ↔ x = w * b ∧ y = -(w * a)) ∧
        (observe d = 0 ↔ G = w * j) ∧
        (G = w * j → 2 * w * (a ^ 2 + b ^ 2) = j)) := by
  dsimp only
  intro d
  let w := d.frequency
  let j := current d
  let G := energy d
  let a := d.positionRe
  let b := d.positionIm
  let x := d.velocityRe
  let y := d.velocityIm
  change G - w * j = (x - w * b) ^ 2 + (y + w * a) ^ 2 ∧
    G + w * j = (x + w * b) ^ 2 + (y - w * a) ^ 2 ∧
    pairingNormSq d = (G - w * j) * (G + w * j) ∧
    pairingNormSq d = G ^ 2 - w ^ 2 * j ^ 2 ∧
    (0 < w → 0 < j → w * j ≤ G ∧
      (G = w * j ↔ x = w * b ∧ y = -(w * a)) ∧
      (pairingNormSq d = 0 ↔ G = w * j) ∧
      (G = w * j → 2 * w * (a ^ 2 + b ^ 2) = j))
  have hj : j = 2 * (b * x - a * y) := rfl
  have hG : G = x ^ 2 + y ^ 2 + w ^ 2 * (a ^ 2 + b ^ 2) := rfl
  have hminus : G - w * j = (x - w * b) ^ 2 + (y + w * a) ^ 2 := by
    rw [hG, hj]
    ring
  have hplus : G + w * j = (x + w * b) ^ 2 + (y - w * a) ^ 2 := by
    rw [hG, hj]
    ring
  have hfactor : pairingNormSq d = (G - w * j) * (G + w * j) := by
    rw [hG, hj]
    change (x ^ 2 - y ^ 2 + w ^ 2 * (a ^ 2 - b ^ 2)) ^ 2 +
      (2 * (x * y + w ^ 2 * a * b)) ^ 2 = _
    ring
  refine ⟨hminus, hplus, hfactor, ?_, ?_⟩
  · rw [hfactor]
    ring
  · intro hw hjpos
    have hbound : w * j ≤ G := by
      have h : 0 ≤ (x - w * b) ^ 2 + (y + w * a) ^ 2 := by positivity
      linarith
    have heq : G = w * j ↔ x = w * b ∧ y = -(w * a) := by
      constructor
      · intro h
        constructor <;> nlinarith [sq_nonneg (x - w * b), sq_nonneg (y + w * a)]
      · rintro ⟨hx, hy⟩
        rw [hx, hy] at hminus
        ring_nf at hminus
        linarith
    have hpositive : 0 < G + w * j := by
      have h : 0 < w * j := mul_pos hw hjpos
      linarith
    refine ⟨hbound, heq, ?_, ?_⟩
    · rw [hfactor]
      simp [mul_eq_zero, ne_of_gt hpositive, sub_eq_zero]
    · intro h
      obtain ⟨hx, hy⟩ := heq.mp h
      rw [hj, hx, hy]
      ring

end D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess
