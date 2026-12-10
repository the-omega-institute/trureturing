/- GID: D5/S3/Quantum/Analysis/NullConeGravity/MarkedRadiationTriad
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/MarkedRadiationTriad
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The marked radiation trace-row jet has an explicit ordered collinear cubic symbol. -/

module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! The ordered planar radiation coefficient from the normalized ADM trace-row jet. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad

noncomputable section

private def shape (H d : ℂ) : ℂ := -d - 2 * H
private def shifted (H d : ℂ) : ℂ := 3 * (d + H)

private def traceOne (H d : ℂ) : ℂ := d ^ 2 * shape H d / 2

private def traceTwo (H scale a b : ℂ) : ℂ :=
  -(scale * shifted H a * shifted H b - 2 * shifted H a * traceOne H b) / 6 -
    (4 * shape H a * b ^ 2 * shape H b + (7 / 2) * (a * shape H a) * (b * shape H b)) / 4 -
    (a * shifted H a) * (b * shifted H b) / 36

private def momentumOne (H d : ℂ) : ℂ := -(2 / 3) * d * shifted H d

private def momentumTwo (H scale a b : ℂ) : ℂ :=
  (scale * shifted H a - traceOne H a) * b * shape H b -
    (2 / 3) * (a + b) * traceTwo H scale a b

private def row (H scale a b c : ℂ) : ℂ :=
  -(4 / 3) * traceOne H a * traceTwo H scale b c -
    scale * (4 * shape H a * shape H b * c ^ 2 * shape H c +
      7 * shape H a * (b * shape H b) * (c * shape H c)) +
    (momentumOne H a * momentumTwo H scale b c -
      scale * shape H a * momentumOne H b * momentumOne H c) / 2

/-- The denominator-cleared coefficient assembled from the signed trace and momentum row.
The six polarization terms still use separate input labels at repeated momenta. -/
public def orderedTriad (H j p q : ℂ) : ℂ :=
  let scale := H ^ 2 / 3
  let a := -j * (p + q)
  let b := j * p
  let c := j * q
  (row H scale a b c + row H scale a c b + row H scale b c a +
    row H scale b a c + row H scale c a b + row H scale c b a) / 2

private theorem triad_multipliers (H x y : ℂ) :
    (row H (H ^ 2 / 3) (-x-y) x y + row H (H ^ 2 / 3) (-x-y) y x +
      row H (H ^ 2 / 3) x y (-x-y) + row H (H ^ 2 / 3) x (-x-y) y +
      row H (H ^ 2 / 3) y (-x-y) x + row H (H ^ 2 / 3) y x (-x-y)) / 2 =
    (H ^ 2 / 3) *
      (-(9 / 2) * (x+y) * x * y * ((x+y)^2 - x*y) -
       5 * H * (x^2*y^2 + (x+y)^2*(x^2+y^2)) -
       (3 / 2) * H^2 * (x+y) * x * y - 4 * H^3 * ((x+y)^2 - x*y)) := by
  unfold row momentumTwo momentumOne traceTwo traceOne shape shifted
  ring

/-- The signed symbol of the denominator-cleared ordered radiation triad. -/
@[expose] public def orderedSymbol (H multiplier p q : ℂ) : ℂ :=
  let k := p + q
  (H ^ 2 / 3) *
    (-(9 / 2) * multiplier ^ 5 * k * p * q * (k ^ 2 - p * q) -
      5 * H * multiplier ^ 4 * (p ^ 2 * q ^ 2 + k ^ 2 * (p ^ 2 + q ^ 2)) -
      (3 / 2) * H ^ 2 * multiplier ^ 3 * k * p * q -
      4 * H ^ 3 * multiplier ^ 2 * (k ^ 2 - p * q))

/-- The raw trace and momentum coefficient agrees with the ordered Fourier symbol.
The multiplier is arbitrary, including the physical value `Complex.I * c`. -/
public theorem marked_radiation_triad :
    let readout : ℂ → ℂ → ℂ → ℂ → ℂ := orderedTriad
    ∀ H multiplier p q : ℂ, readout H multiplier p q = orderedSymbol H multiplier p q := by
  dsimp only
  intro H multiplier p q
  unfold orderedTriad orderedSymbol
  rw [show -multiplier * (p + q) = -(multiplier * p) - multiplier * q by ring, triad_multipliers]
  ring

#print axioms marked_radiation_triad

end

end D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad
