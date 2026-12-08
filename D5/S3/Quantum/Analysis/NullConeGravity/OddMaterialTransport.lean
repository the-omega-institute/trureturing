/- GID: D5/S3/Quantum/Analysis/NullConeGravity/OddMaterialTransport
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/OddMaterialTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The odd material transport residual has an exact square symbol factor. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.OddMaterialTransport

/-- Value and first two derivatives at one time, without factorial normalization. -/
structure SecondJet where
  value : ℝ
  first : ℝ
  second : ℝ

/-- The values through the third derivative at the same time. -/
structure ThirdJet where
  lower : SecondJet
  third : ℝ

/-- The product rule through the second derivative. -/
def SecondJet.mul (f g : SecondJet) : SecondJet where
  value := f.value * g.value
  first := f.first * g.value + f.value * g.first
  second := f.second * g.value + 2 * f.first * g.first + f.value * g.second

/-- The derivative of a third jet. -/
def ThirdJet.derivative (f : ThirdJet) : SecondJet :=
  ⟨f.lower.first, f.lower.second, f.third⟩

/-- Background values at one epoch and the fixed spatial covector components.
The jets named ell, d, and e are the three scalar coefficients of the observation. -/
structure Background where
  ix : ℝ
  iz : ℝ
  kx : ℝ
  kz : ℝ
  hx : SecondJet
  hz : SecondJet
  ell : SecondJet
  d : SecondJet
  e : SecondJet
  damping : ℝ

/-- The difference of the two directional expansion rates. -/
def shear (g : Background) : ℝ := g.hx.value - g.hz.value

/-- The first derivative of the difference of expansion rates. -/
def shearFirst (g : Background) : ℝ := g.hx.first - g.hz.first

/-- The second derivative of the difference of expansion rates. -/
def shearSecond (g : Background) : ℝ := g.hx.second - g.hz.second

/-- The normalization of ell, its logarithmic derivative relation and its
derivative, and the first derivative relation for the shift coefficient e. -/
structure Compatible (g : Background) : Prop where
  normalization : 2 * g.ell.value * shear g * g.ix * g.iz = 1
  ellFirst :
    g.ell.first * shear g + g.ell.value * shearFirst g =
      2 * (g.hx.value + g.hz.value) * g.ell.value * shear g
  ellSecond :
    g.ell.second * shear g + 2 * g.ell.first * shearFirst g + g.ell.value * shearSecond g =
      2 * ((g.hx.first + g.hz.first) * g.ell.value * shear g +
        (g.hx.value + g.hz.value) *
          (g.ell.first * shear g + g.ell.value * shearFirst g))
  shiftFirst :
    g.e.first + g.damping * g.e.value = -2 * (g.hx.value + g.hz.value) * g.e.value

/-- The directional symbol jet obtained by differentiating the inverse metric component. -/
def directionJet (weight : ℝ) (h : SecondJet) : ThirdJet :=
  ⟨⟨weight, -2 * h.value * weight, (4 * h.value^2 - 2 * h.first) * weight⟩,
    (-8 * h.value^3 + 12 * h.value * h.first - 2 * h.second) * weight⟩

/-- The jet of the spatial symbol, using I_j' = -2 H_j I_j. -/
def symbol (g : Background) : ThirdJet :=
  let x := directionJet (g.ix * g.kx^2) g.hx
  let z := directionJet (g.iz * g.kz^2) g.hz
  ⟨⟨x.lower.value + z.lower.value, x.lower.first + z.lower.first,
      x.lower.second + z.lower.second⟩, x.third + z.third⟩

/-- The direction-independent coefficient in the derivative of ell times r'. -/
def nu (g : Background) : ℝ :=
  -2 * g.ell.first * g.hx.value + g.ell.value * (4 * g.hx.value^2 - 2 * g.hx.first)

/-- The time derivative of the coefficient nu. -/
def nuFirst (g : Background) : ℝ :=
  -2 * g.ell.second * g.hx.value + g.ell.first * (4 * g.hx.value^2 - 4 * g.hx.first) +
    g.ell.value * (8 * g.hx.value * g.hx.first - 2 * g.hx.second)

/-- The jet of the coefficient of the conserved vorticity in the substituted curl. -/
def vorticityCoefficient (g : Background) : SecondJet :=
  let r := (symbol g).lower
  let n₂ := g.ell.mul g.d
  let n₁ := g.ell.mul g.e
  let squared := (n₂.mul r).mul r
  let linear := n₁.mul r
  ⟨squared.value + linear.value, squared.first + linear.first, squared.second + linear.second⟩

/-- The curl jet in terms of strain and conserved vorticity. -/
def curlJet (g : Background) (strain : ThirdJet) (vorticity : ℝ) : SecondJet :=
  let r := symbol g
  let left := r.lower.mul strain.derivative
  let right := r.derivative.mul strain.lower
  let homogeneous := g.ell.mul
    ⟨left.value - right.value, left.first - right.first, left.second - right.second⟩
  let n := vorticityCoefficient g
  ⟨homogeneous.value + n.value * vorticity, homogeneous.first + n.first * vorticity,
    homogeneous.second + n.second * vorticity⟩

/-- The residual of the reduced tensor curl equation after substituting its
material observation, with the conserved vorticity source moved to the left. -/
def curlResidual (g : Background) (strain : ThirdJet) (vorticity : ℝ) : ℝ :=
  let r := (symbol g).lower
  let c := curlJet g strain vorticity
  r.value * c.second + (g.damping * r.value - r.first) * c.first + r.value^2 * c.value -
    2 * shear g * g.e.value * g.kx^2 * g.kz^2 * vorticity

/-- The remainder in the vorticity coefficient after collecting spatial powers of r. -/
def vorticityRemainder (g : Background) : ℝ :=
  let r := (symbol g).lower
  (-g.ell.value * g.e.value * r.first^2 +
    g.ell.value * (g.e.first + g.damping * g.e.value) * r.value * r.first -
      2 * shear g * g.e.value * g.kx^2 * g.kz^2)

/-- The third-order strain row with differential spatial coefficients. -/
def primitiveResidual (g : Background) (strain : ThirdJet) (vorticity : ℝ) : ℝ :=
  let r := (symbol g).lower
  let n := vorticityCoefficient g
  let n₂ := g.ell.mul g.d
  let n₁ := g.ell.mul g.e
  let b := n₂.first * r.value + 2 * n₂.value * r.first + n₁.first
  let bFirst := n₂.second * r.value + 3 * n₂.first * r.first + 2 * n₂.value * r.second +
    n₁.second
  g.ell.value * strain.third + (2 * g.ell.first + g.damping * g.ell.value) * strain.lower.second +
    (g.ell.second + g.damping * g.ell.first - nu g + g.ell.value * r.value) * strain.lower.first -
    (nuFirst g + g.damping * nu g + g.ell.value * r.first) * strain.lower.value +
    (bFirst + g.damping * b + n.value + g.e.value * nu g +
      4 * g.ell.value * g.e.value * g.hx.value * g.hz.value) * vorticity

private theorem symbol_derivatives (g : Background) (h : Compatible g) :
    (g.ell.mul (symbol g).derivative).first = nu g * (symbol g).lower.value ∧
    (g.ell.mul (symbol g).derivative).second =
      nuFirst g * (symbol g).lower.value + nu g * (symbol g).lower.first := by
  have h₁ := h.ellFirst
  have h₂ := h.ellSecond
  simp only [shear, shearFirst, shearSecond] at h₁ h₂
  constructor
  · unfold SecondJet.mul ThirdJet.derivative symbol directionJet nu
    dsimp only
    linear_combination 2 * (g.iz * g.kz^2) * h₁
  · unfold SecondJet.mul ThirdJet.derivative symbol directionJet nu nuFirst
    dsimp only
    linear_combination 2 * (g.iz * g.kz^2) * h₂ -
      4 * g.hz.value * (g.iz * g.kz^2) * h₁

private theorem vorticity_cancellation (g : Background) (h : Compatible g) :
    vorticityRemainder g =
      4 * g.ell.value * g.e.value * g.hx.value * g.hz.value * (symbol g).lower.value^2 := by
  unfold vorticityRemainder
  rw [h.shiftFirst]
  have hn := h.normalization
  unfold shear at hn ⊢
  unfold symbol directionJet
  dsimp only
  linear_combination 2 * (g.hx.value - g.hz.value) * g.e.value * g.kx^2 * g.kz^2 * hn

/-- The two background symbol identities give the exact square-factor
cancellation in the full curl row, including its vorticity source. -/
theorem odd_material_transport :
    let readout := curlResidual
    ∀ (g : Background) (strain : ThirdJet) (vorticity : ℝ), Compatible g →
      (g.ell.mul (symbol g).derivative).first = nu g * (symbol g).lower.value ∧
      (g.ell.mul (symbol g).derivative).second =
        nuFirst g * (symbol g).lower.value + nu g * (symbol g).lower.first ∧
      vorticityRemainder g =
        4 * g.ell.value * g.e.value * g.hx.value * g.hz.value * (symbol g).lower.value^2 ∧
      readout g strain vorticity = (symbol g).lower.value^2 * primitiveResidual g strain vorticity := by
  dsimp only
  intro g strain vorticity h
  obtain ⟨firstSymbol, secondSymbol⟩ := symbol_derivatives g h
  have vorticitySymbol := vorticity_cancellation g h
  refine ⟨firstSymbol, secondSymbol, vorticitySymbol, ?_⟩
  let r := symbol g
  change (g.ell.mul r.derivative).first = nu g * r.lower.value at firstSymbol
  change (g.ell.mul r.derivative).second =
    nuFirst g * r.lower.value + nu g * r.lower.first at secondSymbol
  change -g.ell.value * g.e.value * r.lower.first^2 +
    g.ell.value * (g.e.first + g.damping * g.e.value) * r.lower.value * r.lower.first -
      2 * shear g * g.e.value * g.kx^2 * g.kz^2 =
    4 * g.ell.value * g.e.value * g.hx.value * g.hz.value * r.lower.value^2 at vorticitySymbol
  simp only [SecondJet.mul, ThirdJet.derivative] at firstSymbol secondSymbol
  simp only [curlResidual, primitiveResidual, curlJet, vorticityCoefficient,
    SecondJet.mul, ThirdJet.derivative, ← show r = symbol g from rfl]
  linear_combination
    (r.lower.value * (g.e.value * vorticity - strain.lower.first) -
      (g.damping * r.lower.value - r.lower.first) * strain.lower.value) *
      firstSymbol - r.lower.value * strain.lower.value * secondSymbol +
      vorticity * vorticitySymbol

end D5.S3.Quantum.Analysis.NullConeGravity.OddMaterialTransport
