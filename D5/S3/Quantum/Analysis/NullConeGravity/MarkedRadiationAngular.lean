/- GID: D5/S3/Quantum/Analysis/NullConeGravity/MarkedRadiationAngular
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/MarkedRadiationAngular
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A closed scalar triad reduces the ordered angular overlap and weighted trace coefficient. -/

module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The angular momentum overlap and weighted temporal multipliers of a closed scalar triad. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular
noncomputable section

public abbrev Vec := Fin 3 → ℝ

@[expose] public def lengthSq (a : Vec) : ℝ := a ⬝ᵥ a
@[expose] public def areaSq (b c : Vec) : ℝ := (b ⨯₃ c) ⬝ᵥ (b ⨯₃ c)

private def geometricTerm (a b c : Vec) : ℝ :=
  lengthSq b * (a ⬝ᵥ c) * (1 - (3 / 2) * areaSq b c / (lengthSq b * lengthSq c))

private def ordered (a b c : Vec) : ℝ :=
  (geometricTerm a b c + geometricTerm a c b + geometricTerm b a c +
    geometricTerm b c a + geometricTerm c a b + geometricTerm c b a) / 2

private theorem closed_triangle (b c : Vec) (hb : lengthSq b ≠ 0) (hc : lengthSq c ≠ 0)
    (ha : lengthSq (-(b + c)) ≠ 0) :
    ordered (-(b + c)) b c = areaSq b c / 4 := by
  unfold ordered geometricTerm areaSq
  simp only [cross_dot_cross, lengthSq, dotProduct_neg, neg_dotProduct,
    add_dotProduct, dotProduct_add, dotProduct_comm c b]
  change b ⬝ᵥ b ≠ 0 at hb
  change c ⬝ᵥ c ≠ 0 at hc
  simp only [lengthSq, dotProduct_neg, neg_dotProduct, add_dotProduct,
    dotProduct_add, dotProduct_comm c b] at ha
  have hNeg := neg_ne_zero.mp ha
  field_simp [hb, hc, ha, hNeg]
  ring

private def traceWeight (H x y z : ℂ) : ℂ :=
  -(x ^ 2 * (y - 2 * H) * (z - 2 * H) + y ^ 2 * (z - 2 * H) * (x - 2 * H) +
    z ^ 2 * (x - 2 * H) * (y - 2 * H))

@[expose] public def traceSymbol (H x y z : ℂ) : ℂ :=
  let first := x + y + z
  let second := x * y + y * z + z * x
  let third := x * y * z
  (-first) * third + 2 * H * (first * second - 3 * third) -
    4 * H ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)

private theorem trace_identity (H x y z : ℂ) :
    traceWeight H x y z = traceSymbol H x y z := by
  dsimp [traceWeight, traceSymbol]
  ring


/-- The top ordered momentum and trace terms after clearing \(72 c^2 H^3\). -/
public def rawAngular (b c : Vec) (H speedSq x y z : ℂ) : ℂ :=
  -(12 * H) * speedSq * (ordered (-(b + c)) b c : ℂ) *
      ((x - 2 * H) * (y - 2 * H) * (z - 2 * H)) -
    (areaSq b c : ℂ) * traceWeight H x y z

/-- The angular group expressed using the common squared area and temporal multiplier sum. -/
@[expose] public def angularSymbol (b c : Vec) (H speedSq x y z : ℂ) : ℂ :=
  -(areaSq b c : ℂ) *
    (3 * H * speedSq * ((x - 2 * H) * (y - 2 * H) * (z - 2 * H)) +
      traceSymbol H x y z)

private theorem angular_identity (b c : Vec)
    (hb : lengthSq b ≠ 0) (hc : lengthSq c ≠ 0) (ha : lengthSq (-(b + c)) ≠ 0)
    (H speedSq x y z : ℂ) :
    rawAngular b c H speedSq x y z = angularSymbol b c H speedSq x y z := by
  unfold rawAngular angularSymbol
  rw [closed_triangle b c hb hc ha, trace_identity]
  push_cast
  ring

private theorem triangle_square_le_product {x y z μ : ℝ} (hμ : 0 < μ)
    (hx : μ ≤ x) (hy : μ ≤ y) (hz : μ ≤ z) (htri : x ≤ y + z) :
    x ^ 2 ≤ 2 * (x * y * z) / μ := by
  have hyz : μ * x ≤ 2 * y * z := calc
    μ * x ≤ μ * (y + z) := mul_le_mul_of_nonneg_left htri hμ.le
    _ = μ * y + μ * z := by ring
    _ ≤ z * y + y * z := add_le_add
      (mul_le_mul_of_nonneg_right hz (hμ.le.trans hy))
      (mul_le_mul_of_nonneg_right hy (hμ.le.trans hz))
    _ = 2 * y * z := by ring
  apply (le_div_iff₀ hμ).2
  calc
    x ^ 2 * μ = x * (μ * x) := by ring
    _ ≤ x * (2 * y * z) := mul_le_mul_of_nonneg_left hyz (hμ.le.trans hx)
    _ = 2 * (x * y * z) := by ring

private theorem pair_le_weighted_product {x y z μ : ℝ} (hμ : 0 < μ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : μ ≤ z) : x * y ≤ x * y * z / μ := by
  apply (le_div_iff₀ hμ).2
  exact mul_le_mul_of_nonneg_left hz (mul_nonneg hx hy)

public def traceEnvelope (H x y z : ℂ) (μ : ℝ) : ℝ :=
  let gap := ‖x + y + z‖
  gap + 6 * ‖H‖ * (gap / μ + 1) + 24 * ‖H‖ ^ 2 / μ

private theorem trace_bound (H x y z : ℂ) {μ : ℝ} (hμ : 0 < μ)
    (hx : μ ≤ ‖x‖) (hy : μ ≤ ‖y‖) (hz : μ ≤ ‖z‖)
    (hxt : ‖x‖ ≤ ‖y‖ + ‖z‖) (hyt : ‖y‖ ≤ ‖z‖ + ‖x‖)
    (hzt : ‖z‖ ≤ ‖x‖ + ‖y‖) :
    ‖traceSymbol H x y z‖ ≤ traceEnvelope H x y z μ * (‖x‖ * ‖y‖ * ‖z‖) := by
  let mass := ‖x‖ * ‖y‖ * ‖z‖
  let first := x + y + z
  let second := x * y + y * z + z * x
  let third := x * y * z
  have hthird : ‖third‖ = mass := by simp [third, mass]
  have hpairxy := pair_le_weighted_product hμ (norm_nonneg x) (norm_nonneg y) hz
  have hpairyz := pair_le_weighted_product hμ (norm_nonneg y) (norm_nonneg z) hx
  have hpairzx := pair_le_weighted_product hμ (norm_nonneg z) (norm_nonneg x) hy
  have hs : ‖second‖ ≤ 3 * mass / μ := calc
    ‖second‖ ≤ ‖x * y‖ + ‖y * z‖ + ‖z * x‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 3 * mass / μ := by
      simp only [norm_mul]
      have h₁ := add_le_add (add_le_add hpairxy hpairyz) hpairzx
      convert h₁ using 1
      simp only [mass]
      ring
  have hsqx := triangle_square_le_product hμ hx hy hz hxt
  have hsqy := triangle_square_le_product hμ hy hz hx hyt
  have hsqz := triangle_square_le_product hμ hz hx hy hzt
  have hp : ‖x ^ 2 + y ^ 2 + z ^ 2‖ ≤ 6 * mass / μ := calc
    ‖x ^ 2 + y ^ 2 + z ^ 2‖ ≤ ‖x ^ 2‖ + ‖y ^ 2‖ + ‖z ^ 2‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 6 * mass / μ := by
      simp only [norm_pow]
      have h₁ := add_le_add (add_le_add hsqx hsqy) hsqz
      convert h₁ using 1
      simp only [mass]
      ring
  have hm : ‖first * second - 3 * third‖ ≤ ‖first‖ * (3 * mass / μ) + 3 * mass := calc
    ‖first * second - 3 * third‖ ≤ ‖first * second‖ + ‖3 * third‖ := norm_sub_le _ _
    _ = ‖first‖ * ‖second‖ + 3 * mass := by
      rw [norm_mul, norm_mul, hthird]
      norm_num
    _ ≤ ‖first‖ * (3 * mass / μ) + 3 * mass := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hs (norm_nonneg first)) _
  change ‖(-first) * third + 2 * H * (first * second - 3 * third) -
    4 * H ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)‖ ≤ traceEnvelope H x y z μ * mass
  calc
    _ ≤ ‖(-first) * third‖ + ‖2 * H * (first * second - 3 * third)‖ +
        ‖4 * H ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖first‖ * mass + 2 * ‖H‖ * ‖first * second - 3 * third‖ +
        4 * ‖H‖ ^ 2 * ‖x ^ 2 + y ^ 2 + z ^ 2‖ := by
      simp only [norm_mul, norm_neg, hthird, norm_pow]
      norm_num
    _ ≤ ‖first‖ * mass + 2 * ‖H‖ * (‖first‖ * (3 * mass / μ) + 3 * mass) +
        4 * ‖H‖ ^ 2 * (6 * mass / μ) := by
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity)) _)
        (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = traceEnvelope H x y z μ * mass := by
      unfold traceEnvelope first
      ring


/-- The spectral weight in the absolute bound for the angular coefficient. -/
public def angularEnvelope (b c : Vec) (H speedSq x y z : ℂ) (μ : ℝ) : ℝ :=
  areaSq b c *
    (3 * ‖H‖ * ‖speedSq‖ * ‖(x - 2 * H) * (y - 2 * H) * (z - 2 * H)‖ +
      traceEnvelope H x y z μ * (‖x‖ * ‖y‖ * ‖z‖))

/-- The ordered angular reduction and its size estimate when temporal radii form a triangle. -/
public theorem marked_radiation_angular :
    let readout : Vec → Vec → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ := rawAngular
    ∀ (b c : Vec), lengthSq b ≠ 0 → lengthSq c ≠ 0 → lengthSq (-(b + c)) ≠ 0 →
      (∀ H speedSq x y z : ℂ, readout b c H speedSq x y z =
        angularSymbol b c H speedSq x y z) ∧
      (∀ (H speedSq x y z : ℂ) (μ : ℝ), 0 < μ →
        μ ≤ ‖x‖ → μ ≤ ‖y‖ → μ ≤ ‖z‖ →
        ‖x‖ ≤ ‖y‖ + ‖z‖ → ‖y‖ ≤ ‖z‖ + ‖x‖ → ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ‖readout b c H speedSq x y z‖ ≤ angularEnvelope b c H speedSq x y z μ) := by
  dsimp only
  intro b c hb hc ha
  refine ⟨angular_identity b c hb hc ha, ?_⟩
  intro H speedSq x y z μ hμ hx hy hz hxt hyt hzt
  have harea : 0 ≤ areaSq b c := by
    unfold areaSq
    rw [Matrix.vec3_dotProduct]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  rw [angular_identity b c hb hc ha, angularSymbol, angularEnvelope]
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg harea]
  apply mul_le_mul_of_nonneg_left _ harea
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  norm_num only [Complex.norm_ofNat]
  exact add_le_add_right (trace_bound H x y z hμ hx hy hz hxt hyt hzt) _

#print axioms marked_radiation_angular

end
end D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular
