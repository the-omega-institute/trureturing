/- GID: D5/S3/Arith/Divisors/DimitrovPairSumC2
   generality: I
   mirror-B: D5/B/S3/Arith/Divisors/DimitrovPairSumC2
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove Dimitrov's second lower bound for powered pair sums. -/

/-
admission_basis: open-problem-resolution (#36149; candidate Proved)
escape_witness: none
proof_shape:
  claim: bind-only source definition; consumer: result.
  paper_bound_eq_normalized: bind-only source port; consumer: result.
  result: bind-only; external endpoint: arXiv:2606.12484v1, Conjecture 2.
Direct dependencies: DimitrovLowerBoundsC4C5.psi_ge,
DimitrovLowerBoundsC4C5.sigma_ge_psi, DimitrovPsiSigmaSeparation.separation,
DimitrovLowerBoundsC4C5.ordered_reciprocal_bound.
-/

import D5.S3.Arith.Divisors.DimitrovPsiSigmaSeparation

/-!
# Dimitrov's second powered pair-sum inequality

For naturals `n ≥ 2` and `k ≥ 1`, take the three pairwise sums of Euler's
totient, Dedekind's psi, and the divisor sum at `n`. Conjecture 2 of
arXiv:2606.12484v1 bounds the product of the sum of their `k`th powers and
the sum of the reciprocals of those powers from below.
-/

set_option autoImplicit false

namespace D5.S3.Arith.Divisors.DimitrovPairSumC2

open D5.S3.Arith.Divisors.OeisA344695GcdSigmaPsiPrimes (psi)
open D5.S3.Arith.Divisors.DimitrovLowerBoundsC4C5 (psi_ge sigma_ge_psi ordered_reciprocal_bound)

/-- The complete Conjecture 2 of arXiv:2606.12484v1. -/
def claim : Prop := ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k →
  let x : ℝ := (Nat.totient n : ℝ) + (psi n : ℝ)
  let y : ℝ := (Nat.totient n : ℝ) + (ArithmeticFunction.sigma 1 n : ℝ)
  let z : ℝ := (psi n : ℝ) + (ArithmeticFunction.sigma 1 n : ℝ)
  (x ^ k + y ^ k + z ^ k) * (1 / x ^ k + 1 / y ^ k + 1 / z ^ k) ≥
    (5 * (n : ℝ) ^ k * ((n : ℝ) + 1) ^ k +
      2 * ((n : ℝ) + 1) ^ (2 * k) + 2 * (n : ℝ) ^ (2 * k)) /
    ((n : ℝ) ^ k * ((n : ℝ) + 1) ^ k)

/-
MODIFIED APACHE-2.0 SOURCE PORT of FrontierMathLean.paper_bound_eq_normalized
from pro20541/dimitrov-conjectures-lean at 95809b59deefd8dfad81e398250aedd7e1aea3b3,
FrontierMathLean/ThreeTermInequality.lean. Upstream development was directed by
Michael Mazur, with substantive OpenAI Codex generation disclosed upstream.
The port uses private visibility and the receiving module's namespace and imports.
The complete license is docs/reports/licenses/dimitrov-LICENSE.txt.
The pinned locator and retirement condition are in Library/ArithUnits/mazur2026reciprocal.md.
-/
/-- Algebraic conversion between the normalized bound used in the proof and
the expanded rational expression used in Dimitrov's paper. -/
private lemma paper_bound_eq_normalized
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    (5 * (u * v) ^ k + 2 * v ^ (2 * k) + 2 * u ^ (2 * k)) /
        (u * v) ^ k =
      5 + 2 * ((v / u) ^ k + ((v / u) ^ k)⁻¹) := by
  have hpowv : v ^ (2 * k) = (v ^ k) ^ 2 := by
    rw [Nat.mul_comm 2 k, pow_mul]
  have hpowu : u ^ (2 * k) = (u ^ k) ^ 2 := by
    rw [Nat.mul_comm 2 k, pow_mul]
  rw [hpowv, hpowu, mul_pow, div_pow]
  field_simp [hu.ne', hv.ne']
  ring

/-- The full source reciprocal-product inequality for all n ≥ 2 and k ≥ 1. -/
theorem result : claim := by
  intro n hn k _hk
  have hp := psi_ge hn
  have hsp := sigma_ge_psi hn
  have hphi : 0 < (Nat.totient n : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < n))
  have hpsi : 0 < (psi n : ℝ) := by
    exact_mod_cast (show 0 < psi n by omega)
  have hsigma : 0 < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast (show 0 < ArithmeticFunction.sigma 1 n by omega)
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  let x : ℝ := (Nat.totient n : ℝ) + (psi n : ℝ)
  let y : ℝ := (Nat.totient n : ℝ) + (ArithmeticFunction.sigma 1 n : ℝ)
  let z : ℝ := (psi n : ℝ) + (ArithmeticFunction.sigma 1 n : ℝ)
  let q : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  let X := x ^ k
  let Y := y ^ k
  let Z := z ^ k
  have hx : 0 < x := add_pos hphi hpsi
  have hy : 0 < y := add_pos hphi hsigma
  have hz : 0 < z := add_pos hpsi hsigma
  have hxy : x ≤ y := by
    dsimp [x, y]
    exact_mod_cast (Nat.add_le_add_left hsp (Nat.totient n))
  have hq : 1 ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hn0).2
    linarith
  have hqy : q * y ≤ z :=
    (le_div_iff₀ hy).mp (D5.S3.Arith.Divisors.DimitrovPsiSigmaSeparation.separation n hn).1
  have hX : 0 < X := pow_pos hx k
  have hY : 0 < Y := pow_pos hy k
  have hZ : 0 < Z := pow_pos hz k
  have hXY : X ≤ Y := pow_le_pow_left₀ hx.le hxy k
  have hqk : 1 ≤ q ^ k := one_le_pow₀ hq
  have hpowered : q ^ k * Y ≤ Z := by
    simpa only [Y, Z, mul_pow] using
      pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hq) hy.le) hqy k
  have hYZ : Y ≤ Z := calc
    Y = 1 * Y := (one_mul Y).symm
    _ ≤ q ^ k * Y := mul_le_mul_of_nonneg_right hqk hY.le
    _ ≤ Z := hpowered
  have hfloor : q ^ k ≤ Y⁻¹ / Z⁻¹ := calc
    q ^ k ≤ Z / Y := (le_div_iff₀ hY).2 hpowered
    _ = Y⁻¹ / Z⁻¹ := by
      simp only [div_eq_mul_inv, inv_inv]
      exact mul_comm _ _
  have hbound := ordered_reciprocal_bound
    (inv_pos.mpr hZ) ((inv_le_inv₀ hZ hY).2 hYZ)
    ((inv_le_inv₀ hY hX).2 hXY) hqk hfloor
  have hinversion :
      (Z⁻¹ + Y⁻¹ + X⁻¹) * (1 / Z⁻¹ + 1 / Y⁻¹ + 1 / X⁻¹) =
        (X + Y + Z) * (1 / X + 1 / Y + 1 / Z) := by
    simp only [one_div, inv_inv]
    ac_rfl
  rw [hinversion] at hbound
  change (X + Y + Z) * (1 / X + 1 / Y + 1 / Z) ≥ _
  calc
    _ ≥ 5 + 2 * (q ^ k + 1 / q ^ k) := hbound
    _ = _ := by
      simpa only [q, mul_pow, one_div, mul_assoc] using
        (paper_bound_eq_normalized hn0 (add_pos hn0 zero_lt_one) k).symm

end D5.S3.Arith.Divisors.DimitrovPairSumC2
