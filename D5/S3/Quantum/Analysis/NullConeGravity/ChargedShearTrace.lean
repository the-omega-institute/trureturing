/- GID: D5/S3/Quantum/Analysis/NullConeGravity/ChargedShearTrace
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/ChargedShearTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Charged positive trace floor, transverse exponent and reciprocal energy gap. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
  Omega original.

  # Charged positive-shear trace branch

  The expanding square-root branch and inverse-trace energy of the homogeneous
  radiation and massless scalar model.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace

/-- Real parameters of the square-root branch. `massSq` is the positive
coefficient M², and `radiation` stands for A V^(2/3). -/
structure Branch where
  massSq : ℝ
  shear : ℝ
  coupling : ℝ
  charge : ℝ
  radiation : ℝ
  reciprocalCoeff : ℝ

/-- Expanding volume speed at zero radiation input. -/
noncomputable def limitingSpeed (d : Branch) : ℝ :=
  Real.sqrt (d.shear ^ 2 + 3 * d.coupling * d.charge ^ 2 / 2)

/-- Expanding volume speed at the supplied radiation input. -/
noncomputable def volumeSpeed (d : Branch) : ℝ :=
  Real.sqrt (d.shear ^ 2 + 3 * d.coupling * d.charge ^ 2 / 2 + d.radiation)

/-- Positive trace on the expanding branch. -/
noncomputable def chargedRadius (d : Branch) : ℝ :=
  d.massSq * (volumeSpeed d - d.shear)

/-- The fixed nonzero charge gives a positive trace floor and a positive
normalized transverse exponent. The inverse-trace energy has an exact square
gap and attains its sharp lower bound on the positive radius axis. -/
theorem charged_shear_trace :
    let observe := chargedRadius
    ∀ d : Branch,
      0 < d.massSq → 0 < d.shear → 0 < d.coupling → d.charge ≠ 0 →
      0 ≤ d.radiation → 0 < d.reciprocalCoeff →
      let L := limitingSpeed d
      let y := volumeSpeed d
      let B := 3 * d.coupling * d.charge ^ 2 / 2 + d.radiation
      let R := observe d
      let δ := (1 - d.shear / L) / 3
      let j := Real.sqrt d.reciprocalCoeff * |d.charge|
      (0 < d.massSq * (L - d.shear) ∧ d.massSq * (L - d.shear) ≤ R) ∧
      R ^ 2 + 2 * d.massSq * d.shear * R = d.massSq ^ 2 * B ∧
      (∀ r : ℝ, 0 < r → r ^ 2 + 2 * d.massSq * d.shear * r = d.massSq ^ 2 * B → r = R) ∧
      R = d.massSq * B / (y + d.shear) ∧
      (0 < δ ∧ δ < 1 / 3 ∧ δ = d.coupling * d.charge ^ 2 / (2 * L * (L + d.shear))) ∧
      (0 < j ∧ ∀ r : ℝ, 0 < r →
        r + d.reciprocalCoeff * d.charge ^ 2 / r = 2 * j + (r - j) ^ 2 / r ∧
        2 * j ≤ r + d.reciprocalCoeff * d.charge ^ 2 / r ∧
        (r + d.reciprocalCoeff * d.charge ^ 2 / r = 2 * j ↔ r = j)) := by
  dsimp only
  intro d hm hs hk hj hB hc
  let L := limitingSpeed d
  let y := volumeSpeed d
  let B := 3 * d.coupling * d.charge ^ 2 / 2 + d.radiation
  let R := chargedRadius d
  let δ := (1 - d.shear / L) / 3
  let j := Real.sqrt d.reciprocalCoeff * |d.charge|
  change (0 < d.massSq * (L - d.shear) ∧ d.massSq * (L - d.shear) ≤ R) ∧
    R ^ 2 + 2 * d.massSq * d.shear * R = d.massSq ^ 2 * B ∧
    (∀ r : ℝ, 0 < r → r ^ 2 + 2 * d.massSq * d.shear * r = d.massSq ^ 2 * B → r = R) ∧
    R = d.massSq * B / (y + d.shear) ∧
    (0 < δ ∧ δ < 1 / 3 ∧ δ = d.coupling * d.charge ^ 2 / (2 * L * (L + d.shear))) ∧
    (0 < j ∧ ∀ r : ℝ, 0 < r →
      r + d.reciprocalCoeff * d.charge ^ 2 / r = 2 * j + (r - j) ^ 2 / r ∧
      2 * j ≤ r + d.reciprocalCoeff * d.charge ^ 2 / r ∧
      (r + d.reciprocalCoeff * d.charge ^ 2 / r = 2 * j ↔ r = j))
  have hcharge : 0 < d.charge ^ 2 := sq_pos_of_ne_zero hj
  have hstiff : 0 < 3 * d.coupling * d.charge ^ 2 / 2 := by positivity
  have hLsq : L ^ 2 = d.shear ^ 2 + 3 * d.coupling * d.charge ^ 2 / 2 := by
    unfold L limitingSpeed
    exact Real.sq_sqrt (by positivity)
  have hysq : y ^ 2 = d.shear ^ 2 + B := by
    unfold y volumeSpeed B
    rw [Real.sq_sqrt (by positivity : 0 ≤ d.shear ^ 2 +
      3 * d.coupling * d.charge ^ 2 / 2 + d.radiation)]
    ring
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hsL : d.shear < L := by nlinarith [sq_nonneg (L - d.shear)]
  have hLy : L ≤ y := by
    unfold L y limitingSpeed volumeSpeed
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hB)
  have hL : 0 < L := hs.trans hsL
  have hy : d.shear < y := hsL.trans_le hLy
  have hRdef : R = d.massSq * (y - d.shear) := rfl
  have hR0 : 0 < d.massSq * (L - d.shear) := mul_pos hm (sub_pos.mpr hsL)
  have hfloor : d.massSq * (L - d.shear) ≤ R := by
    rw [hRdef]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hLy _) hm.le
  have hR : 0 < R := hR0.trans_le hfloor
  have hquad : R ^ 2 + 2 * d.massSq * d.shear * R = d.massSq ^ 2 * B := by
    rw [hRdef]
    calc
      _ = d.massSq ^ 2 * (y ^ 2 - d.shear ^ 2) := by ring
      _ = d.massSq ^ 2 * B := by rw [hysq]; ring
  have huniq : ∀ r : ℝ, 0 < r →
      r ^ 2 + 2 * d.massSq * d.shear * r = d.massSq ^ 2 * B → r = R := by
    intro r hr hqr
    have hf : (r - R) * (r + R + 2 * d.massSq * d.shear) = 0 := by
      calc
        _ = (r ^ 2 + 2 * d.massSq * d.shear * r) -
            (R ^ 2 + 2 * d.massSq * d.shear * R) := by ring
        _ = 0 := by rw [hqr, hquad]; ring
    have hpos : 0 < r + R + 2 * d.massSq * d.shear := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hpos))
  have hrat : R = d.massSq * B / (y + d.shear) := by
    apply (eq_div_iff (by linarith : y + d.shear ≠ 0)).2
    rw [hRdef]
    calc
      _ = d.massSq * (y ^ 2 - d.shear ^ 2) := by ring
      _ = _ := by rw [hysq]; ring
  have hδ0 : 0 < δ := by
    unfold δ
    exact div_pos (sub_pos.mpr ((div_lt_one hL).2 hsL)) (by norm_num)
  have hδ1 : δ < 1 / 3 := by
    unfold δ
    linarith [div_pos hs hL]
  have hδrat : δ = d.coupling * d.charge ^ 2 / (2 * L * (L + d.shear)) := by
    unfold δ
    have hsum : L + d.shear ≠ 0 := by positivity
    apply (eq_div_iff (by positivity : 2 * L * (L + d.shear) ≠ 0)).2
    field_simp [ne_of_gt hL, hsum]
    nlinarith
  have hj0 : 0 < j := by
    unfold j
    exact mul_pos (Real.sqrt_pos.2 hc) (abs_pos.2 hj)
  have hjsq : j ^ 2 = d.reciprocalCoeff * d.charge ^ 2 := by
    unfold j
    rw [mul_pow, Real.sq_sqrt hc.le, sq_abs]
  refine ⟨⟨hR0, hfloor⟩, hquad, huniq, hrat, ⟨hδ0, hδ1, hδrat⟩, hj0, ?_⟩
  intro r hr
  have hgap : r + d.reciprocalCoeff * d.charge ^ 2 / r = 2 * j + (r - j) ^ 2 / r := by
    rw [← hjsq]
    field_simp
    ring
  have hnn : 0 ≤ (r - j) ^ 2 / r := div_nonneg (sq_nonneg _) hr.le
  refine ⟨hgap, by linarith, ?_⟩
  constructor
  · intro he
    have hz : (r - j) ^ 2 = 0 := by
      have hz' : (r - j) ^ 2 / r = 0 := by linarith
      exact (div_eq_zero_iff.mp hz').resolve_right (ne_of_gt hr)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hz))
  · intro he
    rw [hgap, he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]

end D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace
