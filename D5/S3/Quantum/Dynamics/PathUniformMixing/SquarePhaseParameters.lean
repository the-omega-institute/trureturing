/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.RingTheory.RootsOfUnity.Complex]
   utility: none
   digest: The root word and mixture probabilities for the stretched square phase law. -/

module

public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! The root word and mixture probabilities for phase laws at odd squares. -/

open scoped BigOperators

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.SquarePhaseParameters

/-- The evenly spaced word with exponents 0, 2, …, 2b − 2. -/
private noncomputable def spacedWord {b : ℕ} (ζ : ℂ) (i : Fin b) : ℂ :=
  ζ ^ (2 * i.val)

private theorem spacedWord_sum_norm {p b : ℕ} (hp : 5 ≤ p) (hb : 2 * b + 1 = p)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) (hRe : 0 ≤ ζ.re) :
    ‖∑ a : Fin b, spacedWord ζ a‖ ≤ 1 := by
  let S := ∑ a : Fin b, spacedWord ζ a
  have hsum : S = ∑ i ∈ Finset.range b, (ζ ^ 2) ^ i := by
    simp only [S, spacedWord, Fin.sum_univ_eq_sum_range, pow_mul]
  have hgeom : S * (ζ ^ 2 - 1) = ζ ^ (2 * b) - 1 := by
    rw [hsum, geom_sum_mul, pow_mul]
  have hpow : ζ ^ (2 * b) * ζ = 1 := by rw [← pow_succ, hb, hζ.pow_eq_one]
  have hζne : ζ - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact hζ.ne_one (by omega)
  have hprod : (ζ - 1) * (ζ * (ζ + 1) * S + 1) = 0 := by
    linear_combination ζ * hgeom + hpow
  have heq : ζ * (ζ + 1) * S = -1 := by
    have h := (mul_eq_zero.mp hprod).resolve_left hζne
    linear_combination h
  have hζnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  have hpos : 1 ≤ ‖ζ + 1‖ := by
    have h := Complex.re_le_norm (ζ + 1)
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have hn := congrArg norm heq
  simp only [norm_mul, hζnorm, one_mul, norm_neg, norm_one] at hn
  calc
    ‖S‖ = 1 * ‖S‖ := (one_mul _).symm
    _ ≤ ‖ζ + 1‖ * ‖S‖ := mul_le_mul_of_nonneg_right hpos (norm_nonneg _)
    _ = 1 := hn

/-- The spaced word as a tuple of roots whose sum has norm at most one. -/
public noncomputable def spacedRootWord {p b : ℕ} (hp : 5 ≤ p) (hb : 2 * b + 1 = p)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) (hRe : 0 ≤ ζ.re) :
    {word : Fin b → ℂ // (∀ i, word i ^ p = 1) ∧ ‖∑ a, word a‖ ≤ 1} := by
  refine ⟨spacedWord ζ, ?_, spacedWord_sum_norm hp hb ζ hζ hRe⟩
  intro i
  change (ζ ^ (2 * i.val)) ^ p = 1
  rw [← pow_mul, mul_comm (2 * i.val) p, pow_mul, hζ.pow_eq_one, one_pow]

/-- The outer grouped probability and the conditional probability of the correlated word. -/
public noncomputable def squareMixingWeights {p : ℝ} (hp : 3 ≤ p) :
    let stretch := 1 + 1 / (2 * p)
    {weights : ℝ × ℝ //
      let x := weights.1
      let alpha := weights.2
      1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < alpha ∧ alpha < 1 ∧
        x + (1 - x) * (-1 / (p - 1)) = -stretch / (p ^ 2 - 1) ∧
        x * alpha * (-1 / (p - 2)) = -stretch / (p ^ 2 - 1)} := by
  intro stretch
  let x := (1 - stretch / (p + 1)) / p
  let alpha := stretch * p * (p - 2) / ((p - 1) * (p + 1 - stretch))
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hStretch : 1 < stretch := by
    dsimp [stretch]
    linarith [show 0 < (1 : ℝ) / (2 * p) by positivity]
  have hStretch' : stretch < 2 := by
    have h := (div_lt_one (show 0 < 2 * p by positivity)).2 (show 1 < 2 * p by linarith)
    dsimp [stretch]
    linarith
  have hGap : 0 < p + 1 - stretch := by linarith
  have hxs : x = (p + 1 - stretch) / (p * (p + 1)) := by
    dsimp [x]
    field_simp
  have hx : 0 < x := by rw [hxs]; positivity
  have hx' : x < 1 := by
    change (1 - stretch / (p + 1)) / p < 1
    apply (div_lt_one hp0).2
    have h : 0 < stretch / (p + 1) := by positivity
    linarith
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have ha' : alpha < 1 := by
    dsimp [alpha]
    apply (div_lt_one (mul_pos hp1 hGap)).2
    have hd : stretch - 1 = 1 / (2 * p) := by dsimp [stretch]; ring
    have h : (stretch - 1) * (p ^ 2 - p - 1) < p := by
      rw [hd, div_mul_eq_mul_div]
      apply (div_lt_iff₀ (show 0 < 2 * p by positivity)).2
      nlinarith [sq_nonneg p]
    nlinarith only [h]
  have hfactor : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
  refine ⟨(x, alpha), hStretch, hx, hx', ha, ha', ?_, ?_⟩
  · rw [hxs, hfactor]
    field_simp
    ring
  · rw [hxs, hfactor]
    dsimp [alpha]
    field_simp

/-- The probability of the all-one word, balanced against a word of squared norm `u`. -/
public noncomputable def oppositeWordWeight {b u : ℝ} (hb : 1 < b) (hu : u ≤ 1) :
    {t : ℝ // 0 ≤ t ∧ t ≤ 1 ∧
      t * ((b ^ 2 - b) / (b * (b - 1))) + (1 - t) * ((u - b) / (b * (b - 1))) =
        -1 / (2 * b - 1) ∧
      t * (-b ^ 2 / b ^ 2) + (1 - t) * (-u / b ^ 2) = -1 / (2 * b - 1)} := by
  let t := (b ^ 2 / (2 * b - 1) - u) / (b ^ 2 - u)
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hd : 0 < 2 * b - 1 := by linarith
  have hbelow : u ≤ b ^ 2 / (2 * b - 1) := hu.trans
    ((le_div_iff₀ hd).2 (by nlinarith [sq_nonneg (b - 1)]))
  have habove : b ^ 2 / (2 * b - 1) < b ^ 2 := by
    apply (div_lt_iff₀ hd).2
    nlinarith [mul_pos (sq_pos_of_pos hb0) hb1]
  have hgap : 0 < b ^ 2 - u := sub_pos.mpr (hbelow.trans_lt habove)
  have hbalance : t * b ^ 2 + (1 - t) * u = b ^ 2 / (2 * b - 1) := by
    calc
      _ = t * (b ^ 2 - u) + u := by ring
      _ = _ := by dsimp [t]; rw [div_mul_cancel₀ _ hgap.ne']; ring
  refine ⟨t, div_nonneg (sub_nonneg.mpr hbelow) hgap.le,
    (div_le_one hgap).2 (by linarith), ?_, ?_⟩
  · calc
      _ = (t * b ^ 2 + (1 - t) * u - b) / (b * (b - 1)) := by ring
      _ = _ := by
        rw [hbalance]
        have hnum : b ^ 2 / (2 * b - 1) - b = -(b * (b - 1)) / (2 * b - 1) := by
          apply (eq_div_iff hd.ne').2
          rw [sub_mul, div_mul_cancel₀ _ hd.ne']
          ring
        rw [hnum, div_right_comm, neg_div, div_self (mul_ne_zero hb0.ne' hb1.ne')]
  · calc
      _ = -(t * b ^ 2 + (1 - t) * u) / b ^ 2 := by ring
      _ = _ := by rw [hbalance]; field_simp

end D5.S3.Quantum.Dynamics.PathUniformMixing.SquarePhaseParameters
