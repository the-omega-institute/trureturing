/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The uniform chordal coefficient four gives a fixed gap in every dimension at least eighteen. -/
import D5.S3.Combinatorics.Graph.Chordal.UniformGainPotential
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical

/-! # The reconstruction gap in dimensions at least eighteen -/

namespace KLLChordalGap

variable {X V : Type*} [NormedAddCommGroup X] [Finite V]

private theorem four_margin_le_kllBound {d : ℕ} (hd : 18 ≤ d) :
    (4 : ℝ) + 1 / 10 ≤ kllBound d := by
  have hd' : (18 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (447 : ℝ) / 100 ≤ Real.sqrt ((d : ℝ) + 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  unfold kllBound
  apply (le_div_iff₀ (by positivity)).2
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ (d : ℝ) - 1 by linarith)
  linarith

/-- Every finite chordal gain with curl at most one has a reconstruction whose radius is
at most one tenth below the König–Lewis–Lin bound in all dimensions at least eighteen. -/
theorem kll_chordal_gap_high_dimension {d : ℕ} (hd : 18 ≤ d)
    {G : SimpleGraph V} (hG : G.IsChordal) (g : V → V → X)
    (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ kllBound d - 1 / 10 := by
  obtain ⟨a, ha⟩ := hG.exists_uniform_approximate_gain_potential
    (fun x y => Multiplicative.ofAdd (g x y)) 1 zero_le_one
    (fun x y h => hrev x y h) (fun x y z hxy hyz hxz => by
      change dist (g x y + g y z) (g x z) ≤ 1
      rw [dist_eq_norm, sub_eq_add_neg, ← hrev x z hxz]
      exact htri x y z hxy hyz hxz)
  refine ⟨fun v => Multiplicative.toAdd (a v), fun x y hxy => ?_⟩
  have h := ha x y hxy
  change dist (g x y) (-(a x).toAdd + (a y).toAdd) ≤ 4 * 1 at h
  rw [dist_eq_norm, mul_one] at h
  have he : g x y - (-(a x).toAdd + (a y).toAdd) =
      g x y + (a x).toAdd - (a y).toAdd := by abel
  rw [he] at h
  exact h.trans (by linarith only [four_margin_le_kllBound hd])

/-- In every dimension of the form `q² - 2` with `q ≥ 5`, the reconstruction gap
is at least `1 / (2^42 q^7)`. The estimate includes even values of `q`. -/
theorem kll_chordal_gap_odd_square {q : ℕ} (hq : 5 ≤ q)
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (_hdX : Module.finrank ℝ X = q ^ 2 - 2)
    {G : SimpleGraph V} (hG : G.IsChordal) (g : V → V → X)
    (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) :
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖g x y + p x - p y‖ ≤ kllBound (q ^ 2 - 2) - 1 / ((2 : ℝ)^42 * (q : ℝ)^7) := by
  have hd : 18 ≤ q ^ 2 - 2 := by
    have hq2 : 5 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
    omega
  obtain ⟨p, hp⟩ := kll_chordal_gap_high_dimension hd hG g hrev htri
  refine ⟨p, fun x y hxy => (hp x y hxy).trans ?_⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hpow : (1 : ℝ) ≤ (q : ℝ) ^ 7 := one_le_pow₀ hq'
  have hden : (10 : ℝ) ≤ (2 : ℝ)^42 * (q : ℝ)^7 := by
    calc
      _ ≤ (2 : ℝ)^42 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hgap := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hden)
  linarith

end KLLChordalGap
