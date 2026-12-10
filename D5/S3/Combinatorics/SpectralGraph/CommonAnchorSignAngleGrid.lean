/- GID: D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Constancy of the common-anchor signed angle criterion between grid points. -/

/-
admission_basis: escape-witness
proof_shape: content (signed_angle_criterion_iff_on_grid_cell)
escape_witness: sin_ne_zero_of_not_mem_grid. A zero of sin(d * x) in (0, π),
for 0 < d ≤ N, gives a grid witness with denominator d and a natural numerator
obtained by bounding the integer zero index between 0 and d. This exclusion
feeds the intermediate-value argument for sign constancy and the tests that
compare cosines when a sine vanishes.
Direct frozen dependencies: none.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Ring

/-!
# The grid of common-anchor signed angles

The signed scalar criterion uses sine signs and two types of tests that compare a
cosine to zero only when the corresponding sine vanishes. The mixed terms reduce
to sines at differences of frequencies. Each nonzero frequency has absolute
value at most the cycle length, so the grid contains all of its zeros in
`(0, π)`. At frequency zero the sine is identically zero and the cosine is one.
-/

open Set SignType

public section

namespace D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid

/-- Fractions of `π` with positive denominator at most `N`. -/
def angleGrid (N : ℕ) : Set ℝ :=
  {x | ∃ d : ℕ, 0 < d ∧ d ≤ N ∧ ∃ k : ℕ, k ≤ d ∧ x = (k : ℝ) * Real.pi / d}

private theorem sin_ne_zero_of_not_mem_grid {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi) (hgrid : x ∉ angleGrid N) :
    Real.sin ((d : ℝ) * x) ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hzero
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk₀ : 0 ≤ (k : ℝ) := by
    apply nonneg_of_mul_nonneg_left ?_ Real.pi_pos
    rw [hk]
    exact mul_nonneg hd'.le hx.1.le
  have hkd : (k : ℝ) ≤ d := by
    apply (mul_le_mul_iff_left₀ Real.pi_pos).mp
    rw [hk]
    exact mul_le_mul_of_nonneg_left hx.2.le hd'.le
  have hk₀' : 0 ≤ k := by exact_mod_cast hk₀
  have hkcast : (k.toNat : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk₀'
  apply hgrid
  refine ⟨d, hd, hdN, k.toNat, ?_, ?_⟩
  · exact_mod_cast (show (k.toNat : ℝ) ≤ d from hkcast ▸ hkd)
  · rw [hkcast, hk]
    exact (eq_div_iff hd'.ne').2 (mul_comm x (d : ℝ))

private theorem sign_eq_of_continuousOn {U : Set ℝ} (hU : IsPreconnected U)
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) {f : ℝ → ℝ} (hf : ContinuousOn f U)
    (hne : ∀ z ∈ U, f z ≠ 0) : sign (f x) = sign (f y) := by
  have no_cross {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (hfa : f a < 0)
      (hfb : 0 < f b) : False := by
    obtain ⟨z, hz, hfz⟩ := hU.intermediate_value ha hb hf ⟨hfa.le, hfb.le⟩
    exact hne z hz hfz
  rcases lt_or_gt_of_ne (hne x hx) with hfx | hfx
  · have hfy : f y < 0 :=
      lt_of_le_of_ne (le_of_not_gt (no_cross hx hy hfx)) (hne y hy)
    rw [sign_neg hfx, sign_neg hfy]
  · have hfy : 0 < f y :=
      lt_of_le_of_ne (le_of_not_gt (fun h => no_cross hy hx h hfx)) (hne y hy).symm
    rw [sign_pos hfx, sign_pos hfy]

private theorem sign_sin_on_grid_cell {N d : ℕ} (hdN : d ≤ N)
    {U : Set ℝ} (hU : IsPreconnected U) (hinside : U ⊆ Ioo (0 : ℝ) Real.pi)
    (hgrid : Disjoint U (angleGrid N)) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    sign (Real.sin ((d : ℝ) * x)) = sign (Real.sin ((d : ℝ) * y)) := by
  by_cases hd : d = 0
  · simp [hd]
  exact sign_eq_of_continuousOn hU hx hy
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    (fun z hz => sin_ne_zero_of_not_mem_grid (Nat.pos_of_ne_zero hd) hdN
      (hinside hz) (Set.disjoint_left.mp hgrid hz))

private theorem sign_sin_sub_on_grid_cell {N m n : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    {U : Set ℝ} (hU : IsPreconnected U) (hinside : U ⊆ Ioo (0 : ℝ) Real.pi)
    (hgrid : Disjoint U (angleGrid N)) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    sign (Real.sin ((m : ℝ) * x - (n : ℝ) * x)) =
      sign (Real.sin ((m : ℝ) * y - (n : ℝ) * y)) := by
  by_cases h : n ≤ m
  · have diff (z : ℝ) : (m : ℝ) * z - (n : ℝ) * z = ((m - n : ℕ) : ℝ) * z := by
      rw [Nat.cast_sub h, sub_mul]
    simp only [diff]
    exact sign_sin_on_grid_cell ((Nat.sub_le m n).trans hm) hU hinside hgrid hx hy
  · have h' : m ≤ n := le_of_not_ge h
    have diff (z : ℝ) : (m : ℝ) * z - (n : ℝ) * z = -(((n - m : ℕ) : ℝ) * z) := by
      rw [Nat.cast_sub h', sub_mul, neg_sub]
    have neg_sign (z : ℝ) : sign (-z) = sign (-1 : ℝ) * sign z := by
      rw [← sign_mul, neg_one_mul]
    simp only [diff, Real.sin_neg]
    rw [neg_sign (Real.sin (((n - m : ℕ) : ℝ) * x)),
      neg_sign (Real.sin (((n - m : ℕ) : ℝ) * y)),
      sign_sin_on_grid_cell ((Nat.sub_le n m).trans hn) hU hinside hgrid hx hy]

private theorem zero_sin_and_sign_cos_on_grid_cell {N d : ℕ} (hdN : d ≤ N)
    {U : Set ℝ} (hinside : U ⊆ Ioo (0 : ℝ) Real.pi) (hgrid : Disjoint U (angleGrid N))
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) (u v : ℝ) (t : SignType) :
    (u * Real.sin ((d : ℝ) * x) = 0 ∧ sign (u * v * Real.cos ((d : ℝ) * x)) = t) ↔
      (u * Real.sin ((d : ℝ) * y) = 0 ∧ sign (u * v * Real.cos ((d : ℝ) * y)) = t) := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases hu : u = 0
  · simp [hu]
  have hs (z : ℝ) (hz : z ∈ U) : Real.sin ((d : ℝ) * z) ≠ 0 :=
    sin_ne_zero_of_not_mem_grid (Nat.pos_of_ne_zero hd) hdN (hinside hz)
      (Set.disjoint_left.mp hgrid hz)
  simp [mul_ne_zero hu (hs x hx), mul_ne_zero hu (hs y hy)]

/-- Every sign and conditional cosine test used by the signed angle criterion
has the same value at any two angles in a connected part of the grid complement.
The coefficients may be any fixed reals, including the prescribed signs `±1`. -/
private theorem sign_tests_on_grid_cell {ι : Type*} {N : ℕ} (q : ι → ℕ)
    (hq : ∀ j, q j ≤ N) (signFull : ℝ) (signReturn : ι → ℝ)
    {U : Set ℝ} (hU : IsPreconnected U) (hinside : U ⊆ Ioo (0 : ℝ) Real.pi)
    (hgrid : Disjoint U (angleGrid N)) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    let s (z : ℝ) := Real.sin ((N : ℝ) * z)
    let c (z : ℝ) := signFull * Real.cos ((N : ℝ) * z)
    let b (z : ℝ) (j : ι) := signReturn j * Real.sin ((q j : ℝ) * z)
    let a (z : ℝ) (j : ι) := signFull * signReturn j * Real.cos ((q j : ℝ) * z)
    sign (s x) = sign (s y) ∧
    (∀ j, sign (b x j) = sign (b y j)) ∧
    (∀ j, sign (b x j * s x) = sign (b y j * s y)) ∧
    ((s x = 0 ∧ 0 < c x) ↔ (s y = 0 ∧ 0 < c y)) ∧
    (∀ j, sign (b x j * (c x * b x j - a x j * s x)) =
      sign (b y j * (c y * b y j - a y j * s y))) ∧
    (∀ j, (b x j = 0 ∧ a x j < 0) ↔ (b y j = 0 ∧ a y j < 0)) ∧
    (∀ j k, sign (-a x j * b x k + a x k * b x j) =
      sign (-a y j * b y k + a y k * b y j)) := by
  intro s c b a
  have hs : sign (s x) = sign (s y) :=
    sign_sin_on_grid_cell le_rfl hU hinside hgrid hx hy
  have hb (j : ι) : sign (b x j) = sign (b y j) := by
    dsimp [b]
    rw [sign_mul, sign_mul, sign_sin_on_grid_cell (hq j) hU hinside hgrid hx hy]
  have hmix (z : ℝ) (j : ι) : c z * b z j - a z j * s z =
      signFull * signReturn j * Real.sin ((q j : ℝ) * z - (N : ℝ) * z) := by
    dsimp [s, c, b, a]
    rw [Real.sin_sub]
    ring
  have hmixSign (j : ι) :
      sign (c x * b x j - a x j * s x) = sign (c y * b y j - a y j * s y) := by
    simp only [hmix, sign_mul,
      sign_sin_sub_on_grid_cell (hq j) le_rfl hU hinside hgrid hx hy]
  have hpair (z : ℝ) (j k : ι) : -a z j * b z k + a z k * b z j =
      signFull * signReturn j * signReturn k *
        Real.sin ((q j : ℝ) * z - (q k : ℝ) * z) := by
    dsimp [b, a]
    rw [Real.sin_sub]
    ring
  refine ⟨hs, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [sign_mul (b x j) (s x), sign_mul (b y j) (s y), hb j, hs]
  · simpa only [s, c, one_mul, sign_eq_one_iff] using
      zero_sin_and_sign_cos_on_grid_cell le_rfl hinside hgrid hx hy 1 signFull 1
  · intro j
    simp only [sign_mul, hb j, hmixSign j]
  · intro j
    simpa only [b, a, mul_comm signFull (signReturn j), sign_eq_neg_one_iff] using
      zero_sin_and_sign_cos_on_grid_cell (hq j) hinside hgrid hx hy
        (signReturn j) signFull (-1)
  · intro j k
    simp only [hpair, sign_mul,
      sign_sin_sub_on_grid_cell (hq j) (hq k) hU hinside hgrid hx hy]

/-- The imaginary sign condition and the four real-cap alternatives. -/
@[expose] def signedAngleCriterion {ι : Type*} (s c : ℝ) (b a : ι → ℝ) : Prop :=
  ((s ≠ 0 → ∃ j, 0 < b j * s) ∧
    (s = 0 → (∀ j, b j = 0) ∨ ((∃ j, 0 < b j) ∧ (∃ k, b k < 0)))) ∧
  ((s = 0 ∧ 0 < c) ∨
    (∃ j, 0 < b j * s ∧ 0 < b j * (c * b j - a j * s)) ∨
    (∃ j, b j = 0 ∧ a j < 0) ∨
    (∃ j k, 0 < b j ∧ b k < 0 ∧ -a j * b k + a k * b j < 0))

/-- The complete signed angle criterion is constant between grid points. -/
theorem signed_angle_criterion_iff_on_grid_cell {ι : Type*} {N : ℕ} (q : ι → ℕ)
    (hq : ∀ j, q j ≤ N) (signFull : ℝ) (signReturn : ι → ℝ)
    {U : Set ℝ} (hU : IsPreconnected U) (hinside : U ⊆ Ioo (0 : ℝ) Real.pi)
    (hgrid : Disjoint U (angleGrid N)) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    let s (z : ℝ) := Real.sin ((N : ℝ) * z)
    let c (z : ℝ) := signFull * Real.cos ((N : ℝ) * z)
    let b (z : ℝ) (j : ι) := signReturn j * Real.sin ((q j : ℝ) * z)
    let a (z : ℝ) (j : ι) := signFull * signReturn j * Real.cos ((q j : ℝ) * z)
    signedAngleCriterion (s x) (c x) (b x) (a x) ↔
      signedAngleCriterion (s y) (c y) (b y) (a y) := by
  intro s c b a
  obtain ⟨hs, hb, hbs, hR0, hR1, hD0, hD2⟩ :=
    sign_tests_on_grid_cell q hq signFull signReturn hU hinside hgrid hx hy
  change sign (s x) = sign (s y) at hs
  change ∀ j, sign (b x j) = sign (b y j) at hb
  change ∀ j, sign (b x j * s x) = sign (b y j * s y) at hbs
  change (s x = 0 ∧ 0 < c x) ↔ (s y = 0 ∧ 0 < c y) at hR0
  change ∀ j, sign (b x j * (c x * b x j - a x j * s x)) =
    sign (b y j * (c y * b y j - a y j * s y)) at hR1
  change ∀ j, (b x j = 0 ∧ a x j < 0) ↔ (b y j = 0 ∧ a y j < 0) at hD0
  change ∀ j k, sign (-a x j * b x k + a x k * b x j) =
    sign (-a y j * b y k + a y k * b y j) at hD2
  have zero {u v : ℝ} (h : sign u = sign v) : u = 0 ↔ v = 0 :=
    sign_eq_zero_iff.symm.trans ((Iff.of_eq (congrArg (· = 0) h)).trans sign_eq_zero_iff)
  have pos {u v : ℝ} (h : sign u = sign v) : 0 < u ↔ 0 < v :=
    sign_eq_one_iff.symm.trans ((Iff.of_eq (congrArg (· = 1) h)).trans sign_eq_one_iff)
  have neg {u v : ℝ} (h : sign u = sign v) : u < 0 ↔ v < 0 :=
    sign_eq_neg_one_iff.symm.trans ((Iff.of_eq (congrArg (· = -1) h)).trans sign_eq_neg_one_iff)
  simp only [signedAngleCriterion, hR0, hD0]
  simp only [ne_eq, zero hs, fun j => zero (hb j), fun j => pos (hb j), fun j => neg (hb j),
    fun j => pos (hbs j), fun j => pos (hR1 j), fun j k => neg (hD2 j k)]

end D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
