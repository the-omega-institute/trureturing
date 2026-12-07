/- GID: D5/S3/Quantum/Dynamics/GroverBandMinimax
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/GroverBandMinimax
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Exact continuous Grover band minimum and rational schedule threshold. -/

/-
proof_shape: attained_band_minimum, optimal_iff_affine_minimizer,
  critical_denominator, critical_schedule: content.
proof_shape: rational_deviation: bind-only.
  Inlining peak_distance and round_error_neg reduces the proof to instances of
  the pinned Mathlib.Algebra.Order.Round lemmas round_natCast_add, round_le,
  and abs_sub_round_div_natCast_eq, with algebraic, cast, and absolute-value
  normalization. The two round_le inequalities are combined by le_antisymm.
  radius_affine uses rational_deviation to rewrite the short-schedule radius.
  long_dominated uses its m = 0 instance to compute the radius at q.
  optimal_iff_affine_minimizer uses radius_affine to compare short schedules
  and long_dominated to exclude longer ones.
escape_witness: the signed clipped displacement realizes the infimum on the
  whole real band. The signed residue of the modular inverse gives a sharp
  simultaneous comparison with every shorter odd schedule.
admission_basis: escape-witness for Quantum Geometry Chapter 15.1 (#41203).
direct_frozen_dependencies: none in the analytic module. The pointwise
  interpretation applies CoherentUniformAmplification.uniform_operator_rotation.
-/

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic

/-! # Fixed-count Grover rotation on a continuous angle band

The band minimum is realized by a signed displacement toward the farther
endpoint, clipped at the adjacent zero. At a rational center the least
absolute residues give the affine comparison of the remaining schedules.
-/

noncomputable section

namespace D5.S3.Quantum.Dynamics.GroverBandMinimax

open Real Set

/-- The peak selected by rounding in units of one peak spacing. -/
def nearestPeak (x : ℝ) : ℝ := π / 2 + (round (x / π - 1 / 2) : ℤ) * π

/-- The angular distance to the nearest peak, in radians. -/
def peakDeviation (x : ℝ) : ℝ := |x - nearestPeak x|

/-- The pointwise probability for the fixed schedule with phase multiplier `d`. -/
def pointSuccess (d : ℕ) (θ : ℝ) : ℝ := sin ((d : ℝ) * θ) ^ 2

/-- The worst success on the band, expressed by the clipped angular radius. -/
def guarantee (d : ℕ) (θ₀ h : ℝ) : ℝ :=
  cos (min (π / 2) (peakDeviation ((d : ℝ) * θ₀) + d * h)) ^ 2

/-- Move away from the selected peak as far as the band and the adjacent zero allow. -/
def worstAngle (d : ℕ) (θ₀ h : ℝ) : ℝ :=
  let x := (d : ℝ) * θ₀
  let step := min h ((π / 2 - peakDeviation x) / d)
  if nearestPeak x ≤ x then θ₀ + step else θ₀ - step

private theorem peak_distance (x : ℝ) (k : ℤ) :
    |x - (π / 2 + (k : ℝ) * π)| = π * |x / π - 1 / 2 - (k : ℝ)| := by
  have he : x - (π / 2 + (k : ℝ) * π) = π * (x / π - 1 / 2 - (k : ℝ)) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [he, abs_mul, abs_of_pos Real.pi_pos]

private theorem deviation_le (x : ℝ) (k : ℤ) :
    peakDeviation x ≤ |x - (π / 2 + (k : ℝ) * π)| := by
  unfold peakDeviation nearestPeak
  rw [peak_distance, peak_distance]
  exact mul_le_mul_of_nonneg_left (round_le _ _) Real.pi_pos.le

private theorem deviation_le_half (x : ℝ) : peakDeviation x ≤ π / 2 := by
  unfold peakDeviation nearestPeak
  rw [peak_distance]
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left (abs_sub_round (x / π - 1 / 2)) Real.pi_pos.le

private theorem sin_sq_eq_cos_sq_peak (x : ℝ) (k : ℤ) :
    sin x ^ 2 = cos |x - (π / 2 + (k : ℝ) * π)| ^ 2 := by
  rw [Real.cos_abs]
  have he : 2 * x = 2 * (x - (π / 2 + (k : ℝ) * π)) + π + (k : ℝ) * (2 * π) := by
    ring
  have h := Real.cos_add_int_mul_two_pi (2 * (x - (π / 2 + (k : ℝ) * π)) + π) k
  rw [← he, Real.cos_add_pi, Real.cos_two_mul, Real.cos_two_mul] at h
  linarith [Real.sin_sq_add_cos_sq x]

private theorem cos_sq_strictAnti :
    StrictAntiOn (fun x : ℝ => cos x ^ 2) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  exact (sq_lt_sq₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩)).2
    (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hx.1 hy.2 hxy)

/-- The selected peak is nearest, and the explicit angle attains the universal band bound. -/
theorem attained_band_minimum (d : ℕ) (θ₀ h : ℝ) (hd : 0 < d) (hh : 0 ≤ h) :
    (∀ k : ℤ, peakDeviation ((d : ℝ) * θ₀) ≤
      |(d : ℝ) * θ₀ - (π / 2 + (k : ℝ) * π)|) ∧
    (∀ θ ∈ Icc (θ₀ - h) (θ₀ + h), guarantee d θ₀ h ≤ pointSuccess d θ) ∧
    worstAngle d θ₀ h ∈ Icc (θ₀ - h) (θ₀ + h) ∧
    pointSuccess d (worstAngle d θ₀ h) = guarantee d θ₀ h := by
  let x : ℝ := d * θ₀
  let a := nearestPeak x
  let δ := peakDeviation x
  let t := min h ((π / 2 - δ) / d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ : 0 ≤ δ := abs_nonneg _
  have hhalf : δ ≤ π / 2 := deviation_le_half x
  have ht : 0 ≤ t := le_min hh (div_nonneg (sub_nonneg.mpr hhalf) hdR.le)
  have hth : t ≤ h := min_le_left _ _
  have hcos (y : ℝ) : sin y ^ 2 = cos |y - a| ^ 2 := sin_sq_eq_cos_sq_peak y _
  have hrad : δ + d * t = min (π / 2) (δ + d * h) := by
    by_cases hc : δ + d * h ≤ π / 2
    · have : h ≤ (π / 2 - δ) / d := (le_div_iff₀ hdR).2 (by linarith [hc])
      simp [t, min_eq_left this, min_eq_right hc]
    · have : (π / 2 - δ) / d ≤ h := (div_le_iff₀ hdR).2 (by linarith [not_le.mp hc])
      dsimp only [t]
      rw [min_eq_right this, min_eq_left (not_le.mp hc).le,
        mul_div_cancel₀ _ hdR.ne']
      ring
  refine ⟨deviation_le x, ?_, ?_, ?_⟩
  · intro θ hθ
    change cos (min (π / 2) (δ + d * h)) ^ 2 ≤ sin ((d : ℝ) * θ) ^ 2
    by_cases hc : δ + d * h ≤ π / 2
    · have hmove : |(d : ℝ) * θ - x| ≤ d * h := by
        rw [show (d : ℝ) * θ - x = d * (θ - θ₀) by dsimp [x]; ring,
          abs_mul, abs_of_pos hdR]
        apply mul_le_mul_of_nonneg_left _ hdR.le
        exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hdist : |(d : ℝ) * θ - a| ≤ δ + d * h := by
        calc
          _ ≤ |(d : ℝ) * θ - x| + |x - a| := abs_sub_le _ _ _
          _ ≤ _ := by linarith [hmove, show |x - a| = δ from rfl]
      rw [min_eq_right hc, hcos]
      exact cos_sq_strictAnti.antitoneOn
        ⟨abs_nonneg _, hdist.trans hc⟩ ⟨by positivity, hc⟩ hdist
    · rw [min_eq_left (not_le.mp hc).le, Real.cos_pi_div_two, zero_pow (by decide)]
      exact sq_nonneg _
  · change (if a ≤ x then θ₀ + t else θ₀ - t) ∈ Icc (θ₀ - h) (θ₀ + h)
    split <;> exact ⟨by linarith, by linarith⟩
  · change sin ((d : ℝ) * (if a ≤ x then θ₀ + t else θ₀ - t)) ^ 2 =
        cos (min (π / 2) (δ + d * h)) ^ 2
    rw [hcos, ← hrad]
    congr 2
    have hdt : 0 ≤ (d : ℝ) * t := mul_nonneg hdR.le ht
    split_ifs with ha
    · have hx : 0 ≤ x - a := sub_nonneg.mpr ha
      have he : (d : ℝ) * (θ₀ + t) - a = x - a + d * t := by dsimp [x]; ring
      rw [he, abs_of_nonneg (add_nonneg hx hdt)]
      change x - a + d * t = |x - a| + d * t
      rw [abs_of_nonneg hx]
    · have hx : x - a ≤ 0 := sub_nonpos.mpr (le_of_not_ge ha)
      have he : (d : ℝ) * (θ₀ - t) - a = x - a - d * t := by dsimp [x]; ring
      rw [he, abs_of_nonpos (by linarith)]
      change -(x - a - d * t) = |x - a| + d * t
      rw [abs_of_nonpos hx]
      ring

/-- The center with rational phase in units of a half-turn. -/
def rationalCenter (p q : ℕ) : ℝ := (p : ℝ) * π / (2 * q)

/-- The least absolute residue of `m*p` modulo `q`. -/
def residue (p q m : ℕ) : ℕ := min (m * p % q) (q - m * p % q)

/-- The affine comparison score of the schedule `q - 2*m`. -/
def affineScore (p q : ℕ) (h : ℝ) (m : ℕ) : ℝ :=
  residue p q m - 2 * q * h * m / π

/-- Admissible positive half-width with both endpoints strictly inside the Grover quadrant. -/
def Admissible (θ₀ h : ℝ) : Prop := 0 < h ∧ 0 < θ₀ - h ∧ θ₀ + h < π / 2

/-- A maximizing odd phase multiplier among all fixed schedules. -/
def Optimal (θ₀ h : ℝ) (d : ℕ) : Prop :=
  Odd d ∧ ∀ e : ℕ, Odd e → guarantee e θ₀ h ≤ guarantee d θ₀ h

private theorem round_error_neg (x : ℝ) :
    |-x - (round (-x) : ℝ)| = |x - (round x : ℝ)| := by
  have h₁ := round_le (-x) (-round x)
  have h₂ := round_le x (-round (-x))
  push_cast at h₁ h₂
  rw [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg] at h₁
  rw [show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg] at h₂
  exact le_antisymm h₁ h₂

/-- The rational-center deviation is the least absolute residue in radians. -/
theorem rational_deviation {p q m : ℕ} (hp : Odd p) (hq : 0 < q) (hm : 2 * m ≤ q) :
    peakDeviation (((q - 2 * m : ℕ) : ℝ) * rationalCenter p q) =
      π * residue p q m / q := by
  obtain ⟨k, hk⟩ := hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have he : ((q - 2 * m : ℕ) : ℝ) * rationalCenter p q / π - 1 / 2 =
      (k : ℝ) + -(((m * p : ℕ) : ℝ) / q) := by
    rw [Nat.cast_sub hm]
    unfold rationalCenter
    push_cast
    field_simp
    have hpR : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    rw [hpR]
    ring
  unfold peakDeviation nearestPeak
  rw [peak_distance, he, round_natCast_add]
  simp only [Int.cast_add, Int.cast_natCast]
  rw [show (k : ℝ) + -(((m * p : ℕ) : ℝ) / q) -
      ((k : ℝ) + (round (-(((m * p : ℕ) : ℝ) / q)) : ℝ)) =
      -(((m * p : ℕ) : ℝ) / q) - round (-(((m * p : ℕ) : ℝ) / q)) by ring,
    round_error_neg, abs_sub_round_div_natCast_eq, residue, mul_div_assoc]

private def radius (d : ℕ) (θ₀ h : ℝ) : ℝ :=
  peakDeviation ((d : ℝ) * θ₀) + d * h

private theorem radius_nonneg (d : ℕ) (θ₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ radius d θ₀ h := by
  unfold radius peakDeviation
  positivity

private theorem guarantee_pos_one {θ₀ h : ℝ} (ha : Admissible θ₀ h) :
    0 < guarantee 1 θ₀ h := by
  have hw := (attained_band_minimum 1 θ₀ h Nat.one_pos ha.1.le).2.2
  rw [← hw.2]
  have hlo : 0 < worstAngle 1 θ₀ h := ha.2.1.trans_le hw.1.1
  have hhi : worstAngle 1 θ₀ h < π := hw.1.2.trans_lt (by linarith [ha.2.2, Real.pi_pos])
  simpa [pointSuccess] using pow_pos (Real.sin_pos_of_pos_of_lt_pi hlo hhi) 2

private theorem guarantee_compare {d e : ℕ} {θ₀ h : ℝ} (hh : 0 ≤ h) :
    guarantee e θ₀ h ≤ guarantee d θ₀ h ↔
      min (π / 2) (radius d θ₀ h) ≤ min (π / 2) (radius e θ₀ h) :=
  cos_sq_strictAnti.le_iff_ge
    ⟨le_min (by positivity) (radius_nonneg e θ₀ hh), min_le_left _ _⟩
    ⟨le_min (by positivity) (radius_nonneg d θ₀ hh), min_le_left _ _⟩

private theorem radius_lt_of_guarantee_pos {d : ℕ} {θ₀ h : ℝ}
    (hd : 0 < guarantee d θ₀ h) : radius d θ₀ h < π / 2 := by
  by_contra! hc
  change 0 < cos (min (π / 2) (radius d θ₀ h)) ^ 2 at hd
  simp [min_eq_left hc, Real.cos_pi_div_two] at hd

private theorem long_dominated {p q d : ℕ} {h : ℝ} (hp : Odd p) (hq : 0 < q)
    (ha : Admissible (rationalCenter p q) h) (hd : q < d) :
    guarantee d (rationalCenter p q) h < guarantee q (rationalCenter p q) h ∨
      guarantee d (rationalCenter p q) h < guarantee 1 (rationalCenter p q) h := by
  have hqδ : peakDeviation ((q : ℝ) * rationalCenter p q) = 0 := by
    simpa [residue] using rational_deviation (m := 0) hp hq (by omega)
  have hqr : radius q (rationalCenter p q) h = q * h := by simp [radius, hqδ]
  have hqd : radius q (rationalCenter p q) h < radius d (rationalCenter p q) h := by
    rw [hqr]
    have hqdR : (q : ℝ) < d := by exact_mod_cast hd
    exact (mul_lt_mul_of_pos_right hqdR ha.1).trans_le
      (le_add_of_nonneg_left (abs_nonneg _))
  by_cases hc : (q : ℝ) * h < π / 2
  · left
    apply lt_of_not_ge
    intro hl
    have hcmp := (guarantee_compare ha.1.le).mp hl
    have hqclip : radius q (rationalCenter p q) h < π / 2 := by rwa [hqr]
    rw [min_eq_right hqclip.le] at hcmp
    exact (lt_min hqclip hqd).not_ge hcmp
  · right
    have hclip := (show π / 2 ≤ radius q (rationalCenter p q) h by
      rw [hqr]
      exact le_of_not_gt hc).trans hqd.le
    have hz : guarantee d (rationalCenter p q) h = 0 := by
      change cos (min (π / 2) (radius d (rationalCenter p q) h)) ^ 2 = 0
      simp [min_eq_left hclip, Real.cos_pi_div_two]
    rw [hz]
    exact guarantee_pos_one ha

private theorem odd_schedule {q d : ℕ} (hq : Odd q) (hd : Odd d) (hle : d ≤ q) :
    ∃ m ≤ (q - 1) / 2, d = q - 2 * m := by
  obtain ⟨a, ha⟩ := hq
  obtain ⟨b, hb⟩ := hd
  exact ⟨a - b, by omega, by omega⟩

private theorem odd_shorter {q m : ℕ} (hq : Odd q) (hm : m ≤ (q - 1) / 2) :
    Odd (q - 2 * m) := by
  obtain ⟨a, ha⟩ := hq
  exact ⟨a - m, by omega⟩

private theorem radius_affine {p q m : ℕ} (hp : Odd p) (hq : 0 < q)
    (hm : m ≤ (q - 1) / 2) (h : ℝ) :
    radius (q - 2 * m) (rationalCenter p q) h =
      q * h + (π / q) * affineScore p q h m := by
  have hmq : 2 * m ≤ q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold radius affineScore
  rw [rational_deviation hp hq hmq, Nat.cast_sub hmq]
  push_cast
  field_simp
  ring

/-- The full set of maximizing schedules is the image of the finite affine minimizers. -/
theorem optimal_iff_affine_minimizer {p q d : ℕ} {h : ℝ} (hp : Odd p) (hq : Odd q)
    (ha : Admissible (rationalCenter p q) h) :
    Optimal (rationalCenter p q) h d ↔
      ∃ m ≤ (q - 1) / 2, d = q - 2 * m ∧
        ∀ j ≤ (q - 1) / 2, affineScore p q h m ≤ affineScore p q h j := by
  have hqpos : 0 < q := hq.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hscale := div_pos Real.pi_pos hqR
  have hr (j : ℕ) (hj : j ≤ (q - 1) / 2) := radius_affine hp hqpos hj h
  obtain ⟨i, hi, hie⟩ := odd_schedule hq (by decide : Odd (1 : ℕ)) (by omega : 1 ≤ q)
  constructor
  · rintro ⟨hd, hopt⟩
    have hdq : d ≤ q := by
      by_contra! hlt
      rcases long_dominated hp hqpos ha hlt with hlt | hlt
      · exact hlt.not_ge (hopt q hq)
      · exact hlt.not_ge (hopt 1 (by decide))
    obtain ⟨m, hm, rfl⟩ := odd_schedule hq hd hdq
    refine ⟨m, hm, rfl, fun j hj => ?_⟩
    have hpos := (guarantee_pos_one ha).trans_le (hopt 1 (by decide))
    have hcmp := (guarantee_compare ha.1.le).mp (hopt _ (odd_shorter hq hj))
    rw [min_eq_right (radius_lt_of_guarantee_pos hpos).le] at hcmp
    have hcmp' := hcmp.trans (min_le_right _ _)
    rw [hr m hm, hr j hj] at hcmp'
    exact (mul_le_mul_iff_right₀ hscale).mp (le_of_add_le_add_left hcmp')
  · rintro ⟨m, hm, rfl, hmin⟩
    have hcmp (j : ℕ) (hj : j ≤ (q - 1) / 2) :
        radius (q - 2 * m) (rationalCenter p q) h ≤ radius (q - 2 * j) (rationalCenter p q) h := by
      rw [hr m hm, hr j hj]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hmin j hj) hscale.le) _
    have hshort (j : ℕ) (hj : j ≤ (q - 1) / 2) :
        guarantee (q - 2 * j) (rationalCenter p q) h ≤
          guarantee (q - 2 * m) (rationalCenter p q) h :=
      (guarantee_compare ha.1.le).mpr (min_le_min le_rfl (hcmp j hj))
    refine ⟨odd_shorter hq hm, fun d hd => ?_⟩
    by_cases hdq : d ≤ q
    · obtain ⟨j, hj, rfl⟩ := odd_schedule hq hd hdq
      exact hshort j hj
    · rcases long_dominated hp hqpos ha (lt_of_not_ge hdq) with hlt | hlt
      · exact hlt.le.trans (by simpa using hshort 0 (Nat.zero_le _))
      · exact hlt.le.trans (hie ▸ hshort i hi)

private theorem residue_eq_natAbs {p q m : ℕ} [NeZero q] :
    residue p q m = ((m : ZMod q) * p).valMinAbs.natAbs := by
  rw [← Nat.cast_mul, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
  rfl

private theorem cast_residue_sign {q : ℕ} (a : ZMod q) :
    (a.valMinAbs.natAbs : ZMod q) = a ∨ (a.valMinAbs.natAbs : ZMod q) = -a :=
  by
    have h := a.valMinAbs.natAbs_eq
    rcases h with h | h
    · left
      simpa using (congrArg (fun j : ℤ => (j : ZMod q)) h).symm
    · right
      simpa using congrArg (fun j : ℤ => -(j : ZMod q)) h.symm

private theorem residue_is_one_iff {p q m : ℕ} [NeZero q] (hq : 3 ≤ q) :
    residue p q m = 1 ↔
      (m : ZMod q) * p = 1 ∨ (m : ZMod q) * p = -1 := by
  rw [residue_eq_natAbs, ← show (1 : ZMod q).valMinAbs.natAbs = 1 by
    rw [← Nat.cast_one, ZMod.valMinAbs_natCast_of_le_half (by omega : 1 ≤ q / 2)]
    rfl]
  exact ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs

private theorem residue_of_small {q a : ℕ} (ha : a ≤ q / 2) :
    (a : ZMod q).valMinAbs.natAbs = a := by rw [ZMod.valMinAbs_natCast_of_le_half ha]; rfl

private theorem residue_inverse {p q : ℕ} (hq : Odd q) (hthree : 3 ≤ q)
    (hc : Nat.Coprime p q) :
    ∃! b : ℕ, (1 ≤ b ∧ b ≤ (q - 1) / 2) ∧
      ((b : ZMod q) * p = 1 ∨ (b : ZMod q) * p = -1) := by
  let : NeZero q := ⟨by omega⟩
  let a := (p : ZMod q)⁻¹
  have hap : a * (p : ZMod q) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one p hc
  have hal (x : ZMod q) : x * (p : ZMod q) * a = x := by
    rw [mul_assoc, mul_comm (p : ZMod q) a, hap, mul_one]
  have hhalf : q / 2 = (q - 1) / 2 := by obtain ⟨k, hk⟩ := hq; omega
  refine ⟨a.valMinAbs.natAbs, ⟨⟨?_, hhalf ▸ ZMod.natAbs_valMinAbs_le a⟩, ?_⟩, ?_⟩
  · by_contra! hz
    have hz' : a.valMinAbs = 0 := Int.natAbs_eq_zero.mp (by omega)
    rw [ZMod.valMinAbs_eq_zero] at hz'
    have hone : (1 : ZMod q) ≠ 0 := by
      intro he
      have hz := (ZMod.natCast_eq_natCast_iff' 1 0 q).mp (by simpa using he)
      rw [Nat.mod_eq_of_lt (by omega : 1 < q), Nat.zero_mod] at hz
      omega
    rw [hz', zero_mul] at hap
    exact hone hap.symm
  · rcases cast_residue_sign a with hh | hh
    · exact Or.inl (by rw [hh, hap])
    · exact Or.inr (by rw [hh, neg_mul, hap])
  · rintro b ⟨⟨_, hb⟩, hs⟩
    have hbsmall : b ≤ q / 2 := hhalf ▸ hb
    rw [← residue_of_small hbsmall, ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs]
    have he := hal (b : ZMod q)
    rcases hs with hs | hs
    · exact Or.inl (by rw [hs, one_mul] at he; exact he.symm)
    · exact Or.inr (by rw [hs, neg_mul, one_mul] at he; exact he.symm)

private theorem residue_mul_bound {p q b m : ℕ} [NeZero q]
    (hb : 0 < b) (hm : m ≤ q / 2)
    (hs : (b : ZMod q) * p = 1 ∨ (b : ZMod q) * p = -1) :
    m ≤ b * residue p q m ∧ (m = b * residue p q m ↔ b ∣ m) := by
  have hsign : (b : ZMod q) * (residue p q m : ZMod q) = (m : ZMod q) ∨
      (b : ZMod q) * (residue p q m : ZMod q) = -(m : ZMod q) := by
    rw [residue_eq_natAbs]
    rcases cast_residue_sign ((m : ZMod q) * (p : ZMod q)) with hr | hr <;>
      rcases hs with hs | hs <;> rw [hr]
    · left
      linear_combination (m : ZMod q) * hs
    · right
      linear_combination (m : ZMod q) * hs
    · right
      linear_combination -(m : ZMod q) * hs
    · left
      linear_combination -(m : ZMod q) * hs
  have hmr : ((b * residue p q m : ℕ) : ZMod q).valMinAbs.natAbs = m := by
    calc
      _ = (m : ZMod q).valMinAbs.natAbs :=
        ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mpr (by simpa only [Nat.cast_mul] using hsign)
      _ = m := residue_of_small hm
  refine ⟨?_, ⟨fun he => ⟨_, he⟩, ?_⟩⟩
  · have h := ZMod.natAbs_min_of_le_div_two q
      ((b * residue p q m : ℕ) : ZMod q).valMinAbs (b * residue p q m : ℕ)
      (by simp) (ZMod.natAbs_valMinAbs_le _)
    rw [hmr] at h
    simpa only [Int.natAbs_natCast] using h
  · rintro ⟨j, rfl⟩
    have hj : j ≤ q / 2 := (Nat.le_mul_of_pos_left j hb).trans hm
    have hjr : residue p q (b * j) = j := by
      rw [residue_eq_natAbs]
      refine Eq.trans (ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mpr ?_) (residue_of_small hj)
      push_cast
      rcases hs with hs | hs
      · left
        linear_combination (j : ZMod q) * hs
      · right
        linear_combination (j : ZMod q) * hs
    rw [hjr]

/-- The critical half-width for the nominally exact schedule. -/
def criticalWidth (q b : ℕ) : ℝ := π / (2 * q * b)

private theorem score_zero (p q : ℕ) (h : ℝ) : affineScore p q h 0 = 0 := by
  simp [affineScore, residue]

private theorem score_at_critical {p q b m : ℕ} (hq : 0 < q) (hb : 0 < b) :
    (b : ℝ) * affineScore p q (criticalWidth q b) m = b * residue p q m - m := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  unfold affineScore criticalWidth
  field_simp

private theorem score_strictAnti {p q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    StrictAnti (fun h => affineScore p q h m) := by
  intro h₁ h₂ hh
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  dsimp [affineScore]
  exact sub_lt_sub_left (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hh (by positivity : 0 < 2 * (q : ℝ))) hmR)
    Real.pi_pos) _

private theorem fraction_bound {p q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (∀ k : ℤ, (residue p q m : ℝ) / (q * m) ≤ |(p : ℝ) / q - (k : ℝ) / m|) ∧
      |(p : ℝ) / q - (round ((m * p : ℕ) / (q : ℝ)) : ℝ) / m| =
        (residue p q m : ℝ) / (q * m) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hf (k : ℤ) : |(p : ℝ) / q - (k : ℝ) / m| =
      |((m * p : ℕ) : ℝ) / q - k| / m := by
    have he : (p : ℝ) / q - (k : ℝ) / m = (((m * p : ℕ) : ℝ) / q - k) / m := by
      push_cast
      field_simp
    rw [he, abs_div, abs_of_pos hmR]
  have hr : |((m * p : ℕ) : ℝ) / q - round ((m * p : ℕ) / (q : ℝ))| / m =
      (residue p q m : ℝ) / (q * m) := by
    rw [abs_sub_round_div_natCast_eq, div_div]
    rfl
  exact ⟨fun k => by rw [hf, ← hr]; exact div_le_div_of_nonneg_right (round_le _ _) hmR.le,
    (hf _).trans hr⟩

/-- The signed modular inverse is unique in the shorter-schedule range. Its
least-residue inequality determines the best absolute fraction error. -/
theorem critical_denominator {p q : ℕ} (hq : Odd q) (hthree : 3 ≤ q)
    (hc : Nat.Coprime p q) :
    ∃! b : ℕ, (1 ≤ b ∧ b ≤ (q - 1) / 2) ∧
      ((b : ZMod q) * p = 1 ∨ (b : ZMod q) * p = -1) ∧
      (∀ m, m ≤ (q - 1) / 2 → m ≤ b * residue p q m ∧
        (m = b * residue p q m ↔ b ∣ m)) ∧
      (∀ m, 1 ≤ m → m ≤ (q - 1) / 2 → ∀ k : ℤ,
        criticalWidth q b ≤ (π / 2) * |(p : ℝ) / q - (k : ℝ) / m|) ∧
      ∃ k : ℤ, criticalWidth q b = (π / 2) * |(p : ℝ) / q - (k : ℝ) / b| := by
  have hqpos : 0 < q := hq.pos
  let : NeZero q := ⟨hqpos.ne'⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  obtain ⟨b, ⟨⟨hb, hbM⟩, hs⟩, hu⟩ := residue_inverse hq hthree hc
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmul (m : ℕ) (hm : m ≤ (q - 1) / 2) :=
    residue_mul_bound (m := m) (by omega : 0 < b) (by omega : m ≤ q / 2) hs
  refine ⟨b, ⟨⟨hb, hbM⟩, hs, hmul, ?_, ?_⟩, ?_⟩
  · intro m hm hmM k
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hineq : (m : ℝ) ≤ b * residue p q m := by exact_mod_cast (hmul m hmM).1
    have hdiv : 1 / ((q : ℝ) * b) ≤ (residue p q m : ℝ) / (q * m) := by
      apply (div_le_div_iff₀ (mul_pos hqR hbR) (mul_pos hqR hmR)).2
      nlinarith [mul_le_mul_of_nonneg_left hineq hqR.le]
    calc
      criticalWidth q b = π / 2 * (1 / ((q : ℝ) * b)) := by
        unfold criticalWidth
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hdiv.trans ((fraction_bound (p := p) hqpos (by omega : 0 < m)).1 k)) (by positivity)
  · refine ⟨round ((b * p : ℕ) / (q : ℝ)), ?_⟩
    rw [(fraction_bound (p := p) hqpos (by omega : 0 < b)).2,
      (residue_is_one_iff hthree).2 hs, Nat.cast_one]
    unfold criticalWidth
    ring
  · intro c hc'
    exact hu c ⟨hc'.1, hc'.2.1⟩

private theorem score_critical_nonneg {p q b m : ℕ} [NeZero q] (hb : 0 < b)
    (hm : m ≤ q / 2) (hs : (b : ZMod q) * p = 1 ∨ (b : ZMod q) * p = -1) :
    0 ≤ affineScore p q (criticalWidth q b) m ∧
      (affineScore p q (criticalWidth q b) m = 0 ↔ b ∣ m) := by
  have h := score_at_critical (p := p) (m := m) (NeZero.pos q) hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨hle, he⟩ := residue_mul_bound hb hm hs
  have hleR : (m : ℝ) ≤ b * residue p q m := by exact_mod_cast hle
  refine ⟨nonneg_of_mul_nonneg_right (by linarith) hbR, ?_⟩
  rw [← he]
  constructor
  · intro hz
    rw [hz, mul_zero] at h
    exact_mod_cast (show (m : ℝ) = b * residue p q m by linarith)
  · intro hz
    have hzR : (m : ℝ) = b * residue p q m := by exact_mod_cast hz
    rw [← hzR, sub_self, mul_eq_zero] at h
    exact h.resolve_left hbR.ne'

/-- Below the critical width only the nominal multiplier wins. At equality all
and only the listed multiples tie. Above it the nominal multiplier loses. -/
theorem critical_schedule {p q b : ℕ} {h : ℝ} (hp : Odd p) (hq : Odd q)
    (hb : 1 ≤ b) (hbM : b ≤ (q - 1) / 2)
    (hs : (b : ZMod q) * p = 1 ∨ (b : ZMod q) * p = -1)
    (ha : Admissible (rationalCenter p q) h) :
    (h < criticalWidth q b → ∀ d, Optimal (rationalCenter p q) h d ↔ d = q) ∧
    (h = criticalWidth q b → ∀ d, Optimal (rationalCenter p q) h d ↔
      ∃ j ≤ ((q - 1) / 2) / b, d = q - 2 * (j * b)) ∧
    (criticalWidth q b < h → ¬Optimal (rationalCenter p q) h q) := by
  let : NeZero q := ⟨hq.pos.ne'⟩
  have hbpos : 0 < b := by omega
  have hscore (m : ℕ) (hm : m ≤ (q - 1) / 2) :=
    score_critical_nonneg hbpos (by omega : m ≤ q / 2) hs
  have hopt := fun d => optimal_iff_affine_minimizer (d := d) hp hq ha
  refine ⟨?_, ?_, ?_⟩
  · intro hh d
    have hpos (m : ℕ) (hm : m ≤ (q - 1) / 2) (hmpos : 0 < m) :
        0 < affineScore p q h m :=
      (hscore m hm).1.trans_lt (score_strictAnti hq.pos hmpos hh)
    rw [hopt]
    constructor
    · rintro ⟨m, hm, rfl, hmin⟩
      have hle := hmin 0 (Nat.zero_le _)
      rw [score_zero] at hle
      have : m = 0 := by
        by_contra! hne
        exact (hpos m hm (Nat.pos_of_ne_zero hne)).not_ge hle
      simp [this]
    · rintro rfl
      refine ⟨0, Nat.zero_le _, by simp, fun j hj => ?_⟩
      rw [score_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [score_zero]
      · exact (hpos j hj hjpos).le
  · intro hh d
    subst h
    rw [hopt]
    constructor
    · rintro ⟨m, hm, rfl, hmin⟩
      have hle := hmin 0 (Nat.zero_le _)
      rw [score_zero] at hle
      obtain ⟨j, he⟩ := (hscore m hm).2.mp (le_antisymm hle (hscore m hm).1)
      rw [mul_comm] at he
      exact ⟨j, (Nat.le_div_iff_mul_le hbpos).2 (he ▸ hm), by rw [he]⟩
    · rintro ⟨j, hj, rfl⟩
      have hm := (Nat.le_div_iff_mul_le hbpos).1 hj
      refine ⟨j * b, hm, rfl, fun k hk => ?_⟩
      rw [(hscore _ hm).2.mpr (dvd_mul_left b j)]
      exact (hscore k hk).1
  · intro hh hwin
    obtain ⟨m, hm, he, hmin⟩ := (hopt q).mp hwin
    have hmzero : m = 0 := by omega
    subst m
    have hle := hmin b hbM
    rw [score_zero] at hle
    have hz := (hscore b hbM).2.mpr (dvd_refl b)
    exact ((score_strictAnti hq.pos hbpos hh).trans_eq hz).not_ge hle

end D5.S3.Quantum.Dynamics.GroverBandMinimax
