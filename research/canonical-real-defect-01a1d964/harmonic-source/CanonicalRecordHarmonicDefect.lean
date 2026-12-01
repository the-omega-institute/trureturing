/-
Standalone RH/Robin source candidate. The deterministic cutoff and first-layer
localization use the preserved all-real candidate of 2026-11-13. Higher-layer
response uses the public cutoff API and the literal higher coordinates.
-/
import D5.S3.Arith.Robin.PriceRecord.ActualBalancedCutoff
import D5.S3.Arith.Robin.PriceRecord.CompleteHigherInventoryDuality
import D5.S3.Arith.Robin.PriceRecord.HigherLayerClampedCutoff
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.CanonicalRecordHarmonicDefect

open Finset Real
open D5.S3.Arith.GoldenResourceOptimalInteger
open D5.S3.Arith.GoldenResource.FirstLayerMarginalAntitone
open D5.S3.Arith.GoldenResource.ActualReserve.HarmonicReference
open D5.S3.Arith.GoldenResource.ActualReserve.ActualReservePrimeMask
open D5.S3.Arith.Robin.ActualTwoPriceDefect
open D5.S3.Arith.Robin.PriceRecord.ActualBalancedCutoff
open D5.S3.Arith.Robin.PriceRecord.ActualRecordHigherLayerResidual
open D5.S3.Arith.Robin.PriceRecord.CompleteHigherInventoryDuality
open D5.S3.Arith.Robin.PriceRecord.HigherLayerLogSlope
open D5.S3.Arith.Robin.PriceRecord.HigherLayerClampedCutoff

/-- At ordered positive prices, the mass difference sums the extra strict coordinates. -/
theorem canonical_higher_mass_sub_eq_sum_sdiff {η ζ : ℝ}
    (hη : 0 < η) (hζ : 0 < ζ) (hle : η ≤ ζ) :
    higherMass (strictInteger η) - higherMass (strictInteger ζ) =
      ∑ c ∈ coordinates (strictInteger η) \ coordinates (strictInteger ζ), log (c.1 : ℝ) := by
  classical
  rw [higherMass_eq_coordinate_sum, higherMass_eq_coordinate_sum]
  exact (Finset.sum_sdiff_eq_sub
    (f := fun c : ℕ × ℕ => log (c.1 : ℝ)) (canonical_coordinates_antitone hη hζ hle)).symm

private theorem mass_sub_nonneg_of_le_of_le {a b c d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    0 ≤ higherMass (strictInteger b) - higherMass (strictInteger c) ∧
    higherMass (strictInteger b) - higherMass (strictInteger c) ≤
      higherMass (strictInteger a) - higherMass (strictInteger d) := by
  classical
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  rw [canonical_higher_mass_sub_eq_sum_sdiff hb hc hbc,
    canonical_higher_mass_sub_eq_sum_sdiff ha hd (hab.trans (hbc.trans hcd))]
  constructor
  · exact sum_nonneg fun z hz => (mem_coordinates.mp (mem_sdiff.mp hz).1).1.log_pos.le
  · apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨hzb, hzc⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨canonical_coordinates_antitone ha hb hab hzb,
        fun hzd => hzc (canonical_coordinates_antitone hc hd hcd hzd)⟩
    · intro z hz _
      exact (mem_coordinates.mp (mem_sdiff.mp hz).1).1.log_pos.le

/-- A half-open interval of width at most one has at most one natural point. -/
private theorem nat_eq_of_mem_half_open {a b : ℝ} {p q : ℕ} (hwidth : b - a ≤ 1)
    (hp : a ≤ (p : ℝ) ∧ (p : ℝ) < b) (hq : a ≤ (q : ℝ) ∧ (q : ℝ) < b) : p = q := by
  have hgap (m n : ℕ) (hm : a ≤ (m : ℝ)) (hn : (n : ℝ) < b) : ¬ m < n := by
    intro hmn
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
    linarith only [hm, hn, hwidth, hcast]
  exact le_antisymm (le_of_not_gt (hgap q p hq.1 hp.2)) (le_of_not_gt (hgap p q hp.1 hq.2))

private theorem harmonic_weight_sum_bound {L : ℝ} (hL : 1 ≤ L) :
    (∑ j ∈ Icc 1 ⌊6 * L⌋₊, (log 2 + L / (j : ℝ))) ≤
      L * (6 * log 2 + 1 + log (6 * L)) := by
  let n := ⌊6 * L⌋₊
  have h6 : 1 ≤ 6 * L := by linarith
  have hn : (n : ℝ) ≤ 6 * L := Nat.floor_le (by linarith)
  have hH : (∑ j ∈ Icc 1 n, (j : ℝ)⁻¹) ≤ 1 + log (6 * L) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_floor_le_one_add_log (6 * L) h6
  change (∑ j ∈ Icc 1 n, (log 2 + L / (j : ℝ))) ≤ _
  calc
    _ = (n : ℝ) * log 2 + L * (∑ j ∈ Icc 1 n, (j : ℝ)⁻¹) := by
      simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ (6 * L) * log 2 + L * (1 + log (6 * L)) :=
      add_le_add (mul_le_mul_of_nonneg_right hn (log_nonneg (by norm_num)))
        (mul_le_mul_of_nonneg_left hH (by linarith))
    _ = _ := by ring

/-- The strict higher inventory in the relative price bracket has at most
one prime in each active layer, including at the endpoint X = 729. -/
theorem harmonic_higher_mass_response {X : ℝ} (hX : max (exp 4) 729 ≤ X) :
    let q := referencePrice X
    let ηm := (1 - 3 / X) * q
    let ηp := (1 + 3 / X) * q
    0 ≤ higherMass (strictInteger ηm) - higherMass (strictInteger ηp) ∧
    higherMass (strictInteger ηm) - higherMass (strictInteger ηp) ≤
      log X * (6 * log 2 + 1 + log (6 * log X)) := by
  classical
  have hX4 := (le_max_left (exp 4) (729 : ℝ)).trans hX
  have hX729 := (le_max_right (exp 4) (729 : ℝ)).trans hX
  have hX2 : exp 2 ≤ X := (exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 4)).trans hX4
  have hX0 : 0 < X := by linarith
  have hL4 : 4 ≤ log X := (le_log_iff_exp_le hX0).mpr hX4
  let s : ℝ := 3 / X
  let q := referencePrice X
  let ηm := (1 - s) * q
  let ηp := (1 + s) * q
  change (0 ≤ higherMass (strictInteger ηm) - higherMass (strictInteger ηp)) ∧
    higherMass (strictInteger ηm) - higherMass (strictInteger ηp) ≤
      log X * (6 * log 2 + 1 + log (6 * log X))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ≤ 1 / 2 := (div_le_iff₀ hX0).mpr (by linarith)
  have hq : 0 < q := reference_price_pos (by linarith)
  have hηm : 0 < ηm := mul_pos (by linarith) hq
  have hηp : 0 < ηp := mul_pos (by linarith) hq
  have hmp : ηm ≤ ηp := mul_le_mul_of_nonneg_right (by linarith) hq.le
  have hηm' : ηm = (1 - s) / (X * log X) := by
    dsimp [ηm, q, referencePrice]
    ring
  let C := coordinates (strictInteger ηm) \ coordinates (strictInteger ηp)
  let J := C.image Prod.snd
  let a := fun j => cutoff j ηp
  let b := fun j => cutoff j ηm
  have hC {p j : ℕ} (hc : (p, j) ∈ C) :
      p.Prime ∧ 2 ≤ j ∧ a j ≤ (p : ℝ) ∧ (p : ℝ) < b j := by
    obtain ⟨hcm, hcp⟩ := mem_sdiff.mp hc
    obtain ⟨hp, hj, hgm⟩ := (canonical_mem hηm).mp hcm
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hbm : ηm < beta j (p : ℝ) := by rwa [beta_nat hp (by omega)]
    have hbp : ¬ ηp < beta j (p : ℝ) := by
      rw [beta_nat hp (by omega)]
      exact fun h => hcp ((canonical_mem hηp).mpr ⟨hp, hj, h⟩)
    exact ⟨hp, hj, le_of_not_gt (fun h => hbp ((cutoff_occupancy hj hηp hp2).mpr h)),
      (cutoff_occupancy hj hηm hp2).mp hbm⟩
  have hroot {j : ℕ} (hj : j ∈ J) :
      2 ≤ j ∧ b j ≤ 2 * X ^ (1 / (j : ℝ)) ∧ (j : ℝ) < 6 * log X := by
    obtain ⟨⟨p, k⟩, hc, rfl⟩ := mem_image.mp hj
    obtain ⟨hp, hk, _, hpb⟩ := hC hc
    have hactive : 2 < b k :=
      (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p).trans_lt hpb
    dsimp [b] at hactive
    rw [hηm'] at hactive
    obtain ⟨hroot₁, hroot₂, hkL⟩ := active_root_bounds hX2 hs hs2 hk hactive
    exact ⟨hk, by simpa only [b, hηm'] using hroot₁.trans hroot₂, hkL⟩
  have hsqrt : 27 ≤ sqrt X := (le_sqrt (by norm_num) hX0.le).mpr (by
    norm_num
    exact hX729)
  have hwidth {j : ℕ} (hj : j ∈ J) : b j - a j ≤ 1 := by
    obtain ⟨hj2, hb, _⟩ := hroot hj
    have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have hj0 : (0 : ℝ) < j := by linarith
    have he : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hjr
    have hr := rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith) he
    rw [← sqrt_eq_rpow] at hr
    have hb' : b j ≤ 2 * sqrt X := hb.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
    have hpow : sqrt X ^ 2 = X := sq_sqrt hX0.le
    calc
      b j - a j ≤ 9 * s * b j / (j : ℝ) := cutoff_movement hj2 hq hs hs2
      _ ≤ 9 * s * (2 * sqrt X) / 2 := by
        apply (div_le_div_iff₀ hj0 (by norm_num)).mpr
        have hmul := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 9 * s by positivity)
        have hscale := mul_le_mul_of_nonneg_left hjr (show 0 ≤ 9 * s * (2 * sqrt X) by positivity)
        linarith only [mul_le_mul_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2), hscale]
      _ ≤ 1 := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        dsimp [s]
        have hh : 27 * sqrt X ≤ X := by
          calc
            27 * sqrt X ≤ sqrt X * sqrt X :=
              mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg X)
            _ = X := by simpa only [pow_two] using hpow
        have ht := (div_le_one hX0).mpr hh
        have hid : 9 * (3 / X) * (2 * sqrt X) = 2 * ((27 * sqrt X) / X) := by ring
        rw [hid]
        linarith only [ht]
  have hinj (c : ℕ × ℕ) (hc : c ∈ C) (d : ℕ × ℕ) (hd : d ∈ C)
      (h : c.2 = d.2) : c = d := by
    rcases c with ⟨p, j⟩
    rcases d with ⟨p', j'⟩
    dsimp at h
    subst j'
    have hj : j ∈ J := mem_image_of_mem Prod.snd hc
    have heq := nat_eq_of_mem_half_open (hwidth hj) (hC hc).2.2 (hC hd).2.2
    rw [heq]
  let weight := fun j : ℕ => log 2 + log X / (j : ℝ)
  have hweight (j : ℕ) : 0 ≤ weight j :=
    add_nonneg (log_nonneg (by norm_num)) (div_nonneg (by linarith) (Nat.cast_nonneg j))
  have hpoint (c : ℕ × ℕ) (hc : c ∈ C) : log (c.1 : ℝ) ≤ weight c.2 := by
    obtain ⟨hp, _, _, hpb⟩ := hC (p := c.1) (j := c.2) hc
    have hj : c.2 ∈ J := mem_image_of_mem Prod.snd hc
    calc
      log (c.1 : ℝ) ≤ log (2 * X ^ (1 / (c.2 : ℝ))) :=
        log_le_log (by exact_mod_cast hp.pos) (hpb.le.trans (hroot hj).2.1)
      _ = weight c.2 := by
        rw [log_mul (by norm_num) (rpow_pos_of_pos hX0 _).ne', log_rpow hX0]
        dsimp [weight]
        ring
  have hJ : J ⊆ Icc 1 ⌊6 * log X⌋₊ := by
    intro j hj
    obtain ⟨hj2, _, hjL⟩ := hroot hj
    exact mem_Icc.mpr ⟨by omega, Nat.le_floor hjL.le⟩
  rw [canonical_higher_mass_sub_eq_sum_sdiff hηm hηp hmp]
  change (0 ≤ ∑ c ∈ C, log (c.1 : ℝ)) ∧
    (∑ c ∈ C, log (c.1 : ℝ)) ≤ _
  constructor
  · exact sum_nonneg fun c hc => (hC (p := c.1) (j := c.2) hc).1.log_pos.le
  · calc
      _ ≤ ∑ c ∈ C, weight c.2 := sum_le_sum hpoint
      _ = ∑ j ∈ J, weight j := (sum_image hinj).symm
      _ ≤ ∑ j ∈ Icc 1 ⌊6 * log X⌋₊, weight j :=
        sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => hweight j)
      _ ≤ _ := harmonic_weight_sum_bound (by linarith)

private theorem threshold_bounds {X : ℝ} (hX : exp 4 ≤ X) :
    16 < X ∧ 4 ≤ log X := by
  have he1 : 2 < exp 1 := by
    have hh := add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have he2 : exp (2 : ℝ) = exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    ring
  have he2lo : 4 < exp 2 := by
    rw [he2]
    nlinarith [sq_nonneg (exp 1 - 2)]
  have he4 : exp (4 : ℝ) = exp 2 ^ 2 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, exp_add]
    ring
  have he4lo : 16 < exp 4 := by
    rw [he4]
    nlinarith [sq_nonneg (exp 2 - 4)]
  have hX0 : 0 < X := (exp_pos 4).trans_le hX
  exact ⟨he4lo.trans_le hX, (le_log_iff_exp_le hX0).mpr hX⟩

private theorem successor_log_bounds {X : ℝ} (hX : 0 < X) :
    log (1 + 1 / X) < 1 / X ∧
    log (X + 1) ≤ log X + 1 / X ∧
    1 / (X + 3 / 2) ≤ log (1 + 1 / (X + 1)) := by
  have hinv : 0 < 1 / X := one_div_pos.mpr hX
  have hloghi : log (1 + 1 / X) < 1 / X := by
    have hh := log_lt_sub_one_of_pos (show 0 < 1 + 1 / X by positivity)
      (show 1 + 1 / X ≠ 1 by linarith)
    linarith only [hh]
  refine ⟨hloghi, ?_, ?_⟩
  · have hmul : X * (1 + 1 / X) = X + 1 := by
      field_simp [hX.ne']
    rw [← hmul, log_mul hX.ne' (by positivity : 1 + 1 / X ≠ 0)]
    linarith only [hloghi]
  · have hN : 0 < X + 1 := by linarith
    have hid : 2 * (1 / (X + 1)) / (1 / (X + 1) + 2) = 1 / (X + 3 / 2) := by
      field_simp [hN.ne', (show 1 / (X + 1) + 2 ≠ 0 by positivity),
        (show X + 3 / 2 ≠ 0 by linarith)]
      ring
    rw [← hid]
    exact (lt_log_one_add_of_pos (one_div_pos.mpr hN)).le

/-- The deterministic strict optimizer price lies between the lower price and the reference. -/
theorem deterministic_cutoff_bracket {X : ℝ} (hX : exp 4 ≤ X) :
    0 < firstLayerPrice (X + 1) ∧
    (1 - 3 / X) * referencePrice X ≤ firstLayerPrice (X + 1) ∧
    firstLayerPrice (X + 1) < referencePrice X := by
  obtain ⟨hX16, hL4⟩ := threshold_bounds hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hL0 : 0 < log X := by linarith
  have hLN0 : 0 < log (X + 1) := log_pos (by linarith)
  have hpos : 0 < firstLayerPrice (X + 1) :=
    div_pos (log_pos (by
      have hinv : 0 < 1 / (X + 1) := by positivity
      linarith)) hLN0
  obtain ⟨hloghi, hlogN, hnum'⟩ := successor_log_bounds hX0
  have hnum : 1 / (X + 2) ≤ log (1 + 1 / (X + 1)) :=
    (one_div_le_one_div_of_le (by linarith : 0 < X + 3 / 2)
      (by linarith : X + 3 / 2 ≤ X + 2)).trans hnum'
  let a := (1 - 3 / X) * referencePrice X
  have h3 : 3 / X < 1 := (div_lt_one hX0).mpr (by linarith)
  have ha : 0 ≤ a := by
    exact mul_nonneg (by linarith : 0 ≤ 1 - 3 / X) (reference_price_pos hX1).le
  have hproduct : a * (log X + 1 / X) ≤ 1 / (X + 2) := by
    apply (le_div_iff₀ (by linarith : 0 < X + 2)).mpr
    have hid : a * (log X + 1 / X) * (X + 2) =
        ((X - 3) * (X + 2) * (X * log X + 1)) / (X ^ 3 * log X) := by
      dsimp [a, referencePrice]
      field_simp [hX0.ne', hL0.ne']
    rw [hid]
    apply (div_le_one (by positivity : 0 < X ^ 3 * log X)).mpr
    nlinarith [mul_nonneg (sq_nonneg X) (show 0 ≤ log X - 1 by linarith),
      mul_nonneg hX0.le hL0.le]
  have hlower : a ≤ firstLayerPrice (X + 1) := by
    apply (le_div_iff₀ hLN0).mpr
    exact (mul_le_mul_of_nonneg_left hlogN ha).trans (hproduct.trans hnum)
  have hprice : firstLayerPrice X < referencePrice X := by
    change log (1 + 1 / X) / log X < 1 / (X * log X)
    rw [← div_div]
    exact div_lt_div_of_pos_right hloghi hL0
  exact ⟨hpos, hlower,
    (firstLayerPrice_strictAnti hX1 (by linarith : 1 < X + 1)
      (by linarith : X < X + 1)).trans hprice⟩

/- Strict support at every real reference; p = X+1 is excluded literally. -/
private theorem deterministic_first_count {X : ℝ} (hX : exp 4 ≤ X)
    {p : ℕ} (hp : p.Prime) :
    1 ≤ (strictInteger (firstLayerPrice (X + 1))).factorization p ↔
      (p : ℝ) < X + 1 := by
  have hX16 := (threshold_bounds hX).1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hN1 : 1 < X + 1 := by linarith
  rw [strict_layer_iff (deterministic_cutoff_bracket hX).1 hp (by norm_num),
    golden_layer_marginal_one_eq_log_one_add_inv hp]
  change firstLayerPrice (X + 1) < firstLayerPrice (p : ℝ) ↔ (p : ℝ) < X + 1
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge (firstLayerPrice_strictAnti.antitoneOn hN1 hp1
      (le_of_not_gt hn))) h
  · exact firstLayerPrice_strictAnti hp1 hN1

private theorem one_sided_complete_loss {X mu : ℝ} (hX : 1 < X)
    (hmu : 0 < mu) (hmuq : mu ≤ referencePrice X) :
    let m := strictInteger mu
    0 ≤ actualDefect X m - completeFirstLayerLoss X m ∧
      actualDefect X m - completeFirstLayerLoss X m ≤
        (referencePrice X - mu) *
          (higherMass m - higherMass (strictInteger (referencePrice X))) := by
  classical
  let m := strictInteger mu
  let A := coordinates m
  let B := coordinates (strictInteger (referencePrice X))
  let q := referencePrice X
  let f := fun c : ℕ × ℕ =>
    max (coordinateGain c - q * coordinateWeight c) 0 -
      (coordinateGain c - q * coordinateWeight c)
  have hq : 0 < q := reference_price_pos hX
  have hBA : B ⊆ A := canonical_coordinates_antitone hmu hq hmuq
  have hprime (c : ℕ × ℕ) (hc : c ∈ A) : c.1.Prime ∧ 2 ≤ c.2 :=
    ⟨((canonical_mem hmu).mp hc).1, ((canonical_mem hmu).mp hc).2.1⟩
  have hU : B ∪ A ⊆ A := by
    intro c hc
    exact (mem_union.mp hc).elim (fun h => hBA h) id
  have hid := literal_loss_identity hX (strictInteger_pos hmu) A hprime hU
  have hsum : actualDefect X m - completeFirstLayerLoss X m = ∑ c ∈ A, f c := by
    rw [hid]
    change (∑ c ∈ A, max (coordinateGain c - q * coordinateWeight c) 0) -
      (∑ c ∈ A, coordinateGain c) + q * higherMass m = _
    rw [higherMass_eq_coordinate_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    dsimp [f, coordinateWeight]
    ring
  have hzero (c : ℕ × ℕ) (hc : c ∈ B) : f c = 0 := by
    obtain ⟨hp, _, hg⟩ := (canonical_mem hq).mp hc
    have hh : 0 < coordinateGain c - q * coordinateWeight c :=
      (positive_coordinate hp).mpr hg
    dsimp [f]
    rw [max_eq_left hh.le, sub_self]
  have hsdiff : (∑ c ∈ A, f c) = ∑ c ∈ A \ B, f c := by
    symm
    apply sum_subset sdiff_subset
    intro c hc hnot
    apply hzero
    by_contra hcB
    exact hnot (mem_sdiff.mpr ⟨hc, hcB⟩)
  have hpoint (c : ℕ × ℕ) (hc : c ∈ A \ B) :
      f c ≤ (q - mu) * coordinateWeight c := by
    obtain ⟨hcA, hcB⟩ := mem_sdiff.mp hc
    obtain ⟨hp, hj, hgm⟩ := (canonical_mem hmu).mp hcA
    have hgq : goldenLayerMarginal c.1 c.2 ≤ q := by
      apply le_of_not_gt
      intro hh
      exact hcB ((canonical_mem hq).mpr ⟨hp, hj, hh⟩)
    have hz : coordinateGain c - q * coordinateWeight c ≤ 0 := by
      dsimp [coordinateGain, coordinateWeight]
      nlinarith [mul_nonneg hp.log_pos.le (sub_nonneg.mpr hgq)]
    dsimp [f]
    rw [max_eq_right hz]
    dsimp [coordinateGain, coordinateWeight]
    nlinarith [mul_le_mul_of_nonneg_right hgm.le hp.log_pos.le]
  constructor
  · rw [hsum]
    exact sum_nonneg (fun c _ => sub_nonneg.mpr (le_max_left _ _))
  · rw [hsum, hsdiff, canonical_higher_mass_sub_eq_sum_sdiff hmu hq hmuq, mul_sum]
    exact sum_le_sum hpoint

private theorem unoccupied_first_loss_zero {X : ℝ} (hX : exp 4 ≤ X)
    {p : ℕ} (hp : p.Prime)
    (hv : ¬ 1 ≤ (strictInteger (firstLayerPrice (X + 1))).factorization p) :
    layerLoss X (strictInteger (firstLayerPrice (X + 1))) p 1 = 0 := by
  obtain ⟨hmu, _, hmuq⟩ := deterministic_cutoff_bracket hX
  have hgm : goldenLayerMarginal p 1 ≤ firstLayerPrice (X + 1) := by
    apply le_of_not_gt
    intro hg
    exact hv ((strict_layer_iff hmu hp (by norm_num : 1 ≤ (1 : ℕ))).mpr hg)
  have hraw : rawLayerMargin X p 1 ≤ 0 := by
    unfold rawLayerMargin
    exact mul_nonpos_of_nonneg_of_nonpos hp.log_pos.le (by linarith)
  simp only [layerLoss, ite_eq_right hv, max_eq_right hraw, sub_self]

/- The cutoff rho lies above X-1/2. First-layer loss is zero at rho itself. -/
private theorem first_loss_localized {X : ℝ} (hX : exp 4 ≤ X)
    {p : ℕ} (hp : p.Prime)
    (hnz : layerLoss X (strictInteger (firstLayerPrice (X + 1))) p 1 ≠ 0) :
    X - 1 / 2 < (p : ℝ) ∧ (p : ℝ) < X + 1 := by
  have hX16 := (threshold_bounds hX).1
  have hv : 1 ≤ (strictInteger (firstLayerPrice (X + 1))).factorization p := by
    by_contra hv
    exact hnz (unoccupied_first_loss_zero hX hp hv)
  have hpX := (deterministic_first_count hX hp).mp hv
  obtain ⟨rho, hr11, _, hhalf, hroot, _⟩ :=
    half_shift_cutoff (by linarith : (12 : ℝ) < X)
  have hr1 : 1 < rho := by linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hroot' : firstLayerPrice rho = referencePrice X := by
    simpa only [price, referencePrice] using hroot
  have hrp : rho < (p : ℝ) := by
    by_contra hn
    have hprice : referencePrice X ≤ firstLayerPrice (p : ℝ) := by
      rw [← hroot']
      exact firstLayerPrice_strictAnti.antitoneOn hp1 hr1 (le_of_not_gt hn)
    have hmargin : 0 ≤ rawLayerMargin X p 1 := by
      unfold rawLayerMargin
      apply mul_nonneg hp.log_pos.le
      rw [golden_layer_marginal_one_eq_log_one_add_inv hp]
      change 0 ≤ firstLayerPrice (p : ℝ) - referencePrice X
      exact sub_nonneg.mpr hprice
    exact hnz (by simp only [layerLoss, ite_eq_left hv, max_eq_left hmargin, sub_self])
  exact ⟨by linarith only [hhalf, hrp], hpX⟩

private theorem losing_first_coordinate_bound {X : ℝ} (hX : exp 4 ≤ X)
    {p : ℕ} (hp : p.Prime)
    (hnz : layerLoss X (strictInteger (firstLayerPrice (X + 1))) p 1 ≠ 0) :
    layerLoss X (strictInteger (firstLayerPrice (X + 1))) p 1 ≤ (7 / 4) / X ^ 2 := by
  obtain ⟨hX16, hL4⟩ := threshold_bounds hX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < log X := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpX := (first_loss_localized hX hp hnz).2
  have hv := (deterministic_first_count hX hp).mpr hpX
  have hnegative : rawLayerMargin X p 1 < 0 := by
    by_contra hn
    have hh : 0 ≤ rawLayerMargin X p 1 := le_of_not_gt hn
    exact hnz (by simp only [layerLoss, ite_eq_left hv, max_eq_left hh, sub_self])
  have hraw : rawLayerMargin X p 1 =
      log (1 + 1 / (p : ℝ)) - referencePrice X * log (p : ℝ) := by
    rw [rawLayerMargin, golden_layer_marginal_one_eq_log_one_add_inv hp]
    field_simp [hp.log_pos.ne']
  have hterm : layerLoss X (strictInteger (firstLayerPrice (X + 1))) p 1 =
      referencePrice X * log (p : ℝ) - log (1 + 1 / (p : ℝ)) := by
    rw [layerLoss, ite_eq_left hv, max_eq_right hnegative.le, hraw]
    ring
  obtain ⟨_, hlogN, hnum⟩ := successor_log_bounds hX0
  have hlogp : log (p : ℝ) ≤ log X + 1 / X :=
    (log_le_log hp0 hpX.le).trans hlogN
  have hnumP : 1 / (X + 3 / 2) ≤ log (1 + 1 / (p : ℝ)) := by
    apply hnum.trans
    apply log_le_log (by positivity : 0 < 1 + 1 / (X + 1))
    have hh := one_div_le_one_div_of_le hp0 hpX.le
    linarith only [hh]
  have hq : 0 ≤ referencePrice X := (reference_price_pos (by linarith)).le
  have hscalar : referencePrice X * (log X + 1 / X) - 1 / (X + 3 / 2) =
      (3 / 2) / (X * (X + 3 / 2)) + 1 / (X ^ 2 * log X) := by
    dsimp [referencePrice]
    field_simp [hX0.ne', hL0.ne', (show X + 3 / 2 ≠ 0 by linarith)]
    ring
  have hA : (3 / 2) / (X * (X + 3 / 2)) ≤ (3 / 2) / X ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 2) (sq_pos_of_pos hX0)
      (by nlinarith : X ^ 2 ≤ X * (X + 3 / 2))
  have hB : 1 / (X ^ 2 * log X) ≤ 1 / (4 * X ^ 2) :=
    one_div_le_one_div_of_le (by positivity : 0 < 4 * X ^ 2)
      (by nlinarith [mul_le_mul_of_nonneg_left hL4 (sq_nonneg X)])
  have hsum : (3 / 2) / X ^ 2 + 1 / (4 * X ^ 2) = (7 / 4) / X ^ 2 := by
    field_simp [hX0.ne']
    ring
  rw [hterm]
  calc
    _ ≤ referencePrice X * (log X + 1 / X) - 1 / (X + 3 / 2) := by
      have hh := mul_le_mul_of_nonneg_left hlogp hq
      linarith only [hh, hnumP]
    _ = (3 / 2) / (X * (X + 3 / 2)) + 1 / (X ^ 2 * log X) := hscalar
    _ ≤ (3 / 2) / X ^ 2 + 1 / (4 * X ^ 2) := add_le_add hA hB
    _ = _ := hsum

/-- The complete first-layer sum has at most one nonzero prime term. -/
theorem complete_first_loss_bound {X : ℝ} (hX : exp 4 ≤ X) :
    let m := strictInteger (firstLayerPrice (X + 1))
    (∀ p ∈ lossPrimes X m, layerLoss X m p 1 ≠ 0 →
      X - 1 / 2 < (p : ℝ) ∧ (p : ℝ) < X + 1) ∧
    0 ≤ completeFirstLayerLoss X m ∧ completeFirstLayerLoss X m ≤ (7 / 4) / X ^ 2 := by
  classical
  let m := strictInteger (firstLayerPrice (X + 1))
  let S := (lossPrimes X m).filter (fun p => layerLoss X m p 1 ≠ 0)
  have hprime (p : ℕ) (hp : p ∈ lossPrimes X m) : p.Prime := by
    rcases mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
  have hloc (p : ℕ) (hp : p ∈ lossPrimes X m) (hnz : layerLoss X m p 1 ≠ 0) :
      X - 1 / 2 < (p : ℝ) ∧ (p : ℝ) < X + 1 :=
    first_loss_localized hX (hprime p hp) hnz
  have hmember (p : ℕ) (hp : p ∈ S) :
      p % 2 = 1 ∧ X - 1 / 2 < (p : ℝ) ∧ (p : ℝ) < X + 1 := by
    obtain ⟨hpmem, hnz⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := hloc p hpmem hnz
    obtain heq | hodd := (hprime p hpmem).eq_two_or_odd
    · subst p
      have hX16 := (threshold_bounds hX).1
      norm_num at hlo
      linarith
    · exact ⟨hodd, hlo, hhi⟩
  have hcard : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpodd, hplo, hphi⟩ := hmember p hp
    obtain ⟨hqodd, hqlo, hqhi⟩ := hmember q hq
    have hpq : p < q + 2 := by
      exact_mod_cast (show (p : ℝ) < (q : ℝ) + 2 by linarith only [hphi, hqlo])
    have hqp : q < p + 2 := by
      exact_mod_cast (show (q : ℝ) < (p : ℝ) + 2 by linarith only [hqhi, hplo])
    omega
  have hsum : completeFirstLayerLoss X m = ∑ p ∈ S, layerLoss X m p 1 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hnot
    by_contra hnz
    exact hnot (mem_filter.mpr ⟨hp, hnz⟩)
  refine ⟨hloc, ?_, ?_⟩
  · unfold completeFirstLayerLoss
    exact sum_nonneg (fun p _ => layer_loss_nonneg X m p 1)
  · rw [hsum]
    calc
      _ ≤ ∑ _p ∈ S, (7 / 4) / X ^ 2 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpmem, hnz⟩ := mem_filter.mp hp
        exact losing_first_coordinate_bound hX (hprime p hpmem) hnz
      _ = (S.card : ℝ) * ((7 / 4) / X ^ 2) := by simp
      _ ≤ 1 * ((7 / 4) / X ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := one_mul _

/-- The literal change in higher mass at the deterministic strict optimizer,
measured against the strict optimizer of the reference price. -/
theorem deterministic_harmonic_inventory_bound {X : ℝ} (hX : max (exp 4) 729 ≤ X) :
    let m := strictInteger (firstLayerPrice (X + 1))
    let M := higherMass m - higherMass (strictInteger (referencePrice X))
    0 ≤ M ∧ M ≤ log X * (6 * log 2 + 1 + log (6 * log X)) := by
  have hX4 := (le_max_left (exp 4) (729 : ℝ)).trans hX
  have hX729 := (le_max_right (exp 4) (729 : ℝ)).trans hX
  have hX0 : 0 < X := by linarith
  have hq : 0 < referencePrice X := reference_price_pos (by linarith)
  have hs : 0 < 3 / X := by positivity
  have hs1 : 3 / X < 1 := (div_lt_one hX0).mpr (by linarith)
  obtain ⟨_, hlow, hhigh⟩ := deterministic_cutoff_bracket hX4
  have hsub := mass_sub_nonneg_of_le_of_le
    (mul_pos (by linarith : 0 < 1 - 3 / X) hq)
    (mul_pos (by linarith : 0 < 1 + 3 / X) hq) hlow hhigh.le
    (le_mul_of_one_le_left hq.le (by linarith : 1 ≤ 1 + 3 / X))
  exact ⟨hsub.1, hsub.2.trans (harmonic_higher_mass_response hX).2⟩

/-- Higher loss and complete defect for the deterministic strict optimizer
at each real reference at least `max (exp 4) 729`. -/
theorem canonical_record_harmonic_defect {X : ℝ} (hX : max (exp 4) 729 ≤ X) :
    let m := strictInteger (firstLayerPrice (X + 1))
    let R := actualDefect X m - completeFirstLayerLoss X m
    let D := actualDefect X m
    0 ≤ R ∧ R ≤ 3 * (6 * log 2 + 1 + log (6 * log X)) / X ^ 2 ∧
    0 ≤ D ∧ D ≤ (3 * (6 * log 2 + 1 + log (6 * log X)) + 7 / 4) / X ^ 2 := by
  have hX4 := (le_max_left (exp 4) (729 : ℝ)).trans hX
  have hX16 := (threshold_bounds hX4).1
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < log X := by linarith only [(threshold_bounds hX4).2]
  let mu := firstLayerPrice (X + 1)
  let m := strictInteger mu
  let q := referencePrice X
  let M := higherMass m - higherMass (strictInteger q)
  let R := actualDefect X m - completeFirstLayerLoss X m
  let B := 6 * log 2 + 1 + log (6 * log X)
  obtain ⟨hmu, hlow, hhigh⟩ := deterministic_cutoff_bracket hX4
  have hgap : q - mu ≤ (3 / X) * q := by
    change (1 - 3 / X) * q ≤ mu at hlow
    linarith only [hlow]
  have hq : 0 < q := reference_price_pos (by linarith)
  have hscale : 0 ≤ (3 / X) * q := mul_nonneg (by positivity) hq.le
  have hM : 0 ≤ M ∧ M ≤ log X * B := deterministic_harmonic_inventory_bound hX
  have hR : 0 ≤ R ∧ R ≤ (q - mu) * M := one_sided_complete_loss (by linarith) hmu hhigh.le
  have hRbound : R ≤ 3 * B / X ^ 2 := calc
    R ≤ (q - mu) * M := hR.2
    _ ≤ ((3 / X) * q) * M := mul_le_mul_of_nonneg_right hgap hM.1
    _ ≤ ((3 / X) * q) * (log X * B) := mul_le_mul_of_nonneg_left hM.2 hscale
    _ = 3 * B / X ^ 2 := by
      dsimp [q, referencePrice]
      field_simp [hX0.ne', hL0.ne']
  obtain ⟨_, hfirst0, hfirst⟩ := complete_first_loss_bound hX4
  change 0 ≤ R ∧ R ≤ 3 * B / X ^ 2 ∧
    0 ≤ actualDefect X m ∧ actualDefect X m ≤ (3 * B + 7 / 4) / X ^ 2
  have hsum : actualDefect X m = R + completeFirstLayerLoss X m := by
    dsimp [R]
    ring
  rw [hsum, add_div]
  exact ⟨hR.1, hRbound, add_nonneg hR.1 hfirst0, add_le_add hRbound hfirst⟩

open Filter Asymptotics
open scoped Topology

/-- The complete deterministic defect is little-o of the previous scale. -/
theorem canonical_record_defect_isLittleO :
    (fun X : ℝ => actualDefect X (strictInteger (firstLayerPrice (X + 1)))) =o[atTop]
      (fun X : ℝ => log X / X ^ 2) := by
  let constant : ℝ := 3 * (6 * log 2 + 1 + log 6) + 7 / 4
  let upper := fun X : ℝ => (constant + 3 * log (log X)) / log X
  have hconstant := (isLittleO_const_log_atTop (c := constant)).tendsto_div_nhds_zero
  have hlog := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop).const_mul 3
  have hupper : Tendsto upper atTop (𝓝 0) := by
    simpa [upper, add_div, mul_div_assoc, Function.comp_def] using hconstant.add hlog
  have ht : ∀ᶠ X : ℝ in atTop, max (exp 4) 729 ≤ X :=
    eventually_ge_atTop (max (exp 4) 729)
  have hpositive {X : ℝ} (hX : max (exp 4) 729 ≤ X) : 0 < X ∧ 0 < log X := by
    have hX1 : 1 < X := (by norm_num : (1 : ℝ) < 729).trans_le
      ((le_max_right (exp 4) (729 : ℝ)).trans hX)
    exact ⟨by linarith, log_pos hX1⟩
  apply isLittleO_of_tendsto'
  · filter_upwards [ht] with X hX hz
    obtain ⟨hX0, hL⟩ := hpositive hX
    exact ((div_pos hL (sq_pos_of_pos hX0)).ne' hz).elim
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [ht] with X hX
      exact div_nonneg (canonical_record_harmonic_defect hX).2.2.1
        (div_nonneg (hpositive hX).2.le (sq_nonneg X))
    · filter_upwards [ht] with X hX
      obtain ⟨hX0, hL⟩ := hpositive hX
      calc
        _ ≤ ((3 * (6 * log 2 + 1 + log (6 * log X)) + 7 / 4) / X ^ 2) /
              (log X / X ^ 2) :=
          div_le_div_of_nonneg_right (canonical_record_harmonic_defect hX).2.2.2
            (by positivity)
        _ = upper X := by
          rw [log_mul (by norm_num) hL.ne']
          dsimp [upper, constant]
          field_simp [hX0.ne', hL.ne']
          ring

end D5.S3.Arith.Robin.PriceRecord.CanonicalRecordHarmonicDefect
