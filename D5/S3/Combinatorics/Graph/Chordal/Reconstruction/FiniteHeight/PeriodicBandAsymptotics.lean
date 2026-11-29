/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandAsymptotics
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Height estimates and sharp asymptotics for the weighted periodic-band ratio. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Height estimates for weighted periodic bands -/

namespace SimpleGraph.FiniteHeightBanach

/-- Trace divided by mass for a width-`w` band with `q` full jumps per residue lane. -/
noncomputable def weightedPeriodicBandRatio (w q : ℕ) : ℝ :=
  ((4 * (w : ℝ) - 2) * (q : ℝ) + 3 * (w : ℝ) - 1) /
    ((w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / (w : ℝ))

private theorem denominator_pos {w : ℕ} (hw : 0 < w) (q : ℕ) :
    0 < (w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / (w : ℝ) := by
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hinv : (1 : ℝ) / w ≤ 1 := (div_le_one (by positivity)).2 hwR
  have hpos : 0 < (w : ℝ) * ((q : ℝ) + 1) := by positivity
  linarith

private theorem weighted_gap {w : ℕ} (hw : 0 < w) (q : ℕ) :
    4 - weightedPeriodicBandRatio w q =
      (2 * (q : ℝ) + (w : ℝ) + 5 - 4 / (w : ℝ)) /
        ((w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / (w : ℝ)) := by
  let D := (w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / (w : ℝ)
  let N := (4 * (w : ℝ) - 2) * (q : ℝ) + 3 * (w : ℝ) - 1
  have hD : D ≠ 0 := (denominator_pos hw q).ne'
  change 4 - N / D = _
  calc
    4 - N / D = (4 * D - N) / D := by
      apply (eq_div_iff hD).2
      rw [sub_mul, div_mul_cancel₀ _ hD]
    _ = _ := by
      congr 1
      dsimp [D, N]
      ring

private theorem width_floor (h : ℕ) :
    Nat.sqrt (2 * h) = ⌊Real.sqrt (2 * (h : ℝ))⌋₊ := by
  symm
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' (2 * h)
  · have hs : 2 * (h : ℝ) < ((Nat.sqrt (2 * h) : ℝ) + 1) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' (2 * h)
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (Nat.sqrt (2 * h) : ℝ) + 1)] using
      Real.sqrt_lt_sqrt (by positivity) hs

private theorem width_le_half {h : ℕ} (hh : 8 ≤ h) :
    4 ≤ Nat.sqrt (2 * h) ∧ 2 * Nat.sqrt (2 * h) ≤ h := by
  have hw : 4 ≤ Nat.sqrt (2 * h) := Nat.le_sqrt.mpr (by omega)
  have hprod := Nat.mul_le_mul_right (Nat.sqrt (2 * h)) hw
  have hsq := Nat.sqrt_le (2 * h)
  exact ⟨hw, by omega⟩

/-- The floor choice fits within height `h` and has the explicit periodic-band gap. -/
theorem weighted_periodic_band_floor_gap {h : ℕ} (hh : 8 ≤ h) :
    let w := ⌊Real.sqrt (2 * (h : ℝ))⌋₊
    let q := h / w - 1
    0 < w ∧ 0 < q ∧ w * (q + 1) ≤ h ∧
      4 - weightedPeriodicBandRatio w q ≤
        2 / (w : ℝ) + ((w : ℝ) + 5) / ((h : ℝ) - (w : ℝ) + 1) := by
  rw [← width_floor]
  dsimp only
  let w := Nat.sqrt (2 * h)
  let q := h / w - 1
  obtain ⟨hw4, hhalf⟩ := width_le_half hh
  change 4 ≤ w at hw4
  change 2 * w ≤ h at hhalf
  have hw : 0 < w := by omega
  have hdiv : 2 ≤ h / w := (Nat.le_div_iff_mul_le hw).2 hhalf
  have hq : 0 < q := by dsimp [q]; omega
  have hq_eq : q + 1 = h / w := by dsimp [q]; omega
  have hheight : w * (q + 1) ≤ h := by rw [hq_eq]; exact Nat.mul_div_le h w
  refine ⟨hw, hq, hheight, ?_⟩
  rw [weighted_gap hw q]
  let D := (w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / (w : ℝ)
  let A := (h : ℝ) - (w : ℝ) + 1
  have hD : 0 < D := denominator_pos hw q
  have hA : 0 < A := by
    have hle : (w : ℝ) ≤ h := by exact_mod_cast (show w ≤ h by omega)
    dsimp [A]
    linarith
  have hmod := Nat.mod_lt h hw
  have hparts := Nat.mod_add_div h w
  rw [← hq_eq] at hparts
  have hround : (h : ℝ) + 1 ≤ (w : ℝ) * ((q : ℝ) + 1) + (w : ℝ) := by
    exact_mod_cast (show h + 1 ≤ w * (q + 1) + w by omega)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hinv : (1 : ℝ) / w ≤ 1 := (div_le_one hwR).2 hw1
  have hAD : A ≤ D := by dsimp [A, D]; nlinarith
  have hqD : (w : ℝ) * q ≤ D := by dsimp [D]; nlinarith
  have hfirst : (2 * (q : ℝ)) / D ≤ 2 / (w : ℝ) := by
    apply (div_le_div_iff₀ hD hwR).2
    nlinarith [mul_le_mul_of_nonneg_left hqD (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsecond : ((w : ℝ) + 5 - 4 / (w : ℝ)) / D ≤ ((w : ℝ) + 5) / A :=
    (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hD.le).trans
      (div_le_div_of_nonneg_left (by positivity) hA hAD)
  change (2 * (q : ℝ) + (w : ℝ) + 5 - 4 / (w : ℝ)) / D ≤ _
  rw [show 2 * (q : ℝ) + (w : ℝ) + 5 - 4 / (w : ℝ) =
    2 * (q : ℝ) + ((w : ℝ) + 5 - 4 / (w : ℝ)) by ring, add_div]
  exact add_le_add hfirst hsecond


/-- Every admissible periodic pair has at least the displayed gap, which yields
the sharp lower asymptotic coefficient for the family. -/
theorem weighted_periodic_band_gap_ge {w q h : ℕ}
    (hw : 0 < w) (hq : 0 < q) (hh : w * (q + 1) ≤ h) :
    2 * Real.sqrt 2 * Real.sqrt (h : ℝ) / ((h : ℝ) + 1) ≤
      4 - weightedPeriodicBandRatio w q := by
  let n := w * (q + 1)
  have hn : 0 < n := Nat.mul_pos hw (by omega)
  have hNh : (n : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hhR : (0 : ℝ) ≤ h := by positivity
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH1 : (1 : ℝ) ≤ h := hN1.trans hNh
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hw1 : w = 1
  · subst w
    have hgap : 4 - weightedPeriodicBandRatio 1 q = 2 := by
      rw [weighted_gap (by decide : 0 < 1) q]
      norm_num
      have hqR : (q : ℝ) + 1 ≠ 0 := by positivity
      field_simp <;> ring
    rw [hgap]
    apply (div_le_iff₀ (by positivity : 0 < (h : ℝ) + 1)).2
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    simp only [mul_pow, hsqrt2, Real.sq_sqrt hhR]
    nlinarith [sq_nonneg (h : ℝ)]
  have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast (show 2 ≤ w by omega)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hdiv : (4 : ℝ) / w ≤ 2 := (div_le_iff₀ hwR).2 (by linarith)
  have hamgm : 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) ≤ 2 * ((q : ℝ) + 1) + w := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    simp only [mul_pow, hsqrt2, Real.sq_sqrt hnR.le]
    have hn_cast : (n : ℝ) = (w : ℝ) * ((q : ℝ) + 1) := by simp [n]
    rw [hn_cast]
    nlinarith [sq_nonneg ((w : ℝ) - 2 * ((q : ℝ) + 1))]
  have hnum : 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) ≤
      2 * (q : ℝ) + (w : ℝ) + 5 - 4 / (w : ℝ) := by linarith
  have hnum0 : 0 ≤ 2 * (q : ℝ) + (w : ℝ) + 5 - 4 / (w : ℝ) :=
    (by positivity : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ)).trans hnum
  have hD : (w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / (w : ℝ) ≤ (n : ℝ) + 1 := by
    simpa [n] using (sub_le_self ((w : ℝ) * ((q : ℝ) + 1) + 1)
      (by positivity : 0 ≤ 1 / (w : ℝ)))
  have hmon : Real.sqrt (h : ℝ) / ((h : ℝ) + 1) ≤
      Real.sqrt (n : ℝ) / ((n : ℝ) + 1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    simp only [mul_pow, Real.sq_sqrt hhR, Real.sq_sqrt hnR.le]
    have hprod : 0 ≤ (h : ℝ) * (n : ℝ) - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hH1) (sub_nonneg.mpr hN1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hNh) hprod]
  rw [weighted_gap hw q]
  calc
    _ = (2 * Real.sqrt 2) * (Real.sqrt (h : ℝ) / ((h : ℝ) + 1)) := by ring
    _ ≤ (2 * Real.sqrt 2) * (Real.sqrt (n : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hmon (by positivity)
    _ = (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) / ((n : ℝ) + 1) := by ring
    _ ≤ (2 * (q : ℝ) + (w : ℝ) + 5 - 4 / (w : ℝ)) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hnum0 (denominator_pos hw q) hD

/-- The chosen pair gives an explicit vanishing excess over the asymptotic bound. -/
theorem weighted_periodic_band_scaled_upper {h : ℕ} (hh : 8 ≤ h) :
    let w := ⌊Real.sqrt (2 * (h : ℝ))⌋₊
    Real.sqrt (h : ℝ) * (4 - weightedPeriodicBandRatio w (h / w - 1)) ≤
      2 * Real.sqrt 2 + 16 / Real.sqrt (h : ℝ) := by
  dsimp only
  let w := ⌊Real.sqrt (2 * (h : ℝ))⌋₊
  let s := Real.sqrt (h : ℝ)
  let a := Real.sqrt 2
  let A := (h : ℝ) - (w : ℝ) + 1
  obtain ⟨hw, _, _, hgap⟩ := weighted_periodic_band_floor_gap hh
  change 0 < w at hw
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w from hw)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < h by omega))
  have ha : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
  have ha_sq : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbound := (Nat.floor_eq_iff (Real.sqrt_nonneg _)).1
    (rfl : ⌊Real.sqrt (2 * (h : ℝ))⌋₊ = w)
  have hroot : Real.sqrt (2 * (h : ℝ)) = a * s :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  have hwidth : (w : ℝ) ≤ a * s ∧ a * s < (w : ℝ) + 1 :=
    ⟨hbound.1.trans_eq hroot, hroot.symm.trans_lt hbound.2⟩
  have hhalf : 2 * (w : ℝ) ≤ (h : ℝ) := by
    have hnat := (width_le_half hh).2
    rw [width_floor] at hnat
    change 2 * w ≤ h at hnat
    exact_mod_cast hnat
  have hA : 0 < A := by dsimp [A]; linarith
  have hAhalf : (h : ℝ) / 2 ≤ A := by dsimp [A]; linarith
  have hfirst : 2 * s / (w : ℝ) ≤ a + 2 / s := by
    rw [show a + 2 / s = (a * s + 2) / s by field_simp <;> ring]
    apply (div_le_div_iff₀ hwR hs).2
    have has_sq : (a * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, ha_sq]
    have hp := mul_le_mul_of_nonneg_right (show a * s - (w : ℝ) ≤ 1 by linarith [hwidth.2])
      (show 0 ≤ a * s by positivity)
    have hw2 : a * s ≤ 2 * (w : ℝ) := by linarith [hwidth.2]
    nlinarith only [has_sq, hp, hw2]
  have hsecond : s * ((w : ℝ) + 5) / A ≤ a + 14 / s := by
    apply (div_le_iff₀ hA).2
    have hsw := mul_le_mul_of_nonneg_left hwidth.1 hs.le
    have haw := mul_le_mul_of_nonneg_left hwidth.1 ha.le
    have hsh := congrArg (fun z : ℝ => a * z) hs_sq
    have has := congrArg (fun z : ℝ => z * s) ha_sq
    have hsub : s * ((w : ℝ) + 5) - a * A ≤ 7 * s := by
      dsimp [A]
      nlinarith only [hsw, haw, hsh, has, ha.le]
    have hexcess : 7 * s ≤ (14 / s) * A := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hs).2
      nlinarith only [hAhalf, hs_sq]
    nlinarith only [hsub, hexcess]
  have hscaled := mul_le_mul_of_nonneg_left hgap hs.le
  change s * (4 - weightedPeriodicBandRatio w (h / w - 1)) ≤ 2 * a + 16 / s
  calc
    _ ≤ s * (2 / (w : ℝ) + ((w : ℝ) + 5) / A) := hscaled
    _ = 2 * s / (w : ℝ) + s * ((w : ℝ) + 5) / A := by ring
    _ ≤ (a + 2 / s) + (a + 14 / s) := add_le_add hfirst hsecond
    _ = _ := by ring

/-- At every sufficiently large height an admissible periodic band has normalized
gap smaller than `2 * sqrt 2 + ε`. -/
theorem weighted_periodic_band_gap_eventually_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∃ w q : ℕ, 0 < w ∧ 0 < q ∧ w * (q + 1) ≤ h ∧
      Real.sqrt (h : ℝ) * (4 - weightedPeriodicBandRatio w q) < 2 * Real.sqrt 2 + ε := by
  obtain ⟨H, hH⟩ := exists_nat_gt (max 8 ((16 / ε) ^ 2))
  refine ⟨H, fun h hh => ?_⟩
  have hcast : (H : ℝ) ≤ h := by exact_mod_cast hh
  have h8 : 8 ≤ h := by
    have ht : (8 : ℝ) < h := ((le_max_left _ _).trans_lt hH).trans_le hcast
    exact_mod_cast ht.le
  have hbig : (16 / ε) ^ 2 < (h : ℝ) := ((le_max_right _ _).trans_lt hH).trans_le hcast
  have hroot := Real.sqrt_lt_sqrt (sq_nonneg (16 / ε)) hbig
  rw [Real.sqrt_sq (by positivity : 0 ≤ 16 / ε)] at hroot
  have hsmall : 16 / Real.sqrt (h : ℝ) < ε := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < h by omega)))).2
    simpa only [mul_comm] using (div_lt_iff₀ hε).1 hroot
  obtain ⟨hw, hq, hheight, _⟩ := weighted_periodic_band_floor_gap h8
  exact ⟨_, _, hw, hq, hheight, (weighted_periodic_band_scaled_upper h8).trans_lt
    (by linarith [hsmall])⟩

/-- The normalized gaps of all admissible periodic bands eventually exceed
`2 * sqrt 2 - ε`. -/
theorem weighted_periodic_band_gap_eventually_gt (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ w q : ℕ, 0 < w → 0 < q → w * (q + 1) ≤ h →
      2 * Real.sqrt 2 - ε < Real.sqrt (h : ℝ) * (4 - weightedPeriodicBandRatio w q) := by
  obtain ⟨H, hH⟩ := exists_nat_gt (2 * Real.sqrt 2 / ε)
  refine ⟨H, fun h hh w q hw hq hheight => ?_⟩
  have hcast : (H : ℝ) ≤ h := by exact_mod_cast hh
  have hden : 0 < (h : ℝ) + 1 := by positivity
  have hthreshold : 2 * Real.sqrt 2 / ε < (h : ℝ) + 1 :=
    hH.trans_le (hcast.trans (by linarith))
  have hexcess : 2 * Real.sqrt 2 / ((h : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ hden).2
    simpa only [mul_comm] using (div_lt_iff₀ hε).1 hthreshold
  have hscaled := mul_le_mul_of_nonneg_left
    (weighted_periodic_band_gap_ge hw hq hheight) (Real.sqrt_nonneg (h : ℝ))
  have hvalue : Real.sqrt (h : ℝ) *
      (2 * Real.sqrt 2 * Real.sqrt (h : ℝ) / ((h : ℝ) + 1)) =
      2 * Real.sqrt 2 - 2 * Real.sqrt 2 / ((h : ℝ) + 1) := by
    rw [show Real.sqrt (h : ℝ) *
        (2 * Real.sqrt 2 * Real.sqrt (h : ℝ) / ((h : ℝ) + 1)) =
        (2 * Real.sqrt 2) * (Real.sqrt (h : ℝ)) ^ 2 / ((h : ℝ) + 1) by ring,
      Real.sq_sqrt (by positivity)]
    field_simp <;> ring
  rw [hvalue] at hscaled
  exact (sub_lt_sub_left hexcess (2 * Real.sqrt 2)).trans_le hscaled

end SimpleGraph.FiniteHeightBanach
