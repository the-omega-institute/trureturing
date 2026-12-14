/- GID: D5/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConsecutiveOddPhaseReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Group.AddCircle]
   utility: none
   digest: Sharp phase recovery and minimum integer rows for three consecutive odd windings. -/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith

/-! # Sharp phase recovery from three consecutive odd windings -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout

/-- The maximum of the three observed circle norms, measured in turns. -/
noncomputable def readoutNorm (m : ℕ) (x : UnitAddCircle) : ℝ :=
  max ‖(2 * m - 1) • x‖ (max ‖(2 * m + 1) • x‖ ‖(2 * m + 3) • x‖)

private theorem readoutNorm_neg (m : ℕ) (x : UnitAddCircle) :
    readoutNorm m (-x) = readoutNorm m x := by
  simp [readoutNorm, smul_neg]

private theorem norm_centered {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ‖(r : UnitAddCircle)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hr)

private theorem norm_sub_int (r : ℝ) (k : ℤ) :
    ‖(r : UnitAddCircle)‖ = ‖(↑(r - (k : ℝ)) : UnitAddCircle)‖ := by
  have hk : ((k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub, hk, sub_zero]

private theorem radius_rep (x : UnitAddCircle) :
    ‖x‖ ≤ 1 / 2 ∧
      (x = (↑‖x‖ : UnitAddCircle) ∨ x = -(↑‖x‖ : UnitAddCircle)) := by
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x).1
  have hx : (r : UnitAddCircle) = x := AddCircle.coe_equivIco
  have hr : |r| ≤ 1 / 2 := by
    have mem := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x).2
    exact abs_le.2 ⟨mem.1, by linarith [mem.2]⟩
  have hnorm : ‖x‖ = |r| := hx ▸ norm_centered hr
  rw [hnorm]
  refine ⟨hr, ?_⟩
  rcases abs_choice r with h | h
  · exact Or.inl (by rw [h, hx])
  · exact Or.inr (by rw [h, AddCircle.coe_neg, hx, neg_neg])

private theorem norm_reading (k : ℕ) (r : ℝ) :
    ‖k • (r : UnitAddCircle)‖ = ‖(↑((k : ℝ) * r) : UnitAddCircle)‖ := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- At the phase represented by `m / (2m+1)`, the middle observation vanishes
and both outer norms are `1 / (2m+1)`. -/
theorem extremal_phase_readings {m : ℕ} (hm : 0 < m) :
    let x : UnitAddCircle := ↑((m : ℝ) / (2 * m + 1))
    x ≠ 0 ∧ ‖x‖ = (m : ℝ) / (2 * m + 1) ∧
      ‖(2 * m - 1) • x‖ = 1 / (2 * (m : ℝ) + 1) ∧
      ‖(2 * m + 1) • x‖ = 0 ∧
      ‖(2 * m + 3) • x‖ = 1 / (2 * (m : ℝ) + 1) := by
  let n : ℝ := 2 * (m : ℝ) + 1
  let r : ℝ := (m : ℝ) / n
  let d : ℝ := 1 / n
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : 0 < r := div_pos (by positivity) hn
  have hrh : r ≤ 1 / 2 := (div_le_iff₀ hn).2 (by dsimp [n]; linarith)
  have hd : 0 ≤ d := by positivity
  have hdh : d ≤ 1 / 2 := (div_le_iff₀ hn).2 (by dsimp [n]; linarith)
  have hnrm : ‖(r : UnitAddCircle)‖ = r := by
    rw [norm_centered (by rwa [abs_of_pos hr]), abs_of_pos hr]
  have leftCast : ((2 * m - 1 : ℕ) : ℝ) = n - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    dsimp [n]
    ring
  have midCast : ((2 * m + 1 : ℕ) : ℝ) = n := by push_cast; rfl
  have rightCast : ((2 * m + 3 : ℕ) : ℝ) = n + 2 := by push_cast; dsimp [n]; ring
  have hl : (n - 2) * r - ((m - 1 : ℤ) : ℝ) = d := by
    push_cast
    dsimp [r, d]
    field_simp [hn.ne']
    dsimp [n]
    ring
  have hc : n * r - (m : ℝ) = 0 := by
    dsimp [r]
    field_simp [hn.ne']
    ring
  have hh : (n + 2) * r - ((m + 1 : ℤ) : ℝ) = -d := by
    push_cast
    dsimp [r, d]
    field_simp [hn.ne']
    dsimp [n]
    ring
  change (r : UnitAddCircle) ≠ 0 ∧ ‖(r : UnitAddCircle)‖ = r ∧
    ‖(2 * m - 1) • (r : UnitAddCircle)‖ = d ∧
    ‖(2 * m + 1) • (r : UnitAddCircle)‖ = 0 ∧
    ‖(2 * m + 3) • (r : UnitAddCircle)‖ = d
  refine ⟨fun h => hr.ne' (by simpa [h] using hnrm.symm), hnrm, ?_, ?_, ?_⟩
  · rw [norm_reading, leftCast, norm_sub_int _ ((m : ℤ) - 1), hl,
      norm_centered (by rwa [abs_of_nonneg hd]), abs_of_nonneg hd]
  · rw [norm_reading, midCast, norm_sub_int _ (m : ℤ), Int.cast_natCast, hc]
    simp
  · rw [norm_reading, rightCast, norm_sub_int _ ((m : ℤ) + 1), hh,
      norm_centered (by rwa [abs_neg, abs_of_nonneg hd]), abs_neg, abs_of_nonneg hd]

private theorem extremal_phase_eq {m : ℕ} (hm : 0 < m) :
    let x : UnitAddCircle := ↑((m : ℝ) / (2 * m + 1))
    ‖x‖ = (m : ℝ) * readoutNorm m x := by
  obtain ⟨_, hx, hl, hc, hr⟩ := extremal_phase_readings hm
  dsimp [readoutNorm] at *
  rw [hx, hl, hc, hr, max_eq_right (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) + 1)),
    max_self, div_eq_mul_inv, one_div]

private theorem constrained_radius {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : 0 < r) (hrh : r ≤ 1 / 2)
    (hsmall : (m : ℝ) * readoutNorm m (r : UnitAddCircle) ≤ r) :
    r = (m : ℝ) / (2 * m + 1) := by
  let n : ℝ := 2 * (m : ℝ) + 1
  let D := readoutNorm m (r : UnitAddCircle)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; positivity
  have leftCast : ((2 * m - 1 : ℕ) : ℝ) = n - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    dsimp [n]
    ring
  have midCast : ((2 * m + 1 : ℕ) : ℝ) = n := by push_cast; rfl
  have rightCast : ((2 * m + 3 : ℕ) : ℝ) = n + 2 := by push_cast; dsimp [n]; ring
  have hl : ‖(↑((n - 2) * r) : UnitAddCircle)‖ ≤ D := by
    rw [← leftCast, ← norm_reading]
    exact le_max_left _ _
  have hc : ‖(↑(n * r) : UnitAddCircle)‖ ≤ D := by
    rw [← midCast, ← norm_reading]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hh : ‖(↑((n + 2) * r) : UnitAddCircle)‖ ≤ D := by
    rw [← rightCast, ← norm_reading]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hD : 0 ≤ D := (norm_nonneg _).trans hc
  change (m : ℝ) * D ≤ r at hsmall
  have htwo : 2 * D ≤ r :=
    (mul_le_mul_of_nonneg_right hmR hD).trans hsmall
  have hrlt : r < 1 / 2 := by
    refine lt_of_le_of_ne hrh ?_
    intro he
    have hshift : (n - 2) * r - (((m : ℤ) - 1 : ℤ) : ℝ) = 1 / 2 := by
      rw [he]
      push_cast
      dsimp [n]
      ring
    rw [norm_sub_int _ ((m : ℤ) - 1), hshift,
      norm_centered (by norm_num), abs_of_nonneg (by norm_num)] at hl
    linarith
  let a := round ((n - 2) * r)
  let b := round (n * r)
  let c := round ((n + 2) * r)
  obtain ⟨al, au⟩ : -D ≤ (n - 2) * r - a ∧ (n - 2) * r - a ≤ D :=
    abs_le.mp (by rwa [UnitAddCircle.norm_eq] at hl)
  obtain ⟨bl, bu⟩ : -D ≤ n * r - b ∧ n * r - b ≤ D :=
    abs_le.mp (by rwa [UnitAddCircle.norm_eq] at hc)
  obtain ⟨cl, cu⟩ : -D ≤ (n + 2) * r - c ∧ (n + 2) * r - c ≤ D :=
    abs_le.mp (by rwa [UnitAddCircle.norm_eq] at hh)
  -- The rounded lifts have integer second difference of magnitude less than one.
  have apLower : (-1 : ℤ) < a - 2 * b + c := by
    exact_mod_cast (show (-1 : ℝ) < (a : ℝ) - 2 * b + c by
      linarith only [al, bu, cl, au, bl, cu, hrlt, htwo])
  have apUpper : a - 2 * b + c < 1 := by
    exact_mod_cast (show (a : ℝ) - 2 * b + c < 1 by
      linarith only [al, bu, cl, au, bl, cu, hrlt, htwo])
  have hap : (a : ℝ) - 2 * b + c = 0 := by
    exact_mod_cast (show a - 2 * b + c = 0 by omega)
  have stepLower : (-1 : ℤ) < b - a := by
    exact_mod_cast (show (-1 : ℝ) < (b : ℝ) - a by linarith only [al, bu, hr, htwo])
  have stepUpper : b - a < 2 := by
    exact_mod_cast (show (b : ℝ) - a < 2 by linarith only [au, bl, hrlt, htwo])
  have stepNonzero : b - a ≠ 0 := by
    intro he
    have heR : (b : ℝ) - a = 0 := by exact_mod_cast he
    linarith only [al, bu, hr, htwo, heR]
  have stepOne : (b : ℝ) - a = 1 := by
    exact_mod_cast (show b - a = 1 by omega)
  have hgap : 1 - 2 * r ≤ D := by linarith only [au, cl, hap, stepOne]
  have hnr : (m : ℝ) ≤ n * r := by
    have := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (m : ℝ))
    dsimp [n]
    linarith only [this, hsmall]
  let s := n * r - (m : ℝ)
  have hs : 0 ≤ s := sub_nonneg.mpr hnr
  have hsHalf : s ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hrh hn.le
    dsimp [s, n] at *
    linarith only [this]
  have he : |n * r - b| = s := by
    rw [show |n * r - (b : ℝ)| = ‖(↑(n * r) : UnitAddCircle)‖ from
      UnitAddCircle.norm_eq.symm]
    rw [norm_sub_int _ (m : ℤ), Int.cast_natCast]
    exact (norm_centered (by rwa [abs_of_nonneg hs])).trans (abs_of_nonneg hs)
  have hsD : s + (1 - 2 * r) ≤ D := by
    rw [← he]
    have h : |n * r - (b : ℝ)| ≤ D - (1 - 2 * r) :=
      abs_le.mpr ⟨by linarith only [cl, hap, stepOne], by linarith only [au, stepOne]⟩
    linarith only [h]
  have hprod : ((m : ℝ) - 1) * s ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hsD (by positivity : 0 ≤ (m : ℝ))
    have hid : (m : ℝ) * (s + (1 - 2 * r)) - r = ((m : ℝ) - 1) * s := by
      dsimp [s, n]
      ring
    linarith only [hmul, hid, hsmall]
  have hs0 : s = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hprod (by linarith only [hmR])) hs
  exact (eq_div_iff hn.ne').2 (by dsimp [s] at hs0; linarith only [hs0])

/-- For `m ≥ 2`, the equality phases are zero and the two signs of the extremal phase. -/
theorem phase_eq_iff_of_two_le {m : ℕ} (hm : 2 ≤ m) (x : UnitAddCircle) :
    ‖x‖ = (m : ℝ) * readoutNorm m x ↔
      x = 0 ∨ x = (↑((m : ℝ) / (2 * m + 1)) : UnitAddCircle) ∨
        x = -(↑((m : ℝ) / (2 * m + 1)) : UnitAddCircle) := by
  constructor
  · intro he
    by_cases hx : x = 0
    · exact Or.inl hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨hrh, h | h⟩ := radius_rep x
    · have hsmall : (m : ℝ) * readoutNorm m (↑‖x‖ : UnitAddCircle) ≤ ‖x‖ := by
        rw [← h, ← he]
      exact Or.inr (Or.inl (h.trans (congrArg _ (constrained_radius hm hr hrh hsmall))))
    · have hsmall : (m : ℝ) * readoutNorm m (↑‖x‖ : UnitAddCircle) ≤ ‖x‖ := by
        rw [← readoutNorm_neg, ← h, ← he]
      exact Or.inr (Or.inr (h.trans (congrArg (fun r : ℝ => -(r : UnitAddCircle))
        (constrained_radius hm hr hrh hsmall))))
  · rintro (rfl | rfl | rfl)
    · simp [readoutNorm]
    · exact extremal_phase_eq (by omega)
    · simpa only [norm_neg, readoutNorm_neg] using extremal_phase_eq (m := m) (by omega)

private theorem unit_winding_bound (x : UnitAddCircle) : ‖x‖ ≤ readoutNorm 1 x := by
  simp [readoutNorm]

private theorem reading_le_radius (k : ℕ) (r : ℝ) :
    ‖k • (r : UnitAddCircle)‖ ≤ r ↔ ∃ a : ℤ, |(k : ℝ) * r - a| ≤ r := by
  rw [norm_reading, UnitAddCircle.norm_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨a, ha⟩ => (round_le _ a).trans ha⟩

private theorem unit_winding_radius {r : ℝ} (hr : 0 ≤ r) (hrh : r ≤ 1 / 2) :
    (‖3 • (r : UnitAddCircle)‖ ≤ r ∧ ‖5 • (r : UnitAddCircle)‖ ≤ r) ↔
      r = 0 ∨ r = 1 / 4 ∨ r ∈ Set.Icc (1 / 3) (1 / 2) := by
  simp only [reading_le_radius, Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨al, au⟩ := abs_le.mp ha
    obtain ⟨bl, bu⟩ := abs_le.mp hb
    have ha0 : 0 ≤ a := by exact_mod_cast (show (0 : ℝ) ≤ (a : ℝ) by linarith)
    have ha2 : a ≤ 2 := by exact_mod_cast (show (a : ℝ) ≤ 2 by linarith)
    have hb0 : 0 ≤ b := by exact_mod_cast (show (0 : ℝ) ≤ (b : ℝ) by linarith)
    have hb3 : b ≤ 3 := by exact_mod_cast (show (b : ℝ) ≤ 3 by linarith)
    have haCases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hbCases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases haCases with rfl | rfl | rfl <;> rcases hbCases with rfl | rfl | rfl | rfl <;>
      norm_num at al au bl bu <;>
      first
      | exact Or.inl (by linarith)
      | exact Or.inr (Or.inl (by linarith))
      | exact Or.inr (Or.inr ⟨by linarith, hrh⟩)
  · rintro (rfl | rfl | ⟨hl, hh⟩)
    · exact ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
    · exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
    · refine ⟨⟨1, abs_le.mpr ?_⟩, ⟨2, abs_le.mpr ?_⟩⟩ <;>
        norm_num <;> constructor <;> linarith

/-- With the unit winding, equality holds at radius zero, one quarter, and
throughout the closed interval from one third to one half. -/
theorem unit_winding_phase_eq_iff (x : UnitAddCircle) :
    ‖x‖ = readoutNorm 1 x ↔
      ‖x‖ = 0 ∨ ‖x‖ = 1 / 4 ∨ ‖x‖ ∈ Set.Icc (1 / 3) (1 / 2) := by
  obtain ⟨hh, h⟩ := radius_rep x
  have hread : readoutNorm 1 x = readoutNorm 1 (↑‖x‖ : UnitAddCircle) := by
    rcases h with h | h
    · exact congrArg (readoutNorm 1) h
    · exact (congrArg (readoutNorm 1) h).trans (readoutNorm_neg _ _)
  rw [hread]
  have hnorm : ‖(↑‖x‖ : UnitAddCircle)‖ = ‖x‖ :=
    (norm_centered (by simpa using hh)).trans (abs_of_nonneg (norm_nonneg _))
  have hshape : readoutNorm 1 (↑‖x‖ : UnitAddCircle) =
      max ‖x‖ (max ‖3 • (↑‖x‖ : UnitAddCircle)‖ ‖5 • (↑‖x‖ : UnitAddCircle)‖) := by
    simp [readoutNorm, hnorm]
  rw [hshape, eq_comm, max_eq_left_iff, max_le_iff]
  exact unit_winding_radius (norm_nonneg _) hh

/-- The least global inverse factor in the maximum observation norm is `m`. -/
theorem sharp_inverse_factor {m : ℕ} (hm : 0 < m) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : UnitAddCircle, ‖x‖ ≤ C * readoutNorm m x} (m : ℝ) := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · intro x
    by_cases hm1 : m = 1
    · subst m
      simpa using unit_winding_bound x
    by_contra! h
    have hx : x ≠ 0 := by simpa [readoutNorm] using (show ¬ x = 0 from by
      rintro rfl
      simp [readoutNorm] at h)
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨hrh, hrep | hrep⟩ := radius_rep x
    · have hs := constrained_radius (show 2 ≤ m by omega) hr hrh
        (show (m : ℝ) * readoutNorm m (↑‖x‖ : UnitAddCircle) ≤ ‖x‖ by rw [← hrep]; exact h.le)
      have he := (phase_eq_iff_of_two_le (show 2 ≤ m by omega) x).2
        (Or.inr (Or.inl (hrep.trans (congrArg _ hs))))
      exact h.ne he.symm
    · have hs := constrained_radius (show 2 ≤ m by omega) hr hrh
        (show (m : ℝ) * readoutNorm m (↑‖x‖ : UnitAddCircle) ≤ ‖x‖ by
          rw [← readoutNorm_neg, ← hrep]
          exact h.le)
      have he := (phase_eq_iff_of_two_le (show 2 ≤ m by omega) x).2
        (Or.inr (Or.inr (hrep.trans (congrArg (fun r : ℝ => -(r : UnitAddCircle)) hs))))
      exact h.ne he.symm
  · intro C hC
    let x : UnitAddCircle := ↑((m : ℝ) / (2 * m + 1))
    have he : ‖x‖ = (m : ℝ) * readoutNorm m x := extremal_phase_eq hm
    obtain ⟨_, _, hl, _, _⟩ := extremal_phase_readings hm
    have hpos : 0 < readoutNorm m x :=
      (show 0 < ‖(2 * m - 1) • x‖ from hl ▸ by positivity).trans_le (le_max_left _ _)
    exact (mul_le_mul_iff_of_pos_right hpos).mp (he ▸ hC.2 x)

private theorem row_sum_cases {m u v w : ℤ} (hm : 1 ≤ m)
    (hrow : (2 * m - 1) * u + (2 * m + 1) * v + (2 * m + 3) * w = 1)
    (hcost : |u| + |v| + |w| ≤ m + 1) :
    (u + v + w = 1 ∧ w - u = -m) ∨ (u + v + w = -1 ∧ w - u = m + 1) := by
  let S := u + v + w
  let T := w - u
  have equation : (2 * m + 1) * S + 2 * T = 1 := by
    dsimp [S, T]
    linarith only [hrow]
  have parity : S = 1 - 2 * (m * S + T) := by linarith only [equation]
  have hT : - (m + 1) ≤ T ∧ T ≤ m + 1 := by
    dsimp [T]
    rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at hcost
    omega
  have hn : 0 ≤ 2 * m + 1 := by omega
  have upper : S < 3 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hn
    linarith only [this, equation, hT.1, hm]
  have lower : -3 < S := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hn
    linarith only [this, equation, hT.2, hm]
  have hS : S = 1 ∨ S = -1 := by omega
  change (S = 1 ∧ T = -m) ∨ (S = -1 ∧ T = m + 1)
  rcases hS with h | h
  · exact Or.inl ⟨h, by rw [h] at equation; linarith only [equation]⟩
  · exact Or.inr ⟨h, by rw [h] at equation; linarith only [equation]⟩

/-- With an odd index, there is a unique reconstructing row of minimum cost. -/
theorem odd_minimizing_row (h : ℕ) (u v w : ℤ) :
    ((2 * ((2 * h + 1 : ℕ) : ℤ) - 1) * u +
      (2 * ((2 * h + 1 : ℕ) : ℤ) + 1) * v +
      (2 * ((2 * h + 1 : ℕ) : ℤ) + 3) * w = 1 ∧
      |u| + |v| + |w| = (2 * h + 1 : ℕ)) ↔
      (u, v, w) = ((h : ℤ) + 1, 0, -(h : ℤ)) := by
  push_cast
  have hh : (0 : ℤ) ≤ h := by exact_mod_cast Nat.zero_le h
  constructor
  · rintro ⟨hrow, hcost⟩
    obtain ⟨hs, ht⟩ | ⟨hs, ht⟩ :=
      row_sum_cases (by omega : 1 ≤ 2 * (h : ℤ) + 1) hrow (by omega)
    · rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at hcost
      simp only [Prod.mk.injEq]
      omega
    · rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at hcost
      omega
  · intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨by ring, ?_⟩
    rw [abs_of_nonneg (by omega : 0 ≤ (h : ℤ) + 1), abs_zero, abs_neg, abs_of_nonneg hh]
    omega

/-- With a positive even index, exactly three reconstructing rows attain minimum cost. -/
theorem even_minimizing_rows {h : ℕ} (hh : 0 < h) (u v w : ℤ) :
    ((2 * ((2 * h : ℕ) : ℤ) - 1) * u +
      (2 * ((2 * h : ℕ) : ℤ) + 1) * v +
      (2 * ((2 * h : ℕ) : ℤ) + 3) * w = 1 ∧
      |u| + |v| + |w| = (2 * h + 1 : ℕ)) ↔
      (u, v, w) = ((h : ℤ), 1, -(h : ℤ)) ∨
      (u, v, w) = ((h : ℤ) + 1, -1, 1 - (h : ℤ)) ∨
      (u, v, w) = (-(h : ℤ) - 1, 0, (h : ℤ)) := by
  push_cast
  have hhZ : (1 : ℤ) ≤ h := by exact_mod_cast hh
  constructor
  · rintro ⟨hrow, hcost⟩
    obtain ⟨hs, ht⟩ | ⟨hs, ht⟩ :=
      row_sum_cases (by omega : 1 ≤ 2 * (h : ℤ)) hrow (by omega)
    · rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at hcost
      simp only [Prod.mk.injEq]
      omega
    · rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at hcost
      simp only [Prod.mk.injEq]
      omega
  · intro he
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨by ring, ?_⟩
      rw [abs_neg, abs_of_nonneg (by omega : 0 ≤ (h : ℤ)), abs_one]
      omega
    · refine ⟨by ring, ?_⟩
      rw [abs_of_nonneg (by omega : 0 ≤ (h : ℤ) + 1), abs_neg, abs_one,
        abs_of_nonpos (by omega : 1 - (h : ℤ) ≤ 0)]
      omega
    · refine ⟨by ring, ?_⟩
      rw [abs_of_nonpos (by omega : -(h : ℤ) - 1 ≤ 0), abs_zero,
        abs_of_nonneg (by omega : 0 ≤ (h : ℤ))]
      omega

private theorem row_index_congr {m n : ℕ} {u v w : ℤ} (h : m = n)
    (hrow : (2 * (n : ℤ) - 1) * u + (2 * (n : ℤ) + 1) * v + (2 * (n : ℤ) + 3) * w = 1) :
    (2 * (m : ℤ) - 1) * u + (2 * (m : ℤ) + 1) * v + (2 * (m : ℤ) + 3) * w = 1 := by
  simpa only [h] using hrow

/-- The least sum of absolute integer coefficients of a reconstructing row is
the smallest odd integer at least `m`. -/
theorem minimum_integer_row_cost {m : ℕ} (hm : 0 < m) :
    IsLeast {C : ℤ | ∃ u v w : ℤ,
      (2 * (m : ℤ) - 1) * u + (2 * (m : ℤ) + 1) * v + (2 * (m : ℤ) + 3) * w = 1 ∧
      |u| + |v| + |w| = C} (2 * ((m / 2 : ℕ) : ℤ) + 1) := by
  constructor
  · have parity : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
    obtain he | ho := parity
    · have hh : 0 < m / 2 := by omega
      obtain ⟨hrow, hcost⟩ :=
        (even_minimizing_rows hh (m / 2 : ℕ) 1 (-((m / 2 : ℕ) : ℤ))).2 (Or.inl rfl)
      refine ⟨(m / 2 : ℕ), 1, -((m / 2 : ℕ) : ℤ), ?_, ?_⟩
      · exact row_index_congr he hrow
      · exact_mod_cast hcost
    · obtain ⟨hrow, hcost⟩ := (odd_minimizing_row (m / 2) (((m / 2 : ℕ) : ℤ) + 1)
        0 (-((m / 2 : ℕ) : ℤ))).2 rfl
      refine ⟨((m / 2 : ℕ) : ℤ) + 1, 0, -((m / 2 : ℕ) : ℤ), ?_, ?_⟩
      · exact row_index_congr ho hrow
      · exact_mod_cast hcost
  · rintro C ⟨u, v, w, hrow, rfl⟩
    have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have large : (m : ℤ) ≤ |u| + |v| + |w| := by
      by_contra! h
      obtain ⟨_, ht⟩ | ⟨_, ht⟩ := row_sum_cases hmZ hrow (by omega)
      all_goals
        rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at h
        omega
    have hparity : (|u| + |v| + |w|) % 2 = 1 := by
      have hsum : u + v + w = 1 - 2 * ((m : ℤ) * (u + v + w) + w - u) := by
        linarith only [hrow]
      rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
      omega
    have hdiv : ((m / 2 : ℕ) : ℤ) = (m : ℤ) / 2 := by omega
    rw [hdiv]
    omega

end D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
