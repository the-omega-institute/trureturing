/- GID: D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourRowCommonWidthShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four is the least positive common eventual width shift for four-row covers. -/
import D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift

/-! The integral radius-two optimum clears the even-floor obstruction at radius four. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FourRowCommonWidthShift

open Finset Set
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift

private theorem grid_step_four {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))) (hM : M.Nonempty)
    (hm : M.card ≤ 4) (hA : (signFamily L R D).Nonempty)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ M, U ⊆ S) :
    ∀ j : ℕ, gridLevel (signFamily L R D) hA (2 * j + 4) =
      gridLevel (signFamily L R D) hA (2 * j) + gridLevel (signFamily L R D) hA 4 := by
  classical
  obtain ⟨hA₂, ⟨x, hx, hxmax⟩, hcert⟩ :=
    rectangle_even_radius L R D 2 e M hM hm (by decide) hsub hcover
  obtain ⟨_, _, hgap⟩ := hcert x hx hxmax
  obtain ⟨z, hz⟩ : ∃ z : ℤ, x none = z := by
    rcases hgap with exactGrid | oneLoss
    · exact ⟨gridLevel (signFamily L R D) hA₂ 2, exactGrid.1⟩
    · exact ⟨gridLevel (signFamily L R D) hA₂ 2 + 1, by push_cast; exact oneLoss.1⟩
  let P := gridLevel (signFamily L R D) hA
  have floorLaw (j : ℕ) : P (2 * j) = 2 * ⌊(j : ℝ) * (x none / 2)⌋ := by
    by_cases hj : 0 < j
    · obtain ⟨_, y, hy, hymax, hyFloor, _⟩ :=
        rectangle_even_floor L R D (2 * j) e M hM (hm.trans (by decide)) (by omega) hsub hcover
      have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
      have hxScaled := (even_scale M j hj x).mpr (mem_extremePoints_iff_left.mp hx).1
      have hyDiv := (even_scale M j hj (fun o => y o / (j : ℝ))).mp (by
        simp only [mul_div_cancel₀ _ hjR.ne']
        exact (mem_extremePoints_iff_left.mp hy).1)
      have hLower := hymax _ hxScaled
      have hUpper := (div_le_iff₀ hjR).mp (hxmax _ hyDiv)
      change (j : ℝ) * x none ≤ y none at hLower
      have hScore : y none = (j : ℝ) * x none := le_antisymm (by simpa [mul_comm] using hUpper) hLower
      change P (2 * j) = 2 * ⌊y none / 2⌋ at hyFloor
      rw [hyFloor, hScore, mul_div_assoc]
    · have hjZero : j = 0 := by omega
      subst j
      simp only [mul_zero, Nat.cast_zero, zero_mul, Int.floor_zero]
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
        (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin _ hA (r := 0))))
      have hb := probeMin_bound _ hA (signFamily_coeff L R D) t
      rw [ht] at hb
      change |P 0| ≤ _ at hb
      simpa only [Int.natCast_zero, zero_mul, mul_zero, abs_nonpos_iff] using hb
  have hFour := floorLaw 2
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at hFour
  have hCast : (2 : ℝ) * (x none / 2) = (z : ℝ) := by linarith only [hz]
  rw [hCast, Int.floor_intCast] at hFour
  intro j
  change P (2 * j + 4) = P (2 * j) + P 4
  rw [show 2 * j + 4 = 2 * (j + 2) by omega, floorLaw, floorLaw, hFour]
  push_cast
  rw [add_mul, hCast, Int.floor_add_intCast]
  ring

open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime

/-- A shift by four has one gain at every positive odd width and every width
at or above the dimension-only bound. -/
theorem common_step_four {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (hM : M.Nonempty) (hm : M.card ≤ 4)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ M, U ⊆ S) :
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      ∃ a : ℤ,
        (∀ j : ℕ, (N (2 * j + 1 + 4) : ℤ) = N (2 * j + 1) + a) ∧
        ∀ w ≥ 3 * (bilateralAxes L R).card *
          denominatorBound ((bilateralAxes L R).card + 1) + 1,
          (N (w + 4) : ℤ) = N w + a := by
  classical
  obtain ⟨N, hN, b, hOddTwelve, hTailTwelve⟩ :=
    common_step_twelve L R D e hk M hM (hm.trans (by decide)) hsub hcover
  obtain ⟨hA, _, _⟩ := rectangle_even_radius L R D 2 e M hM hm (by decide) hsub hcover
  let A := signFamily L R D
  let P := gridLevel A hA
  let a : ℤ := (N 5 : ℤ) - N 1
  have hGrid := grid_step_four L R D e M hM hm hA hsub hcover
  have hTick (r : ℕ) : 2 * (N (r + 1) : ℤ) =
      2 * ((r : ℤ) + 1) * D - (bilateralAxes L R).card * (r : ℤ) + P r :=
    least_tick_grid_identity L R D r _ hk hA (hN _ (by omega)).1 (hN _ (by omega)).2
  have hDiff (r : ℕ) : 2 * (N (r + 1 + 4) : ℤ) - 2 * (N (r + 1) : ℤ) =
      4 * (2 * (D : ℤ) - (bilateralAxes L R).card) + P (r + 4) - P r := by
    have h := hTick r
    have hNext := hTick (r + 4)
    rw [show r + 4 + 1 = r + 1 + 4 by omega] at hNext
    push_cast at hNext
    linarith only [h, hNext]
  have hGain : 2 * a = 4 * (2 * (D : ℤ) - (bilateralAxes L R).card) + P 4 := by
    have h := hDiff 0
    have hZero := hGrid 0
    change P (2 * 0 + 4) = P (2 * 0) + P 4 at hZero
    norm_num at h hZero
    dsimp [a]
    omega
  have hOdd (j : ℕ) : (N (2 * j + 1 + 4) : ℤ) = N (2 * j + 1) + a := by
    have h := hDiff (2 * j)
    have hStep : P (2 * j + 4) = P (2 * j) + P 4 := hGrid j
    omega
  have hGainTwelve : b = 3 * a := by
    have h0 := hOdd 0
    have h2 := hOdd 2
    have h4 := hOdd 4
    have h12 := hOddTwelve 0
    norm_num at h0 h2 h4 h12
    omega
  have hAdvanceGrid (r : ℕ) : P r + P 4 ≤ P (r + 4) := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := 4))))
    change probeMin A hA t = P 4 at ht
    apply grid_shift A hA r 4 (P 4) t
    intro σ hσ
    rw [← ht]
    exact probeMin_le_dot A hA t hσ
  have hAdvance (w : ℕ) (hw : 0 < w) : (N w : ℤ) + a ≤ N (w + 4) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    have h := hDiff r
    have hGrid := hAdvanceGrid r
    change (N (r + 1) : ℤ) + a ≤ N (r + 1 + 4)
    omega
  refine ⟨N, hN, a, hOdd, fun w hw => ?_⟩
  have hwPos : 0 < w := by omega
  have hFirst := hAdvance w hwPos
  have hSecond := hAdvance (w + 4) (by omega)
  have hThird := hAdvance (w + 8) (by omega)
  rw [show w + 4 + 4 = w + 8 by omega] at hSecond
  rw [show w + 8 + 4 = w + 12 by omega] at hThird
  have hFull := hTailTwelve w hw
  omega

/-- Width shifts that work eventually on every rectangle with a nonempty
inclusion cover by at most four feasible positive rows. -/
def IsFourRowCommonWidthShift (q : ℕ) : Prop :=
  ∀ (d k : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))),
    (bilateralAxes L R).card ≤ D →
    M.Nonempty → M.card ≤ 4 →
    M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet →
    (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) →
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      ∃ a : ℤ, ∃ K : ℕ, ∀ w ≥ K, (N (w + q) : ℤ) = N w + a

open D5.S3.Combinatorics.Polycubes.FourPatternIncidence

theorem common_width_shift_iff (q : ℕ) :
    IsFourRowCommonWidthShift q ↔ ∃ n : ℕ, q = 4 * n := by
  change IsFourRowCommonWidthShift q ↔ 4 ∣ q
  constructor
  · intro h
    let left : Fin 4 → ℕ := fun _ => 1
    let right : Fin 4 → ℕ := Fin.cons 3 (fun _ : Fin 3 => 2)
    let axes : Fin 4 ≃ Axis left right :=
      { toFun i := ⟨i, by fin_cases i <;> decide⟩
        invFun := Subtype.val
        left_inv _ := rfl
        right_inv _ := rfl }
    obtain ⟨N, hN, g, K, hStep⟩ := h 4 4 left right 7 axes FourPatterns.starAndTriple
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact star_step_dvd N hN q g ⟨K, hStep⟩
  · rintro ⟨m, rfl⟩ d k L R D e M hk hM hm hsub hcover
    obtain ⟨N, hN, a, _, hStep⟩ := common_step_four L R D e hk M hM hm hsub hcover
    refine ⟨N, hN, (m : ℤ) * a, 3 * (bilateralAxes L R).card *
      denominatorBound ((bilateralAxes L R).card + 1) + 1, fun w hw => ?_⟩
    rw [Nat.mul_comm 4 m]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hStep _ (by omega), ih, Nat.cast_succ]
      ring

end D5.S3.Combinatorics.Polycubes.FourRowCommonWidthShift
