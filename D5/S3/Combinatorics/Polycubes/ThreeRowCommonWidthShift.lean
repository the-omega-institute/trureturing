/- GID: D5/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two is the least positive common eventual width shift for three-row covers. -/
import D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
import D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift
import D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius

open Finset Set
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius

/-! A three-row inclusion cover makes the even-radius grouped optimum attainable. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift

private theorem three_row_attainment {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))) (hM : M.Nonempty)
    (hm : M.card ≤ 3) (hr : r % 2 = 0) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        x none = (gridLevel (signFamily L R D) hS r : ℝ) ∧
        ∃ z : mixed M → ℤ, ∀ i, x (some i) = 2 * (z i : ℝ) := by
  classical
  intro F hsub hcover a c lo hi K
  obtain ⟨hS, ⟨x, hx, hxmax⟩, hcert⟩ :=
    rectangle_even_radius L R D r e M hM (hm.trans (by decide)) hr hsub hcover
  obtain ⟨z, hz, even | loss⟩ := hcert x hx hxmax
  · refine ⟨hS, x, hx, hxmax, even.1, fun i => z i / 2, fun i => ?_⟩
    rw [hz]
    exact_mod_cast (show z i = 2 * (z i / 2) by have := even.2 i; omega)
  · have hnecessary := tight_rows_outnumber_interior lo hi
        (fun j i => (a j i : ℝ)) (fun j => (c j : ℝ)) x hx
    have hbound : Fintype.card {j : M // x none = c j + ∑ i, a j i * x (some i)} ≤ M.card := by
      simpa using (Fintype.card_le_of_injective (Subtype.val :
        {j : M // x none = c j + ∑ i, a j i * x (some i)} → M) Subtype.val_injective)
    have hinterior : Fintype.card (interiorAxes lo hi x) = 3 := loss.2.1
    omega


open D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift

private theorem three_row_grid {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))) (hM : M.Nonempty) (hm : M.card ≤ 3)
    (hA : (signFamily L R D).Nonempty)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) (j : ℕ) :
    gridLevel (signFamily L R D) hA (2 * j) = j * gridLevel (signFamily L R D) hA 2 := by
  classical
  by_cases hj : 0 < j
  · obtain ⟨hA₂, x, hx, hxmax, hxval, _⟩ :=
      three_row_attainment L R D 2 e M hM hm (by decide) hsub hcover
    obtain ⟨hAj, y, hy, hymax, hyval, _⟩ :=
      three_row_attainment L R D (2*j) e M hM hm (by omega) hsub hcover
    have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
    have hscale := (even_scale M j hj x).mpr (mem_extremePoints_iff_left.mp hx).1
    have hdiv := (even_scale M j hj (fun o => y o / (j : ℝ))).mp (by
      simp only [mul_div_cancel₀ _ hjR.ne']
      exact (mem_extremePoints_iff_left.mp hy).1)
    have h1 := hymax _ hscale
    have h2 := (div_le_iff₀ hjR).mp (hxmax _ hdiv)
    change (j : ℝ) * x none ≤ y none at h1
    have hopt : y none = (j : ℝ) * x none := le_antisymm (by simpa [mul_comm] using h2) h1
    rw [hyval, hxval] at hopt
    exact_mod_cast hopt
  · have hj0 : j = 0 := by omega
    subst j
    simp only [mul_zero, Nat.cast_zero, zero_mul]
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin _ hA (r := 0))))
    have hb := probeMin_bound _ hA (signFamily_coeff L R D) t
    rw [ht] at hb
    change |gridLevel (signFamily L R D) hA 0| ≤ _ at hb
    simpa only [Int.natCast_zero, zero_mul, abs_nonpos_iff] using hb

open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime

/-- A positive shift by two has the same gain on the positive odd widths and
on all widths beyond the dimension-only bound. -/
theorem common_step_two {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (hM : M.Nonempty) (hm : M.card ≤ 3)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ M, U ⊆ S) :
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      ∃ a : ℤ,
        (∀ m : ℕ, (N (2 * m + 1 + 2) : ℤ) = N (2 * m + 1) + a) ∧
        ∀ w ≥ 3 * (bilateralAxes L R).card *
          denominatorBound ((bilateralAxes L R).card + 1) + 1,
          (N (w + 2) : ℤ) = N w + a := by
  classical
  obtain ⟨N, hN, b, hodd12, hstep12⟩ := common_step_twelve L R D e hk M hM
    (hm.trans (by decide)) hsub hcover
  obtain ⟨hA, _, _, _, _, _⟩ := three_row_attainment L R D 2 e M hM hm (by decide) hsub hcover
  let A := signFamily L R D
  let P := gridLevel A hA
  let K := 3 * (bilateralAxes L R).card *
    denominatorBound ((bilateralAxes L R).card + 1)
  have hP (j : ℕ) : P (2*j) = j * P 2 :=
    three_row_grid L R D e M hM hm hA hsub hcover j
  have htick (r : ℕ) : 2 * (N (r+1) : ℤ) =
      2 * ((r : ℤ) + 1) * D - (bilateralAxes L R).card * (r : ℤ) + P r := by
    apply least_tick_grid_identity L R D r _ hk hA (hN _ (by omega)).1 (hN _ (by omega)).2
  let a := (N 3 : ℤ) - N 1
  have hg : 2*a = 2 * (2 * (D : ℤ) - (bilateralAxes L R).card) + P 2 := by
    have h0 := htick 0
    have h2 := htick 2
    have hz : P 0 = 0 := by simpa using hP 0
    norm_num at h0 h2
    rw [hz] at h0
    dsimp [a]
    linarith only [h0, h2]
  have hadvance (r : ℕ) : P r + P 2 ≤ P (r+2) := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := 2))))
    change probeMin A hA t = P 2 at ht
    apply grid_shift A hA r 2 (P 2) t
    intro σ hσ
    rw [← ht]
    exact probeMin_le_dot A hA t hσ
  have htickDiff (r s : ℕ) :
      2 * (N (r+1+s) : ℤ) - 2 * (N (r+1) : ℤ) =
      (s : ℤ) * (2 * (D : ℤ) - (bilateralAxes L R).card) + P (r+s) - P r := by
    have hr := htick r
    have hrs := htick (r+s)
    rw [show r+s+1 = r+1+s by omega] at hrs
    push_cast at hrs
    linarith only [hr, hrs]
  have hodd (j : ℕ) : (N (2*j+1+2) : ℤ) = N (2*j+1) + a := by
    have h := htickDiff (2*j) 2
    rw [show 2*j+2 = 2*(j+1) by omega, hP, hP] at h
    push_cast at h
    linarith only [h, hg]
  have gains : b = 6*a := by
    have h := htickDiff 0 12
    have hP12 : P 12 = 6 * P 2 := by simpa using hP 6
    have hP0 : P 0 = 0 := by simpa using hP 0
    rw [show (0 : ℕ)+12 = 12 by decide, hP12, hP0] at h
    have hb := hodd12 0
    norm_num at h hb
    linarith only [h, hb, hg]
  let f (r : ℕ) : ℝ := 2 * (N (r+1) : ℝ) - (a : ℝ) * r
  have hperiod (r : ℕ) (hr : K ≤ r) : f (r+12) = f r := by
    have hb := hstep12 (r+1) (by dsimp [K] at hr; omega)
    rw [gains] at hb
    have hbR : (N (r+1+12) : ℝ) = N (r+1) + 6 * (a : ℝ) := by exact_mod_cast hb
    dsimp [f]
    rw [show r+12+1 = r+1+12 by omega, hbR]
    push_cast
    ring
  have hmono (r : ℕ) : f r ≤ f (r+2) := by
    have h := htickDiff r 2
    have h' := hadvance r
    have hn : (N (r+1) : ℤ) + a ≤ N (r+1+2) := by omega
    have hnR : (N (r+1) : ℝ) + (a : ℝ) ≤ N (r+1+2) := by exact_mod_cast hn
    dsimp [f]
    rw [show r+2+1 = r+1+2 by omega]
    push_cast
    linarith only [hnR]
  refine ⟨N, hN, a, hodd, fun w hw => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  have h := constant_under_certified_step f (q := 12) (p := 2) (K := K)
    (by decide) hperiod hmono r (by dsimp [K]; omega)
  dsimp [f] at h
  rw [show r+2+1 = r+1+2 by omega] at h
  push_cast at h
  have he : (N (r+1+2) : ℝ) = N (r+1) + (a : ℝ) := by linarith only [h]
  exact_mod_cast he

open D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset

/-- A width shift that works eventually for every rectangle in this class. -/
def IsThreeRowCommonWidthShift (q : ℕ) : Prop :=
  ∀ (d k : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))),
    (bilateralAxes L R).card ≤ D →
    M.Nonempty → M.card ≤ 3 →
    M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet →
    (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) →
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      ∃ a : ℤ, ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℤ) = N w + a

private def starLeft : Fin 3 → ℕ := fun _ => 1
private def starRight : Fin 3 → ℕ := Fin.cons 3 (fun _ : Fin 2 => 2)
private def starAxes : Fin 3 ≃ Axis starLeft starRight where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
private def starRows : Finset (Finset (Fin 3)) := {{0},{1,2}}

theorem common_width_shift_iff (q : ℕ) : IsThreeRowCommonWidthShift q ↔ 2 ∣ q := by
  constructor
  · intro h
    by_cases hq : 0 < q
    · obtain ⟨N, hN, g, K, hstep⟩ := h 3 3 starLeft starRight 5 starAxes starRows
        (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨_, F, hF, _, _, hclass⟩ := explicit_family_profile (m := 2) (by decide)
      have hF' (w : ℕ) (hw : 0 < w) :
          AttainableBy starLeft starRight w 5 (F w) ∧
          ∀ n, AttainableBy starLeft starRight w 5 n → F w ≤ n := hF w hw
      have heq (w : ℕ) (hw : 0 < w) : N w = F w :=
        le_antisymm ((hN w hw).2 _ (hF' w hw).1) ((hF' w hw).2 _ (hN w hw).1)
      have hstep' (w : ℕ) (hw : K+1 ≤ w) : (F (w+q) : ℤ) = F w + g := by
        rw [← heq w (by omega), ← heq (w+q) (by omega)]
        exact hstep w (by omega)
      have hpos : 0 ≤ g := by
        by_contra! hgneg
        have hiter (j : ℕ) : (F (K+1+j*q) : ℤ) = F (K+1) + (j : ℤ)*g := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [Nat.succ_mul, ← Nat.add_assoc, hstep' _ (by omega), ih, Nat.cast_succ]
            ring
        have hj := hiter (F (K+1)+1)
        have hg : g ≤ -1 := by omega
        have hmul := mul_le_mul_of_nonneg_left hg (show (0 : ℤ) ≤ ((F (K+1)+1 : ℕ) : ℤ) by positivity)
        push_cast at hj hmul
        nlinarith only [hj, hmul, (show (0 : ℤ) ≤ F (K+1+(F (K+1)+1)*q) by positivity)]
      have hstepNat (w : ℕ) (hw : K+1 ≤ w) : F (w+q) = F w + g.toNat := by
        have hh := hstep' w hw
        omega
      have hdiv := ((hclass q (K+1) g.toNat hq (by omega)).mp hstepNat).1
      rw [ite_eq_right (by decide : ¬ Odd (2 : ℕ))] at hdiv
      exact hdiv
    · have : q = 0 := by omega
      simp [this]
  · rintro ⟨m, rfl⟩ d k L R D e M hk hM hm hsub hcover
    obtain ⟨N, hN, a, _, hstep⟩ := common_step_two L R D e hk M hM hm hsub hcover
    refine ⟨N, hN, (m : ℤ) * a, 3 * (bilateralAxes L R).card *
    denominatorBound ((bilateralAxes L R).card + 1) + 1, fun w hw => ?_⟩
    rw [Nat.mul_comm 2 m]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hstep _ (by omega), ih, Nat.cast_succ]
      ring

end D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift
