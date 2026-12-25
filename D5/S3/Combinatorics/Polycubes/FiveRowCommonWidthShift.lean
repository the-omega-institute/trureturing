/- GID: D5/S3/Combinatorics/Polycubes/FiveRowCommonWidthShift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowCommonWidthShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Twelve is the least positive common width shift for five-row covers. -/
import D5.S3.Combinatorics.Polycubes.FamilyFillParity
import D5.S3.Combinatorics.Polycubes.FourPatternIncidence
import D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum
import D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius
import D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
import D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

/-! Even-radius scores give a common exact increment and two sharp necessity witnesses. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift

open Finset
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private def offset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (r : ℕ) (S : M) : ℤ :=
  ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W

private def scoreBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (r : ℕ) : Set (Option (mixed M) → ℝ) :=
  boundedScore (fun i => low M r i.val) (fun i => high M r i.val)
    (fun j i => coefficient j.val i.val) (fun j => offset M r j)

private theorem even_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Finset (Finset ι))
    (m : ℕ) (hm : 0 < m) (x : Option (mixed M) → ℝ) :
    (fun o => (m : ℝ) * x o) ∈ scoreBox M (2 * m) ↔ x ∈ scoreBox M 2 := by
  let t : ℝ := (m : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : (2 * m) % 2 = 0 := by omega
  have hlo (W : Finset (Finset ι)) : low M (2 * m) W = 0 := by simp [low, hr]
  have hlotwo (W : Finset (Finset ι)) : low M 2 W = 0 := by simp [low]
  have hhi (W : Finset (Finset ι)) :
      (high M (2 * m) W : ℝ) = t * (high M 2 W : ℝ) := by
    simp [high, t]
    ring
  have hfixed (W : Finset (Finset ι)) :
      (fixedValue M (2 * m) W : ℝ) = t * (fixedValue M 2 W : ℝ) := by
    by_cases hW : W = M
    · simpa [fixedValue, hW] using hhi W
    · simp [fixedValue, hW, hlo, hlotwo]
  have hoffset (j : M) : (offset M (2 * m) j : ℝ) = t * (offset M 2 j : ℝ) := by
    simp only [offset, Int.cast_sum, Int.cast_mul, hfixed, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hrow (j : M) :
      (offset M (2 * m) j : ℝ) +
          (∑ i : mixed M, (coefficient j.val i.val : ℝ) * (t * x (some i))) =
        t * ((offset M 2 j : ℝ) + ∑ i : mixed M, (coefficient j.val i.val : ℝ) * x (some i)) := by
    rw [hoffset, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change (fun o => t * x o) ∈ scoreBox M (2 * m) ↔ x ∈ scoreBox M 2
  simp only [scoreBox, boundedScore, Set.mem_ofPred_eq, Set.mem_Icc, hlo, hlotwo,
    Int.cast_zero, hhi, hrow, mul_nonneg_iff_of_pos_left ht, mul_le_mul_iff_of_pos_left ht]

open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.ConvexFillRate

private theorem even_radius_grid_shift_twelve {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))) (hM : M.Nonempty) (hm : M.card ≤ 5)
    (hS : (signFamily L R D).Nonempty)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ M, U ⊆ S) :
    ∀ m : ℕ,
      gridLevel (signFamily L R D) hS (2 * m + 12) =
        gridLevel (signFamily L R D) hS (2 * m) + gridLevel (signFamily L R D) hS 12 := by
  obtain ⟨hA, x, hx, hmax, _, hgap⟩ :=
    rectangle_even_floor L R D 2 e M hM hm (by decide) hsub hcover
  have hx' : x ∈ (scoreBox M 2).extremePoints ℝ := hx
  let z := gridLevel (signFamily L R D) hA 2
  change x none - (z : ℝ) = 0 ∨ x none - (z : ℝ) = 2 / 3 ∨ x none - (z : ℝ) = 1 ∨
    x none - (z : ℝ) = 4 / 3 at hgap
  obtain ⟨gain, hgain⟩ : ∃ gain : ℤ, (6 : ℝ) * (x none / 2) = (gain : ℝ) := by
    rcases hgap with h | h | h | h
    · refine ⟨3 * z, ?_⟩
      push_cast
      linarith only [h]
    · refine ⟨3 * z + 2, ?_⟩
      push_cast
      linarith only [h]
    · refine ⟨3 * z + 3, ?_⟩
      push_cast
      linarith only [h]
    · refine ⟨3 * z + 4, ?_⟩
      push_cast
      linarith only [h]
  have hscale (m : ℕ) : gridLevel (signFamily L R D) hS (2 * m) =
      2 * ⌊(m : ℝ) * (x none / 2)⌋ := by
    by_cases hm0 : m = 0
    · subst m
      have hgrid0 : gridLevel (signFamily L R D) hS 0 = 0 := by
        have hmem := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin _ hS (r := 0)))
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
        have hbound := probeMin_bound _ hS (signFamily_coeff _ _ _) u
        rw [hu] at hbound
        change |gridLevel (signFamily L R D) hS 0| ≤ _ at hbound
        simpa only [Int.natCast_zero, zero_mul, mul_zero, abs_nonpos_iff] using hbound
      simpa using hgrid0
    have hmpos : 0 < m := by omega
    have hr : (2 * m) % 2 = 0 := by omega
    obtain ⟨_, y, hy, hymax, hyP, _⟩ := rectangle_even_floor L R D (2 * m) e M hM hm hr
      hsub hcover
    have hy' : y ∈ (scoreBox M (2 * m)).extremePoints ℝ := hy
    have ht : 0 < (m : ℝ) := by positivity
    have hx_scaled : (fun o => (m : ℝ) * x o) ∈ scoreBox M (2 * m) :=
      (even_scale M m hmpos x).mpr (mem_extremePoints_iff_left.mp hx').1
    have hy_div_scaled : (fun o => (m : ℝ) * (y o / (m : ℝ))) ∈ scoreBox M (2 * m) := by
      have hf : (fun o => (m : ℝ) * (y o / (m : ℝ))) = y := by
        ext o
        field_simp
      rw [hf]
      exact (mem_extremePoints_iff_left.mp hy').1
    have hy_div : (fun o => y o / (m : ℝ)) ∈ scoreBox M 2 :=
      (even_scale M m hmpos (fun o => y o / (m : ℝ))).mp hy_div_scaled
    have hupper : y none ≤ (m : ℝ) * x none := by
      simpa only [mul_comm] using (div_le_iff₀ ht).mp (hmax _ hy_div)
    have hscore : y none = (m : ℝ) * x none := le_antisymm hupper (hymax _ hx_scaled)
    change gridLevel (signFamily L R D) hS (2 * m) = 2 * ⌊y none / 2⌋ at hyP
    rw [hyP, hscore, mul_div_assoc]
  intro m
  have h12 := hscale 6
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at h12
  rw [hgain, Int.floor_intCast] at h12
  rw [show 2 * m + 12 = 2 * (m + 6) by omega, hscale, hscale, h12]
  push_cast
  rw [add_mul, hgain, Int.floor_add_intCast]
  ring

open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

private theorem transfer_period_from_ray (F : ℕ → ℤ) (p q K : ℕ) (a b : ℤ) (hp : 0 < p) (hq : 0 < q)
    (advance : ∀ w > 0, F w + a ≤ F (w + p))
    (ray : ∀ m : ℕ, F (1 + m * p) = F 1 + (m : ℤ) * a)
    (eventual : ∀ w ≥ K, F (w + q) = F w + b) :
    ∀ w ≥ K, 0 < w → F (w + p) = F w + a := by
  have lower (w m : ℕ) (hw : 0 < w) : F w + (m : ℤ) * a ≤ F (w + m * p) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add ih (le_refl a)).trans (advance (w + m * p) (by omega))
  have repeatStep (w m : ℕ) (hw : K ≤ w) : F (w + m * q) = F w + (m : ℤ) * b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, eventual _ (by omega), ih, Nat.cast_succ]
      ring
  have rate : (p : ℤ) * b = (q : ℤ) * a := by
    let m := K + 1
    have hm : K ≤ 1 + m * p := by
      have h := Nat.mul_le_mul_left m (show 1 ≤ p by omega)
      simpa [m] using (show K ≤ 1 + m * p by omega)
    have h := repeatStep (1 + m * p) p hm
    rw [Nat.mul_comm p q, Nat.add_assoc, ← Nat.add_mul, ray, ray, Nat.cast_add] at h
    linarith only [h]
  intro w hw hwpos
  have upper := repeatStep w p (by omega)
  have tail := lower (w + p) (q - 1) (by omega)
  have endpoint : w + p + (q - 1) * p = w + p * q := by
    rw [Nat.mul_comm p q, Nat.add_assoc]
    congr 1
    calc
      p + (q - 1) * p = (1 + (q - 1)) * p := by rw [Nat.add_mul, one_mul]
      _ = q * p := by congr 1; omega
  rw [endpoint, upper, rate, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at tail
  exact le_antisymm (by linarith only [tail]) (advance w (by omega))

open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime

/-- The shift of twelve widths already repeats at positive odd widths and
at every width beyond the dimension-only onset. -/
theorem common_step_twelve {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (hM : M.Nonempty) (hm : M.card ≤ 5)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ M, U ⊆ S) :
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      ∃ a : ℤ,
        (∀ m : ℕ, (N (2 * m + 1 + 12) : ℤ) = N (2 * m + 1) + a) ∧
        ∀ w ≥ 3 * (bilateralAxes L R).card *
          denominatorBound ((bilateralAxes L R).card + 1) + 1,
          (N (w + 12) : ℤ) = N w + a := by
  classical
  let b := (bilateralAxes L R).card
  let B := denominatorBound (b + 1)
  let Q := 2 * B
  let K := 3 * b * B + 1
  obtain ⟨hA, _, _, _, hP12, _⟩ := rectangle_even_floor L R D 12 e M hM hm
    (by decide) hsub hcover
  have hne : (feasibleVectors L R D).Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨σ, hσ, _⟩ := mem_signFamily.mp ha
    exact ⟨signVector L R σ, σ, hσ, rfl⟩
  obtain ⟨hq, _, v, _, _, N, hN, _, hperiod⟩ := effective_optimal_fill_period L R D hk hne
  change 0 < Q at hq
  let A := signFamily L R D
  let P := gridLevel A hA
  let G (r : ℕ) : ℤ := 2 * ((r : ℤ) + 1) * D + P r - (b : ℤ) * r
  let F (w : ℕ) : ℤ := N w
  let s : ℤ := P 12 / 2
  have hs : P 12 = 2 * s := by dsimp [s, P, A]; omega
  let a : ℤ := 6 * (2 * (D : ℤ) - b) + s
  have shiftP (r : ℕ) : P r + P 12 ≤ P (r + 12) := by
    have hm := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := 12)))
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
    apply grid_shift A hA r 12 (P 12) t
    intro σ hσ
    change probeMin A hA t = P 12 at ht
    rw [← ht]
    exact probeMin_le_dot A hA t hσ
  have first_tick (r : ℕ) : 2 * F (r+1) = G r := by
    have h := least_tick_grid_identity L R D r _ hk hA (hN _ (by omega)).1 (hN _ (by omega)).2
    dsimp [F, G, b, P, A]
    linarith only [h]
  have increase (w : ℕ) (hw : 0 < w) : F w + a ≤ F (w+12) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    have hG : G r + 2 * a ≤ G (r+12) := by
      have h := shiftP r
      rw [hs] at h
      dsimp [G, a]
      linarith only [h]
    have hfirst := first_tick r
    have hnext := first_tick (r+12)
    rw [show r+12+1 = r.succ+12 by omega] at hnext
    change F (r+1) + a ≤ F (r.succ+12)
    omega
  have odd_step (m : ℕ) : F (2 * m + 1 + 12) = F (2 * m + 1) + a := by
    have hstep := even_radius_grid_shift_twelve L R D e M hM hm hA hsub hcover m
    change P (2 * m + 12) = P (2 * m) + P 12 at hstep
    have hG : G (2 * m + 12) = G (2 * m) + 2 * a := by
      simp only [G, hstep, hs, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, a]
      ring
    have h₁ := first_tick (2 * m)
    have h₂ := first_tick (2 * m + 12)
    rw [hG, show 2 * m + 12 + 1 = 2 * m + 1 + 12 by omega] at h₂
    omega
  have rayF (n : ℕ) : F (1+n*12) = F 1 + (n : ℤ) * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := odd_step (n*6)
      rw [show 2 * (n*6) + 1 = 1+n*12 by omega] at h
      rw [Nat.succ_mul, ← Nat.add_assoc, h, ih, Nat.cast_succ]
      ring
  let C : ℝ := (Q : ℝ) * ((D : ℝ) - b/2 + l1Norm v/2)
  change ∀ w ≥ K, (N (w+Q) : ℝ) = (N w : ℝ) + C at hperiod
  let gain : ℤ := F (K+Q) - F K
  have gain_cast : (gain : ℝ) = C := by
    dsimp [gain, F]
    push_cast
    linarith only [hperiod K le_rfl]
  have known (w : ℕ) (hw : K ≤ w) : F (w+Q) = F w + gain := by
    have h := hperiod w hw
    rw [← gain_cast] at h
    exact_mod_cast h
  refine ⟨N, hN, a, odd_step, fun w hw => ?_⟩
  have hK : 0 < K := by dsimp [K]; omega
  exact transfer_period_from_ray F 12 Q K a gain (by decide) hq increase rayF known w hw (by omega)

open D5.S3.Combinatorics.Polycubes.FourPatternIncidence
open D5.S3.Combinatorics.Polycubes.FamilyFillParity

private def L : Fin 4 → ℕ := fun _ => 1
private def R : Fin 4 → ℕ := Fin.cons 3 (fun _ : Fin 3 => 2)
private def axes : Fin 4 ≃ Axis L R where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev M := FourPatterns.starAndTriple

private def IsFirstTick {d : ℕ} (L R : Fin d → ℕ) (D : ℕ) (N : ℕ → ℕ) : Prop :=
  ∀ w > 0, AttainableBy L R w D (N w) ∧ ∀ n, AttainableBy L R w D n → N w ≤ n

private theorem gain_from_tick_ray (N : ℕ → ℕ) (p : ℕ) (hp : 0 < p)
    (initial gain : ℤ) (ray : ∀ m : ℕ, (N (1 + m*p) : ℤ) = initial + (m : ℤ)*gain)
    (q : ℕ) (c : ℤ) (hstep : ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℤ) = N w + c) :
    (p : ℤ)*c = (q : ℤ)*gain := by
  obtain ⟨K, hK⟩ := hstep
  have repeatStep (w m : ℕ) (hw : K ≤ w) : (N (w+m*q) : ℤ) = N w + (m : ℤ)*c := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hK _ (by omega), ih, Nat.cast_succ]
      ring
  let m := K+1
  have hm : K ≤ 1+m*p := by
    have h := Nat.mul_le_mul_left m (show 1 ≤ p from hp)
    simp only [Nat.mul_one] at h
    dsimp [m] at h ⊢
    omega
  have h := repeatStep (1+m*p) p hm
  rw [Nat.mul_comm p q, Nat.add_assoc, ← Nat.add_mul, ray, ray, Nat.cast_add] at h
  push_cast at h
  change (p : ℤ)*c = (q : ℤ)*gain
  linarith only [h]

private theorem gain_from_score_ray {d : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes L R).card ≤ D) (hA : (signFamily L R D).Nonempty)
    (N : ℕ → ℕ) (hN : IsFirstTick L R D N)
    (u : ℕ) (hu : 0 < u) (s : ℤ)
    (hP : ∀ m : ℕ, gridLevel (signFamily L R D) hA (m * (2*u)) = 2 * (m : ℤ) * s)
    (q : ℕ) (c : ℤ) (hstep : ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℤ) = N w + c) :
    (2*(u : ℤ)) * c = (q : ℤ) * ((u : ℤ) * (2 * (D : ℤ) - (bilateralAxes L R).card) + s) := by
  let b := (bilateralAxes L R).card
  let gain : ℤ := (u : ℤ) * (2 * (D : ℤ) - b) + s
  have ray (m : ℕ) : (N (1 + m * (2*u)) : ℤ) = (D : ℤ) + (m : ℤ) * gain := by
    let r := m * (2*u)
    have hmin : 0 < r+1 := by omega
    have h := least_tick_grid_identity L R D r _ hk hA (hN _ hmin).1 (hN _ hmin).2
    change 2 * (N (r+1) : ℤ) = 2 * ((r : ℤ)+1) * D - (b : ℤ) * r +
      gridLevel (signFamily L R D) hA r at h
    have hG : (2 : ℤ) * ((r : ℤ)+1) * D - b * r + gridLevel (signFamily L R D) hA r =
        2 * ((D : ℤ) + (m : ℤ) * gain) := by
      dsimp [r, gain]
      rw [hP]
      ring
    rw [hG, Nat.add_comm r 1] at h
    change (N (1 + r) : ℤ) = (D : ℤ) + (m : ℤ) * gain
    omega
  have h := gain_from_tick_ray N (2*u) (by omega) D gain ray q c hstep
  push_cast at h
  exact h

private theorem star_step_dvd (N : ℕ → ℕ) (hN : IsFirstTick L R 7 N) (q : ℕ) (c : ℤ)
    (hstep : ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℤ) = N w + c) : 4 ∣ q := by
  have ray (m : ℕ) : (N (1 + m*4) : ℤ) = 7 + (m : ℤ)*21 := by
    let w := 1 + m*4
    have hw : 0 < w := by dsimp [w]; omega
    have hExact := family_exact_tick (m := 3) (by decide) hw
    have hmin := hN w hw
    have hsame : N w = tickFormula 3 w :=
      le_antisymm (hmin.2 _ hExact.1) (hExact.2 _ hmin.1)
    have he : Even (w-1) := by refine ⟨2*m, ?_⟩; dsimp [w]; omega
    have hp : parityLevel 3 (w-1) = 2 * (m : ℤ) := by
      have hdiv : ((w-1)/2)/(3-1) = m := by dsimp [w]; omega
      rw [parityLevel, ite_eq_left he, hdiv]
    have hsave : (4 * ((w : ℤ) - 1) - parityLevel 3 (w - 1)).toNat = 14 * m := by
      rw [hp]
      dsimp [w]
      push_cast
      omega
    have htick : tickFormula 3 w = 7+21*m := by
      unfold tickFormula
      norm_num only [Nat.cast_ofNat]
      rw [hsave]
      dsimp [w]
      omega
    change (N w : ℤ) = _
    rw [hsame, htick]
    push_cast
    ring
  have h := gain_from_tick_ray N 4 (by decide) 7 21 ray q c hstep
  norm_num at h
  omega

open D5.S3.Combinatorics.Polycubes.FiveRowSharpness
open D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum

private theorem sharp_step_dvd (N : ℕ → ℕ) (hN : IsFirstTick exampleLeftMargins exampleRightMargins 10 N)
    (q : ℕ) (c : ℤ) (hstep : ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℤ) = N w + c) : 6 ∣ q := by
  obtain ⟨hA, _⟩ := original_rectangle_optima 0
  have hRay (m : ℕ) : gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hA (m*(2*3)) =
      2 * (m : ℤ) * 2 := by
    obtain ⟨_, _, _, _, _, h⟩ := original_rectangle_optima (m*(2*3))
    have he : (m*(2*3))%2 = 0 := by omega
    have hmul : ((m*(2*3) : ℕ) : ℝ) / 3 = ((2*(m : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [ite_eq_left he, hmul, Int.floor_intCast] at h
    linarith only [h]
  have h := gain_from_score_ray exampleLeftMargins exampleRightMargins 10 (by decide) hA
    N hN 3 (by decide) 2 hRay q c hstep
  have hk : (bilateralAxes exampleLeftMargins exampleRightMargins).card = 5 := by decide
  rw [hk] at h
  norm_num at h
  omega

/-- A width shift that eventually works in every rectangular instance with a
nonempty inclusion cover of at most five feasible rows. -/
def IsCommonWidthShift (q : ℕ) : Prop :=
  ∀ (d k : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))),
    (bilateralAxes L R).card ≤ D →
    M.Nonempty → M.card ≤ 5 →
    M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet →
    (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) →
    ∃ N, IsFirstTick L R D N ∧ ∃ a : ℤ, ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℤ) = N w + a

private theorem common_step_twelve_is_least : IsCommonWidthShift 12 ∧ ∀ q, IsCommonWidthShift q → 12 ∣ q := by
  constructor
  · intro d k L R D e M hk hM hm hsub hcover
    obtain ⟨N, hN, a, _, hstep⟩ := common_step_twelve L R D e hk M hM hm hsub hcover
    exact ⟨N, hN, a, _, hstep⟩
  · intro q h
    obtain ⟨N4, hN4, a4, hstep4⟩ := h 4 4 L R 7 axes M
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 := star_step_dvd N4 hN4 q a4 hstep4
    obtain ⟨N5, hN5, a5, hstep5⟩ := h 5 5 exampleLeftMargins exampleRightMargins 10
      exampleAxes exampleCover (by decide) (by decide) (by decide) (by decide) (by decide)
    have h6 := sharp_step_dvd N5 hN5 q a5 hstep5
    exact Nat.lcm_dvd h4 h6

theorem common_width_shift_iff (q : ℕ) : IsCommonWidthShift q ↔ 12 ∣ q := by
  refine ⟨common_step_twelve_is_least.2 q, ?_⟩
  rintro ⟨m, rfl⟩ d k L R D e M hk hM hm hsub hcover
  obtain ⟨N, hN, a, K, hstep⟩ :=
    common_step_twelve_is_least.1 d k L R D e M hk hM hm hsub hcover
  refine ⟨N, hN, (m : ℤ) * a, K, fun w hw => ?_⟩
  rw [Nat.mul_comm 12 m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hstep _ (by omega), ih, Nat.cast_succ]
    ring

end D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift
