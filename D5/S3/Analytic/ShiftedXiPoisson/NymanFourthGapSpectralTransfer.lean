/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum]
   utility: none
   digest: Transfer the weighted fourth-gap estimate uniformly across the spectral parameter. -/

import Mathlib.Algebra.Ring.GeomSum
import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap

/-! Keeping the geometric rate in the three-rate correction preserves the
fourth-coordinate decay when the spectral argument is nonzero. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer

open NymanFiniteGapMovingDepth
  (positiveRemainder positiveRemainder_difference positiveRemainder_nonneg)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanThreeGapSplitting
  (homogeneous_cons homogeneous_pair_le homogeneous_triple_le envelope rate)
open NymanFiniteScaleTail (tetrahedronAverage)
open NymanUniformFourthGap (fourthGap_uniform_lattice_error)
open scoped BigOperators

private theorem exp_displacement (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  have h' : ‖(Real.exp x : ℂ) - 1‖ ≤ |x| * Real.exp |x| := by
    simpa [Finset.sum_range_succ, ← Complex.ofReal_exp] using h
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h'
  exact h'

private theorem weighted_cons_bound (k : ℕ) (hk : 0 < k) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (rates : List ℝ) (B : ℝ)
    (hbound : ∀ n : ℕ, n ≤ k → positiveRemainder rates n 0 ≤ B) :
    (1 + (k : ℝ) * (1 - r)) * positiveRemainder (r :: rates) k 0 ≤
      3 * (k : ℝ) * B := by
  have hB : 0 ≤ B := by
    apply zero_le_one.trans
    simpa [positiveRemainder, NymanFiniteGapMovingDepth.reciprocalProduct] using
      hbound 0 (Nat.zero_le k)
  let G : ℝ := ∑ j ∈ Finset.range (k + 1), r ^ j
  have hG : G ≤ (k : ℝ) + 1 := by
    calc
      G ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => pow_le_one₀ hr hr'
      _ = (k : ℝ) + 1 := by simp
  have hgeom : G * (1 - r) = 1 - r ^ (k + 1) := geom_sum_mul_neg r (k + 1)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hweight : (1 + (k : ℝ) * (1 - r)) * G ≤ 3 * (k : ℝ) := by
    calc
      _ = G + (k : ℝ) * (G * (1 - r)) := by ring
      _ ≤ ((k : ℝ) + 1) + (k : ℝ) * 1 :=
        add_le_add hG (mul_le_mul_of_nonneg_left
          (hgeom.trans_le (sub_le_self _ (pow_nonneg hr _))) (Nat.cast_nonneg k))
      _ ≤ _ := by linarith
  have hsum : positiveRemainder (r :: rates) k 0 ≤ G * B := by
    rw [homogeneous_cons]
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 1), r ^ j * B :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hbound _ (Nat.sub_le _ _)) (pow_nonneg hr _)
      _ = G * B := by rw [Finset.sum_mul]
  calc
    _ ≤ (1 + (k : ℝ) * (1 - r)) * (G * B) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((1 + (k : ℝ) * (1 - r)) * G) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hweight hB

/-- The fourth-gap comparison retains one inverse spectral factor uniformly. -/
theorem fourthGap_uniform_spectral_error (α β γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r s : ℝ), 0 < k → 0 ≤ r → r ≤ 1 → 0 ≤ s →
      let lam := (k : ℝ) * (1 - r)
      (1 + lam) *
        |(1 + s) * (positiveRemainder [r, rate α k, rate β k, rate γ k] k s /
          (k : ℝ) ^ 3) - tetrahedronAverage α β γ (-lam) / 6| ≤ C / k := by
  let a : Fin 3 → ℝ := ![α, β, γ]
  obtain ⟨C₀, hC₀, hzero⟩ := fourthGap_uniform_lattice_error a
  let M := envelope α β γ
  let E := Real.exp |α|
  let L := |α| * E
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hE : 0 < E := Real.exp_pos _
  have hL : 0 ≤ L := by positivity
  refine ⟨C₀ + (6 * M) * E + (12 * M) * (E * L), by positivity, ?_⟩
  intro k r s hk hr hr' hs
  dsimp only
  let W := 1 + (k : ℝ) * (1 - r)
  let Z := (k : ℝ) ^ 3
  let x := rate α k
  let y := rate β k
  let z := rate γ k
  let R (t : ℝ) := positiveRemainder [r, x, y, z] k t
  let T (n : ℕ) (t : ℝ) := positiveRemainder [r, y, z] n t
  let I := tetrahedronAverage α β γ (-((k : ℝ) * (1 - r))) / 6
  let d := 1 + s * x
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hx : 0 < x := Real.exp_pos _
  have hd : 1 ≤ d := by dsimp [d]; linarith [mul_nonneg hs hx.le]
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hfour : ∀ u ∈ [r, x, y, z], 0 ≤ u := by simp [x, y, z, rate, hr, Real.exp_nonneg]
  have ht : ∀ u ∈ [r, y, z], 0 ≤ u := by simp [y, z, rate, hr, Real.exp_nonneg]
  have hperm (n : ℕ) (t : ℝ) (ht' : 0 ≤ t) :
      positiveRemainder [r, x, y, z] n t = positiveRemainder [x, r, y, z] n t :=
    positiveRemainder_perm (List.Perm.swap x r [y, z]) hfour t ht' n
  have hid : d * R s = R 0 - s * T (k + 1) s := by
    have h := positiveRemainder_difference [r, x, y, z] hfour s hs k
    rw [hperm (k + 1) s hs, positiveRemainder.eq_3, ← hperm k s hs] at h
    dsimp [d, R, T]
    linear_combination -h
  have hR : 0 ≤ R 0 := positiveRemainder_nonneg _ hfour 0 le_rfl _
  have hcor : 0 ≤ s * T (k + 1) s := mul_nonneg hs (positiveRemainder_nonneg _ ht s hs _)
  have hcort : s * T (k + 1) s ≤ T k 0 := by
    rw [← positiveRemainder_difference [r, y, z] ht s hs k]
    exact sub_le_self _ (positiveRemainder_nonneg _ ht s hs _)
  have hTB : W * T k 0 ≤ 6 * M * (k : ℝ) ^ 2 := by
    calc
      _ ≤ 3 * (k : ℝ) * (((k : ℝ) + 1) * M) := by
        refine weighted_cons_bound k hk r hr hr' [y, z] _ ?_
        intro n hn
        have hp := homogeneous_pair_le β γ α hn
        have he : envelope β γ α = M := by simp [M, envelope, max_comm, max_left_comm]
        rw [he] at hp
        refine hp.trans (mul_le_mul_of_nonneg_right ?_ hM)
        have hnR : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
        linarith
      _ ≤ 3 * (k : ℝ) * ((2 * (k : ℝ)) * M) := by
        gcongr
        linarith
      _ = _ := by ring
  have hRB : W * R 0 ≤ 12 * M * Z := by
    calc
      _ ≤ 3 * (k : ℝ) * (((k : ℝ) + 1) ^ 2 * M) := by
        refine weighted_cons_bound k hk r hr hr' [x, y, z] _ ?_
        intro n hn
        refine (homogeneous_triple_le α β γ hn).trans (mul_le_mul_of_nonneg_right ?_ hM)
        gcongr
      _ ≤ 3 * (k : ℝ) * ((2 * (k : ℝ)) ^ 2 * M) := by
        gcongr
        linarith
      _ = _ := by dsimp [Z]; ring
  have hxbound : |1 - x| ≤ L / k := by
    have hdiv : |α / (k : ℝ)| ≤ |α| := by
      rw [abs_div, abs_of_pos hkR]
      exact div_le_self (abs_nonneg _) hkOne
    rw [abs_sub_comm]
    change |Real.exp (α / (k : ℝ)) - 1| ≤ L / k
    calc
      _ ≤ |α / (k : ℝ)| * Real.exp |α / (k : ℝ)| := exp_displacement _
      _ ≤ |α / (k : ℝ)| * Real.exp |α| :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (abs_nonneg _)
      _ = L / k := by rw [abs_div, abs_of_pos hkR]; dsimp [L, E]; ring
  have hzero' : W * |R 0 / Z - I| ≤ C₀ / k := by
    simpa [a, W, R, Z, I, x, y, z] using hzero k r hk hr hr'
  have hA : W * (R 0 / Z) ≤ 12 * M := by
    rw [← mul_div_assoc, div_le_iff₀ hZ]
    exact hRB
  have hB : W * (s * T (k + 1) s / Z) ≤ 6 * M / k := by
    rw [← mul_div_assoc, div_le_iff₀ hZ]
    calc
      _ ≤ W * T k 0 := mul_le_mul_of_nonneg_left hcort hW
      _ ≤ 6 * M * (k : ℝ) ^ 2 := hTB
      _ = (6 * M / (k : ℝ)) * Z := by dsimp [Z]; field_simp
  let q := (1 + s) / d
  have hq : 0 ≤ q := div_nonneg (by positivity) hd'.le
  have hxLower : 1 ≤ E * x := by
    change 1 ≤ Real.exp |α| * Real.exp (α / (k : ℝ))
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h := neg_abs_le (α / (k : ℝ))
    have hdiv : |α / (k : ℝ)| ≤ |α| := by
      rw [abs_div, abs_of_pos hkR]
      exact div_le_self (abs_nonneg _) hkOne
    linarith
  have hqBound : q ≤ E := by
    apply (div_le_iff₀ hd').mpr
    have hEOne : 1 ≤ E := by
      dsimp [E]
      simp
    calc
      1 + s ≤ E + s * (E * x) := by
        exact add_le_add hEOne (by simpa using mul_le_mul_of_nonneg_left hxLower hs)
      _ = E * d := by dsimp [d]; ring
  have hfactor : |q - 1| ≤ E * (L / k) := by
    have hqSub : q - 1 = (s / d) * (1 - x) := by
      dsimp [q]
      field_simp [hd'.ne']
      dsimp [d]
      ring
    have hsDiv : s / d ≤ E := by
      exact (div_le_div_of_nonneg_right (by linarith : s ≤ 1 + s) hd'.le).trans hqBound
    rw [hqSub, abs_mul, abs_of_nonneg (div_nonneg hs hd'.le)]
    exact mul_le_mul hsDiv hxbound (abs_nonneg _) hE.le
  have hrewrite :
      (1 + s) * (R s / Z) - I = (R 0 / Z - I) +
        (R 0 / Z) * (q - 1) - q * (s * T (k + 1) s / Z) := by
    have he : R s = (R 0 - s * T (k + 1) s) / d :=
      (eq_div_iff hd'.ne').mpr (by simpa only [mul_comm (R s) d] using hid)
    rw [he]
    dsimp only [q]
    ring
  change W * |(1 + s) * (R s / Z) - I| ≤ _
  rw [hrewrite, sub_eq_add_neg]
  calc
    _ ≤ W * (|R 0 / Z - I| + |(R 0 / Z) * (q - 1)| +
        |-(q * (s * T (k + 1) s / Z))|) := by
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hW
      exact add_le_add_left (abs_add_le _ _) _
    _ = W * |R 0 / Z - I| + (W * (R 0 / Z)) * |q - 1| +
        (W * (s * T (k + 1) s / Z)) * q := by
      rw [abs_neg, abs_mul, abs_of_nonneg (div_nonneg hR hZ.le),
        abs_of_nonneg (mul_nonneg hq (div_nonneg hcor hZ.le))]
      ring
    _ ≤ C₀ / k + (12 * M) * (E * (L / k)) + (6 * M / k) * E := by
      apply add_le_add
      · exact add_le_add hzero' (mul_le_mul hA hfactor (abs_nonneg _) (by positivity))
      · exact mul_le_mul hB hqBound hq (by positivity)
    _ = (C₀ + (6 * M) * E + (12 * M) * (E * L)) / k := by ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer
