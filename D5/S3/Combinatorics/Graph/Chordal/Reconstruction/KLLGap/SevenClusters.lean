/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenClusters
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The parallel clusters of dimension-seven anchors have uniform mass bounds. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenMoments
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeMoments

/-! # Localized moments at the seven-dimensional anchors -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem seven_quartic (t : ℝ) :
    kllQ 7 t = (27 / 32 : ℝ) * (1 - t) * (t - 1 / 3)^2 * (t + 5 / 3) := by
  have hs : kllS 7 = 1/3 := by norm_num [kllS]
  have hc : kllC 7 = 27/32 := by norm_num [kllC, hs]
  rw [kllQ, hs, hc]
  ring

private theorem seven_localizer (t : ℝ) :
    loc7 t = 1 / 28 + (81 / 64 : ℝ) * (H4 7 t + (32 / 99 : ℝ) * (t^2 - 1 / 7)) := by
  norm_num [loc7, H4]
  ring

private theorem seven_localizer_abs (t : ℝ) : loc7 |t| = loc7 t := by
  rw [loc7, sq_abs, ← loc7]

private theorem quartic_away_from_bands {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 249 / 250) :
    1 / 260 ≤ kllQ 7 t := by
  rw [seven_quartic]
  have lower {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (h₁ : a ≤ 1 - t) (h₂ : b ≤ t - 1/3) (h₃ : c ≤ t + 5/3) :
      (27/32 : ℝ) * a * b^2 * c ≤ (27/32 : ℝ) * (1-t) * (t-1/3)^2 * (t+5/3) := by
    have htn : 0 ≤ 1-t := by linarith
    have htn' : 0 ≤ t - 1/3 := by linarith
    gcongr
  by_cases h8 : t ≤ 4 / 5
  · have h := lower (a := 1/5) (b := 1/6) (c := 13/6)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    linarith only [h]
  by_cases h99 : t ≤ 99 / 100
  · have h := lower (a := 1/100) (b := 7/15) (c := 37/15)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    linarith only [h]
  · have h := lower (a := 1/250) (b := 197/300) (c := 797/300)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    linarith only [h]

private theorem loc7_le_quartic {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 249 / 250) :
    loc7 t ≤ 260 * kllQ 7 t := by
  rw [seven_quartic, loc7]
  have h₁ : 0 ≤ t + 1/3 := by linarith
  have h₂ : 0 ≤ 1 - t := by linarith
  have h₃ : 0 ≤ t + 5/3 := by linarith
  have hpoly : (81/64 : ℝ) * (t + 1/3)^2 ≤ 260 * (27/32 : ℝ) * (1-t) * (t+5/3) := by
    have hs := mul_nonneg ht (sub_nonneg.mpr ht')
    nlinarith only [hs, ht, ht']
  have hmul := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (t-1/3))
  nlinarith only [hmul, show ((t^2 - 1/9) / (8/9))^2 =
    (81/64 : ℝ) * (t+1/3)^2 * (t-1/3)^2 by ring]

private theorem loc7_le_one' {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    loc7 t ≤ 1 := by
  unfold loc7
  have hsq : t^2 ≤ 1 := by nlinarith only [ht, ht', mul_nonneg ht (sub_nonneg.mpr ht')]
  have hb : |(t^2 - 1/9) / (8/9)| ≤ 1 := abs_le.mpr
    ⟨by linarith [sq_nonneg t], by linarith⟩
  have hs := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hb
  simpa only [sq_abs, one_pow] using hs

private theorem loc7_parallel_lower {t : ℝ} (ht : 249 / 250 ≤ t) :
    (982 / 1000 : ℝ) ≤ loc7 t := by
  have h₀ : 0 ≤ t := by linarith
  have hs : (249 / 250 : ℝ)^2 ≤ t^2 :=
    (sq_le_sq₀ (by norm_num) h₀).mpr ht
  have hsub : (99 / 100 : ℝ) ≤ (t^2 - 1/9) / (8/9) := by linarith
  have hsq := (sq_le_sq₀ (by norm_num : 0 ≤ (99 / 100 : ℝ))
    (show 0 ≤ (t^2 - 1/9) / (8/9) by linarith)).mpr hsub
  have hex : (982 / 1000 : ℝ) ≤ ((249 / 250 : ℝ)^2 - 1/9)^2 / (8/9)^2 := by
    norm_num
  unfold loc7
  rw [← div_pow] at hex
  exact hex.trans ((sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith))

/-- The localized fourth moment at a unit direction is close to one twenty-eighth
under the normalized near-extremizing weights. -/
theorem seven_directional_localizer {I : Type*} [Fintype I]
    (u : I → Fin 7 → ℝ) (τ : I → ℝ) (v : Fin 7 → ℝ)
    (hτ : ∑ i, τ i = 1) (hu : ∀ i, dot (u i) (u i) = 1) (hv : dot v v = 1)
    (hH : (∑ i, ∑ j, τ i * τ j * H4 7 (dot (u i) (u j))) ≤ 1 / 135800000)
    (hD : |(∑ i, τ i * (dot (u i) v)^2) - 1 / 7| ≤ 93 / 1000000) :
    |(∑ i, τ i * loc7 |dot (u i) v|) - 1 / 28| ≤ 115 / 1000000 := by
  let H : ℝ := ∑ i, τ i * H4 7 (dot (u i) v)
  let D : ℝ := (∑ i, τ i * (dot (u i) v)^2) - 1 / 7
  have hp := harmonic_directional_cauchy u τ hu v hv
  have hH1 : H4 7 1 = (16 / 33 : ℝ) := by norm_num [H4]
  rw [hH1] at hp
  have hH' : |H| ≤ 60 / 1000000 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact hp.trans ((mul_le_mul_of_nonneg_left hH (by norm_num)).trans (by norm_num))
  have hsum : (∑ i, τ i * loc7 |dot (u i) v|) - 1 / 28 =
      (81 / 64 : ℝ) * (H + (32 / 99 : ℝ) * D) := by
    simp_rw [seven_localizer_abs, seven_localizer]
    have he (i : I) : τ i * (1/28 + (81/64) * (H4 7 (dot (u i) v) +
        (32/99) * ((dot (u i) v)^2 - 1/7))) =
        τ i / 28 + (81/64) * (τ i * H4 7 (dot (u i) v) +
          (32/99) * (τ i * (dot (u i) v)^2 - τ i/7)) := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, hτ, H, D]
    ring
  rw [hsum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 81/64)]
  have hh := abs_add_le H ((32 / 99 : ℝ) * D)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32/99)] at hh
  change |D| ≤ _ at hD
  linarith only [mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 81/64 by norm_num), hH', hD]

/-- The mass of directions near an anchor is bounded above and below by its
localized fourth moment and its quartic energy. -/
theorem seven_parallel_mass {I : Type*} [Fintype I] (τ t : I → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (hP : |(∑ i, τ i * loc7 (t i)) - 1 / 28| ≤ 115 / 1000000)
    (hQ : (∑ i, τ i * kllQ 7 (t i)) ≤ 1 / 2850000) :
    let S := univ.filter fun i : I => 249 / 250 ≤ t i
    (71 / 2000 : ℝ) ≤ (∑ i ∈ S, τ i) ∧ (∑ i ∈ S, τ i) ≤ 73 / 2000 := by
  classical
  dsimp only
  let S := univ.filter fun i : I => 249 / 250 ≤ t i
  let Q : ℝ := ∑ i, τ i * kllQ 7 (t i)
  have h₁ (i : I) : τ i * loc7 (t i) ≤ (if i ∈ S then τ i else 0) +
      260 * (τ i * kllQ 7 (t i)) := by
    by_cases h : i ∈ S
    · have hx := mul_le_mul_of_nonneg_left (loc7_le_one' (ht i).1 (ht i).2) (hτ i)
      have hy := mul_nonneg (hτ i) (kllQ_nonneg 7 (ht i).1 (ht i).2)
      simp only [if_pos h]
      linarith
    · have hi : t i ≤ 249 / 250 := le_of_lt (lt_of_not_ge (fun he => h (mem_filter.mpr
          ⟨mem_univ _, he⟩)))
      have hh := mul_le_mul_of_nonneg_left (loc7_le_quartic (ht i).1 hi) (hτ i)
      simp only [if_neg h, zero_add]
      linarith only [hh]
  have h₂ (i : I) : (if i ∈ S then (982 / 1000 : ℝ) * τ i else 0) ≤ τ i * loc7 (t i) := by
    by_cases h : i ∈ S
    · have ht' := (mem_filter.mp h).2
      have hz := mul_le_mul_of_nonneg_left (loc7_parallel_lower ht') (hτ i)
      simpa only [if_pos h, mul_comm] using hz
    · rw [if_neg h, loc7]
      exact mul_nonneg (hτ i) (sq_nonneg _)
  have hUpper := sum_le_sum fun i (_ : i ∈ univ) => h₁ i
  have hLower := sum_le_sum fun i (_ : i ∈ univ) => h₂ i
  have h_filter (f : I → ℝ) :
      (∑ i : I, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  rw [sum_add_distrib, ← mul_sum, h_filter] at hUpper
  rw [h_filter, ← mul_sum] at hLower
  obtain ⟨ha, hb⟩ := abs_le.mp hP
  change _ ≤ (∑ i ∈ S, τ i) + 260 * Q at hUpper
  constructor
  · linarith only [hUpper, hQ, ha]
  · linarith only [hLower, hb]

/-- A direction outside every parallel cluster pays a definite quartic cost
against at least one anchor. -/
theorem seven_unassigned_mass {I : Type*} [Fintype I] (τ : I → ℝ)
    (t : Fin 28 → I → ℝ) (hτ : ∀ i, 0 ≤ τ i)
    (ht : ∀ a i, 0 ≤ t a i ∧ t a i ≤ 1)
    (hcover : ∀ i, ∃ a, 1 / 2 ≤ t a i)
    (hQ : (∑ a, ∑ i, τ i * kllQ 7 (t a i)) ≤ 1 / 2850000) :
    (∑ i ∈ univ.filter (fun i : I => ∀ a, t a i < 249 / 250), τ i) ≤
      1 / 10900 := by
  classical
  let S := univ.filter (fun i : I => ∀ a, t a i < 249 / 250)
  have hnon (a : Fin 28) (i : I) :
      0 ≤ τ i * kllQ 7 (t a i) := mul_nonneg (hτ i) (kllQ_nonneg 7 (ht a i).1 (ht a i).2)
  have hs (i : I) (hi : i ∈ S) :
      (1 / 260 : ℝ) * τ i ≤ ∑ a, τ i * kllQ 7 (t a i) := by
    obtain ⟨a, ha⟩ := hcover i
    have hqa := quartic_away_from_bands ha (le_of_lt ((mem_filter.mp hi).2 a))
    have hb : (1 / 260 : ℝ) * τ i ≤ τ i * kllQ 7 (t a i) := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hqa (hτ i)
    exact hb.trans (single_le_sum (fun b _ => hnon b i) (mem_univ a))
  have h := sum_le_sum hs
  rw [← mul_sum] at h
  have h' := sum_le_sum_of_subset_of_nonneg (f := fun i => ∑ a, τ i * kllQ 7 (t a i))
    (subset_univ S) (fun i _ _ => sum_nonneg fun a _ => hnon a i)
  have hq' : (∑ i, ∑ a, τ i * kllQ 7 (t a i)) ≤ (1 / 2850000 : ℝ) := by
    rw [sum_comm]
    exact hQ
  change (∑ i ∈ S, τ i) ≤ _
  linarith only [h, h', hq']

end KLLChordalGap
