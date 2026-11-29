/- GID: D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/LogCoefficients
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DecayRamsey/Supplier/LogCoefficients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eventual logarithmic bounds on multicolor triangle Ramsey numbers. -/

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

/-
Adapted from LeanPool/MulticolorTriangleRamsey.lean at
2c977d55c4bff8cde334058fee22200999d67a8b, lines 2310–2948.
Original source: openai/ten-proofs at 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6.
The port separates declarations into modules and keeps their proof bodies.
The full licenses and NOTICE are in docs/reports/licenses under
openai-multicolor-triangle-ramsey-LICENSE.txt,
lean-pool-multicolor-triangle-ramsey-LICENSE.txt, and
lean-pool-multicolor-triangle-ramsey-NOTICE.txt.
Use the equivalent declaration directly when it is present in this
repository's pinned Lean dependency closure.
-/

module

public import D5.S3.Combinatorics.Graph.DecayRamsey.Supplier.SaturatedMatrices
public import OmegaBuild.Commands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Pigeonhole

compile_only_with_mathlib

/-! # Eventual logarithmic bounds on multicolor triangle Ramsey numbers -/

@[expose] public section

namespace ErdosProblems.MulticolourTriangleRamsey

open Filter Finset SimpleGraph
open scoped Topology

/-- The logarithmic block width at stage `H`. -/
noncomputable def paletteLogWidth (H : ℕ) : ℕ :=
  max 2 ⌈Real.log (H : ℝ)⌉₊

/-- The cumulative number of colors available through stage `H`. -/
noncomputable def paletteColourCount (H : ℕ) : ℕ :=
  H * (paletteLogWidth H * saturatedMatrixRows H)

theorem paletteLogWidth_two_le (H : ℕ) : 2 ≤ paletteLogWidth H := by
  exact Nat.le_max_left _ _

theorem log_le_paletteLogWidth (H : ℕ) :
    Real.log (H : ℝ) ≤ (paletteLogWidth H : ℝ) := by
  calc
    Real.log (H : ℝ) ≤ (⌈Real.log (H : ℝ)⌉₊ : ℝ) :=
      Nat.le_ceil _
    _ ≤ (paletteLogWidth H : ℝ) := by
      exact_mod_cast (Nat.le_max_right 2 ⌈Real.log (H : ℝ)⌉₊)

theorem stageWidths_succ_le (H : ℕ) (hH : 1 ≤ H) :
    paletteLogWidth (H + 1) ≤ paletteLogWidth H + 1 ∧
      saturatedMatrixWidth (H + 1) ≤
        saturatedMatrixWidth H + 2 * paletteLogWidth H + 4 := by
  have hpos : (0 : ℝ) < H := by
    exact_mod_cast (by omega : 0 < H)
  have hHreal : (1 : ℝ) ≤ H := by
    exact_mod_cast hH
  have hinv : 1 / (H : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hpos).mpr
    simpa using hHreal
  have hlogsucc :
      Real.log ((H + 1 : ℕ) : ℝ) ≤
        Real.log (H : ℝ) + 1 / (H : ℝ) := by
    have hsucc : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
    have hbound := Real.log_le_sub_one_of_pos (div_pos hsucc hpos)
    rw [Real.log_div hsucc.ne' hpos.ne'] at hbound
    have hratio :
        ((H + 1 : ℕ) : ℝ) / (H : ℝ) - 1 = 1 / (H : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hratio] at hbound
    linarith
  constructor
  · have hceil :
        ⌈Real.log ((H + 1 : ℕ) : ℝ)⌉₊ ≤
          ⌈Real.log (H : ℝ)⌉₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      have hlogsucc_real :
          Real.log ((H : ℝ) + 1) ≤
            Real.log (H : ℝ) + 1 / (H : ℝ) := by
        simpa using hlogsucc
      linarith [Nat.le_ceil (Real.log (H : ℝ))]
    change
      max 2 ⌈Real.log ((H + 1 : ℕ) : ℝ)⌉₊ ≤
        max 2 ⌈Real.log (H : ℝ)⌉₊ + 1
    exact max_le (by omega)
      (hceil.trans (Nat.add_le_add_right
        (Nat.le_max_right 2 ⌈Real.log (H : ℝ)⌉₊) 1))
  · have htwoinv : 2 / (H : ℝ) ≤ 2 := by
      calc
        2 / (H : ℝ) = 2 * (1 / (H : ℝ)) := by ring
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := by norm_num
    have hprevious :
        2 * (H : ℝ) * Real.log (H : ℝ) ≤
          (saturatedMatrixWidth H : ℝ) := Nat.le_ceil _
    change
      ⌈2 * (((H + 1 : ℕ) : ℝ)) *
        Real.log ((H + 1 : ℕ) : ℝ)⌉₊ ≤
          saturatedMatrixWidth H + 2 * paletteLogWidth H + 4
    apply Nat.ceil_le.mpr
    push_cast
    calc
      2 * ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) ≤
        2 * ((H : ℝ) + 1) *
          (Real.log (H : ℝ) + 1 / (H : ℝ)) := by
            gcongr
            simpa using hlogsucc
      _ = 2 * (H : ℝ) * Real.log (H : ℝ) +
          2 * Real.log (H : ℝ) + 2 + 2 / (H : ℝ) := by
            field_simp
            ring
      _ ≤ (saturatedMatrixWidth H : ℝ) +
          2 * (paletteLogWidth H : ℝ) + 4 := by
            linarith [log_le_paletteLogWidth H]

theorem one_le_log_nat_of_three_le (H : ℕ) (hH : 3 ≤ H) :
    1 ≤ Real.log (H : ℝ) := by
  have hpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  apply (Real.le_log_iff_exp_le hpos).mpr
  calc
    Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_three.le
    _ ≤ (H : ℝ) := by exact_mod_cast hH

theorem paletteLogWidth_le_two_log (H : ℕ) (hH : 3 ≤ H) :
    (paletteLogWidth H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have hlog : 1 ≤ Real.log (H : ℝ) :=
    one_le_log_nat_of_three_le H hH
  have hceil :
      (⌈Real.log (H : ℝ)⌉₊ : ℝ) ≤ Real.log (H : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (H : ℝ))).le
  unfold paletteLogWidth
  by_cases htwo : 2 ≤ ⌈Real.log (H : ℝ)⌉₊
  · rw [max_eq_right htwo]
    linarith
  · rw [max_eq_left (by omega)]
    norm_num
    linarith

theorem paletteLogWidth_le_stage (H : ℕ) (hH : 2 ≤ H) :
    paletteLogWidth H ≤ H := by
  unfold paletteLogWidth
  apply max_le
  · exact hH
  · apply Nat.ceil_le.mpr
    have hpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have hlog := Real.log_le_sub_one_of_pos hpos
    exact hlog.trans (by linarith)

theorem paletteColourCount_mono {H H' : ℕ}
    (hH : 1 ≤ H) (hHH' : H ≤ H') :
    paletteColourCount H ≤ paletteColourCount H' := by
  have hpos : (0 : ℝ) < H := by
    exact_mod_cast (by omega : 0 < H)
  have hreal : (H : ℝ) ≤ H' := by
    exact_mod_cast hHH'
  have hlog : Real.log (H : ℝ) ≤ Real.log (H' : ℝ) :=
    Real.log_le_log hpos hreal
  have hlognonneg : 0 ≤ Real.log (H : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hH)
  have hwidth : saturatedMatrixWidth H ≤ saturatedMatrixWidth H' := by
    unfold saturatedMatrixWidth
    apply Nat.ceil_le_ceil
    gcongr
  unfold paletteColourCount
  apply Nat.mul_le_mul hHH'
  apply Nat.mul_le_mul
  · exact max_le_max_left 2 (Nat.ceil_le_ceil hlog)
  · unfold saturatedMatrixRows
    gcongr

theorem two_mul_stage_le_paletteColourCount (H : ℕ) :
    2 * H ≤ paletteColourCount H := by
  have hrows : 1 ≤ saturatedMatrixRows H := by
    simp [saturatedMatrixRows]
  have hfactor : 2 ≤ paletteLogWidth H * saturatedMatrixRows H := by
    calc
      2 = 2 * 1 := by simp
      _ ≤ paletteLogWidth H * saturatedMatrixRows H :=
        Nat.mul_le_mul (paletteLogWidth_two_le H) hrows
  unfold paletteColourCount
  calc
    2 * H = H * 2 := by omega
    _ ≤ H * (paletteLogWidth H * saturatedMatrixRows H) :=
      Nat.mul_le_mul_left H hfactor

theorem exists_paletteStage_bracket (k : ℕ)
    (hk : paletteColourCount 2 ≤ k) :
    ∃ H : ℕ, 2 ≤ H ∧
      paletteColourCount H ≤ k ∧ k < paletteColourCount (H + 1) := by
  have hexists : ∃ H : ℕ, k < paletteColourCount H := by
    refine ⟨k + 1, ?_⟩
    have hcount := two_mul_stage_le_paletteColourCount (k + 1)
    omega
  let M : ℕ := Nat.find hexists
  have hM : k < paletteColourCount M := Nat.find_spec hexists
  have hMpos : 1 ≤ M := by
    by_contra hnot
    have hzero : M = 0 := by omega
    simp [hzero, paletteColourCount] at hM
  have hMlarge : 2 < M := by
    by_contra hnot
    have hMtwo : M ≤ 2 := by omega
    have hmono := paletteColourCount_mono hMpos hMtwo
    omega
  refine ⟨M - 1, by omega, ?_, ?_⟩
  · have hminimal :=
      Nat.find_min hexists (show M - 1 < M by omega)
    change ¬ k < paletteColourCount (M - 1) at hminimal
    omega
  · have hsucc : M - 1 + 1 = M := by omega
    simpa [hsucc] using hM

theorem stage_mul_paletteWidth_le_matrixWidth_sharp (H : ℕ) (hH : 3 ≤ H) :
    H * paletteLogWidth H ≤ saturatedMatrixWidth H := by
  have hpalette := paletteLogWidth_le_two_log H hH
  have hmatrix :
      2 * (H : ℝ) * Real.log (H : ℝ) ≤
        (saturatedMatrixWidth H : ℝ) := by
    exact Nat.le_ceil _
  have hscaled :=
    mul_le_mul_of_nonneg_left hpalette (show (0 : ℝ) ≤ H by positivity)
  have hreal :
      ((H * paletteLogWidth H : ℕ) : ℝ) ≤
        (saturatedMatrixWidth H : ℝ) := by
    push_cast
    calc
      (H : ℝ) * (paletteLogWidth H : ℝ) ≤
          (H : ℝ) * (2 * Real.log (H : ℝ)) := hscaled
      _ = 2 * (H : ℝ) * Real.log (H : ℝ) := by ring
      _ ≤ (saturatedMatrixWidth H : ℝ) := hmatrix
  exact_mod_cast hreal

theorem saturatedMatrixRows_adjacent_scaled_sharp (H : ℕ) (hH : 3 ≤ H) :
    H * saturatedMatrixRows (H + 1) ≤
      (H + 14) * saturatedMatrixRows H := by
  let w := saturatedMatrixWidth H
  let a := paletteLogWidth H
  have ha : 2 ≤ a := by
    simpa [a] using paletteLogWidth_two_le H
  have hwa : H * a ≤ w := by
    simpa [a, w] using stage_mul_paletteWidth_le_matrixWidth_sharp H hH
  have hthreea : 3 * a ≤ w :=
    (Nat.mul_le_mul_right a hH).trans hwa
  have hnext : saturatedMatrixWidth (H + 1) ≤ w + 4 * a := by
    have hwidth := (stageWidths_succ_le H (by omega)).2
    change saturatedMatrixWidth (H + 1) ≤ w + 2 * a + 4 at hwidth
    exact hwidth.trans (by omega)
  have hrows : saturatedMatrixRows (H + 1) ≤
      (w + 4 * a) * (w + 4 * a + 1) + 1 := by
    unfold saturatedMatrixRows
    gcongr
  calc
    H * saturatedMatrixRows (H + 1) ≤
        H * ((w + 4 * a) * (w + 4 * a + 1) + 1) :=
      Nat.mul_le_mul_left H hrows
    _ = H * (w * (w + 1) + 1) +
        H * a * (8 * w + 16 * a + 4) := by ring
    _ ≤ H * (w * (w + 1) + 1) +
        14 * (w * (w + 1) + 1) :=
      Nat.add_le_add_left (by
        calc
          H * a * (8 * w + 16 * a + 4) ≤
              w * (8 * w + 16 * a + 4) :=
            Nat.mul_le_mul_right _ hwa
          _ ≤ w * (14 * w + 4) :=
            Nat.mul_le_mul_left w (by omega)
          _ ≤ 14 * (w * (w + 1) + 1) := by nlinarith) _
    _ = (H + 14) * saturatedMatrixRows H := by
      simp [w, saturatedMatrixRows]
      ring

theorem paletteColourCount_adjacent_scaled_sharp (H : ℕ) (hH : 3 ≤ H) :
    paletteLogWidth H * paletteColourCount (H + 1) ≤
      (paletteLogWidth H + 34) * paletteColourCount H := by
  let a := paletteLogWidth H
  let s := saturatedMatrixRows H
  let s' := saturatedMatrixRows (H + 1)
  have haH : a ≤ H := by
    simpa [a] using paletteLogWidth_le_stage H (by omega)
  have ha' : paletteLogWidth (H + 1) ≤ a + 1 := by
    simpa [a] using (stageWidths_succ_le H (by omega)).1
  have hrows : H * s' ≤ (H + 14) * s := by
    simpa [s, s'] using saturatedMatrixRows_adjacent_scaled_sharp H hH
  have hHreal : (3 : ℝ) ≤ H := by exact_mod_cast hH
  have hareal : (a : ℝ) ≤ H := by exact_mod_cast haH
  have hpolyreal :
      ((H : ℝ) + 1) * ((a : ℝ) + 1) * ((H : ℝ) + 14) ≤
        ((a : ℝ) + 34) * (H : ℝ) ^ 2 := by
    nlinarith [
      mul_nonneg (show 0 ≤ 15 * (H : ℝ) + 14 by positivity)
        (sub_nonneg.mpr hareal),
      mul_nonneg (show 0 ≤ (H : ℝ) - 3 by linarith)
        (show 0 ≤ 18 * (H : ℝ) + 25 by positivity)]
  have hpoly :
      (H + 1) * (a + 1) * (H + 14) ≤ (a + 34) * H ^ 2 := by
    exact_mod_cast hpolyreal
  have hstep : (H + 1) * (a + 1) * s' ≤ (a + 34) * H * s := by
    apply Nat.le_of_mul_le_mul_left (c := H) ?_ (by omega)
    calc
      H * ((H + 1) * (a + 1) * s') =
          ((H + 1) * (a + 1)) * (H * s') := by ring
      _ ≤ ((H + 1) * (a + 1)) * ((H + 14) * s) :=
        Nat.mul_le_mul_left _ hrows
      _ = ((H + 1) * (a + 1) * (H + 14)) * s := by ring
      _ ≤ ((a + 34) * H ^ 2) * s :=
        Nat.mul_le_mul_right s hpoly
      _ = H * ((a + 34) * H * s) := by ring
  calc
    paletteLogWidth H * paletteColourCount (H + 1) =
        a * ((H + 1) * paletteLogWidth (H + 1) * s') := by
      simp only [a, s', paletteColourCount]
      ring
    _ ≤ a * ((H + 1) * (a + 1) * s') := by
      gcongr
    _ ≤ a * ((a + 34) * H * s) := Nat.mul_le_mul_left a hstep
    _ = (paletteLogWidth H + 34) * paletteColourCount H := by
      simp only [a, s, paletteColourCount]
      ring

theorem palette_exponential_adjacent_transfer_sharp
    (H a k₀ k : ℕ)
    (hH : 3 ≤ H)
    (hlog : Real.log (H : ℝ) ≤ (a : ℝ))
    (hk₀ : k₀ ≤ k)
    (hratio : a * k ≤ (a + 34) * k₀) :
    ((H : ℝ) / Real.exp 38) ^ k ≤
      ((H : ℝ) / Real.exp 4) ^ k₀ := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have htarget : 0 < ((H : ℝ) / Real.exp 38) ^ k := by positivity
  have hsource : 0 < ((H : ℝ) / Real.exp 4) ^ k₀ := by positivity
  have hratioReal :
      (a : ℝ) * (k : ℝ) ≤
        ((a : ℝ) + 34) * (k₀ : ℝ) := by
    exact_mod_cast hratio
  have hdelta : 0 ≤ (k : ℝ) - (k₀ : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hk₀)
  have hweighted := mul_le_mul_of_nonneg_left hlog hdelta
  apply (Real.log_le_log_iff htarget hsource).mp
  rw [Real.log_pow, Real.log_pow,
    Real.log_div hHpos.ne' (Real.exp_ne_zero 38),
    Real.log_div hHpos.ne' (Real.exp_ne_zero 4),
    Real.log_exp, Real.log_exp]
  nlinarith

theorem allColourPaletteRamsey_exponential_bound_sharp (k : ℕ)
    (hk : paletteColourCount 3 ≤ k) :
    ∃ H : ℕ,
      3 ≤ H ∧
      paletteColourCount H ≤ k ∧
      k < paletteColourCount (H + 1) ∧
      ((H : ℝ) / Real.exp 38) ^ k ≤
        (triangleRamseyNumber k : ℝ) := by
  have htwo : paletteColourCount 2 ≤ paletteColourCount 3 :=
    paletteColourCount_mono (by omega) (by omega)
  obtain ⟨H, hH, hlower, hupper⟩ :=
    exists_paletteStage_bracket k (htwo.trans hk)
  have hthree : 3 ≤ H := by
    by_contra hnot
    have htwoeq : H = 2 := by omega
    subst H
    exact (Nat.not_lt_of_ge hk) (by simpa using hupper)
  have hratio :
      paletteLogWidth H * k ≤
        (paletteLogWidth H + 34) * paletteColourCount H := by
    exact (Nat.mul_le_mul_left (paletteLogWidth H)
      (Nat.le_of_lt hupper)).trans
        (paletteColourCount_adjacent_scaled_sharp H hthree)
  refine ⟨H, hthree, hlower, hupper, ?_⟩
  calc
    ((H : ℝ) / Real.exp 38) ^ k ≤
        ((H : ℝ) / Real.exp 4) ^ paletteColourCount H :=
      palette_exponential_adjacent_transfer_sharp H (paletteLogWidth H)
        (paletteColourCount H) k hthree
        (log_le_paletteLogWidth H) hlower hratio
    _ ≤ (triangleRamseyNumber (paletteColourCount H) : ℝ) :=
      by
        simpa [paletteColourCount] using
          recursivePaletteRamsey_exponential_bound H (paletteLogWidth H)
            (by omega) (paletteLogWidth_two_le H) (log_le_paletteLogWidth H)
    _ ≤ (triangleRamseyNumber k : ℝ) := by
      exact_mod_cast triangleRamseyNumber_mono hlower

theorem paletteColourCount_le_twenty_six_sharp (H : ℕ) (hH : 3 ≤ H) :
    (paletteColourCount H : ℝ) ≤
      26 * (H : ℝ) ^ 3 * Real.log (H : ℝ) ^ 3 := by
  let y : ℝ := (H : ℝ) * Real.log (H : ℝ)
  have hlog : 1 ≤ Real.log (H : ℝ) :=
    one_le_log_nat_of_three_le H hH
  have hHreal : (1 : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast (show 1 ≤ H by omega)
  have hy : 1 ≤ y := by
    dsimp [y]
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (H : ℝ) * Real.log (H : ℝ) := by gcongr
  have harg : 0 ≤ 2 * (H : ℝ) * Real.log (H : ℝ) := by
    positivity
  have hceil :
      (⌈2 * (H : ℝ) * Real.log (H : ℝ)⌉₊ : ℝ) ≤
        2 * (H : ℝ) * Real.log (H : ℝ) + 1 :=
    (Nat.ceil_lt_add_one harg).le
  have hm : (saturatedMatrixWidth H : ℝ) ≤ 3 * y := by
    unfold saturatedMatrixWidth
    dsimp [y]
    nlinarith
  have hmsucc : (saturatedMatrixWidth H : ℝ) + 1 ≤ 4 * y := by
    linarith
  have hone : (1 : ℝ) ≤ y ^ 2 := by
    nlinarith [sq_nonneg (y - 1)]
  have hrows : (saturatedMatrixRows H : ℝ) ≤ 13 * y ^ 2 := by
    unfold saturatedMatrixRows
    push_cast
    calc
      (saturatedMatrixWidth H : ℝ) *
          ((saturatedMatrixWidth H : ℝ) + 1) + 1 ≤
        (3 * y) * (4 * y) + y ^ 2 := by
          gcongr
      _ = 13 * y ^ 2 := by ring
  have hwidth := paletteLogWidth_le_two_log H hH
  unfold paletteColourCount
  push_cast
  calc
    (H : ℝ) *
        ((paletteLogWidth H : ℝ) * (saturatedMatrixRows H : ℝ)) ≤
      (H : ℝ) *
        ((2 * Real.log (H : ℝ)) * (13 * y ^ 2)) := by
          gcongr
    _ = 26 * (H : ℝ) ^ 3 * Real.log (H : ℝ) ^ 3 := by
      dsimp [y]
      ring

theorem paletteStage_cube_root_control_six_sharp (H k : ℕ)
    (hH : 3 ≤ H)
    (hlower : paletteColourCount H ≤ k)
    (hupper : k < paletteColourCount (H + 1)) :
    (k : ℝ) ^ ((1 : ℝ) / 3) ≤
      6 * (H : ℝ) * Real.log (k : ℝ) := by
  have hkstage : 2 * H ≤ k :=
    (two_mul_stage_le_paletteColourCount H).trans hlower
  have hHk : H + 1 ≤ k := by omega
  have hkthree : 3 ≤ k := by omega
  have hlogk : 1 ≤ Real.log (k : ℝ) :=
    one_le_log_nat_of_three_le k hkthree
  have hlognext :
      Real.log ((H + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hHk
  have hHnext : ((H + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by
    exact_mod_cast (show H + 1 ≤ 2 * H by omega)
  have hkbound :
      (k : ℝ) ≤
        26 * (((H + 1 : ℕ) : ℝ)) ^ 3 *
          Real.log ((H + 1 : ℕ) : ℝ) ^ 3 := by
    calc
      (k : ℝ) ≤ (paletteColourCount (H + 1) : ℝ) := by
        exact_mod_cast (Nat.le_of_lt hupper)
      _ ≤ 26 * (((H + 1 : ℕ) : ℝ)) ^ 3 *
          Real.log ((H + 1 : ℕ) : ℝ) ^ 3 :=
        paletteColourCount_le_twenty_six_sharp (H + 1) (by omega)
  have hcube :
      (k : ℝ) ≤ (6 * (H : ℝ) * Real.log (k : ℝ)) ^ 3 := by
    calc
      (k : ℝ) ≤
          26 * (((H + 1 : ℕ) : ℝ)) ^ 3 *
            Real.log ((H + 1 : ℕ) : ℝ) ^ 3 := hkbound
      _ ≤ 26 * (2 * (H : ℝ)) ^ 3 * Real.log (k : ℝ) ^ 3 := by
        gcongr
      _ = 208 * (H : ℝ) ^ 3 * Real.log (k : ℝ) ^ 3 := by
        ring
      _ ≤ 216 * (H : ℝ) ^ 3 * Real.log (k : ℝ) ^ 3 := by
        gcongr
        norm_num
      _ = (6 * (H : ℝ) * Real.log (k : ℝ)) ^ 3 := by
        ring
  have hrootcube :
      ((k : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  apply (pow_le_pow_iff_left₀
    (Real.rpow_nonneg (by positivity) _)
    (by positivity)
    (by norm_num : (3 : ℕ) ≠ 0)).mp
  rw [hrootcube]
  exact hcube

theorem paletteColourCount_three : paletteColourCount 3 = 342 := by
  have hlo : (1 : ℝ) < Real.log 3 := by
    nlinarith [Real.log_three_gt_d9]
  have hhi : Real.log (3 : ℝ) < 7 / 6 := by
    nlinarith [Real.log_three_lt_d9]
  have ha : ⌈Real.log (3 : ℝ)⌉₊ = 2 := by
    apply (Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)).mpr
    constructor <;> norm_num <;> linarith
  have hm : ⌈(6 : ℝ) * Real.log (3 : ℝ)⌉₊ = 7 := by
    apply (Nat.ceil_eq_iff (by norm_num : (7 : ℕ) ≠ 0)).mpr
    constructor <;> norm_num <;> nlinarith
  norm_num [paletteColourCount, paletteLogWidth,
    saturatedMatrixRows, saturatedMatrixWidth, ha, hm]

theorem quantitativeLowerBound_explicit_small (k : ℕ)
    (hk : 2 ≤ k) (hsmall : k < 342) :
    (((1 : ℝ) / (6 * Real.exp 38)) *
      (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ)) ^ k ≤
        (triangleRamseyNumber k : ℝ) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
    calc
      (1 / 2 : ℝ) ≤ Real.log 2 := by
        nlinarith [Real.log_two_gt_d9]
      _ ≤ Real.log (k : ℝ) := by
        apply Real.log_le_log (by norm_num)
        exact_mod_cast hk
  have hroot : (k : ℝ) ^ ((1 : ℝ) / 3) ≤ (7 : ℝ) := by
    apply (pow_le_pow_iff_left₀
      (Real.rpow_nonneg (by positivity) _) (by positivity)
      (by norm_num : (3 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    exact_mod_cast (show k ≤ 343 by omega)
  have hexp : (39 : ℝ) ≤ Real.exp 38 := by
    nlinarith [Real.add_one_le_exp (38 : ℝ)]
  have hbase :
      ((1 : ℝ) / (6 * Real.exp 38)) *
        (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ) ≤ 1 := by
    apply (div_le_one (by linarith : 0 < Real.log (k : ℝ))).mpr
    calc
      ((1 : ℝ) / (6 * Real.exp 38)) *
          (k : ℝ) ^ ((1 : ℝ) / 3) ≤
          (1 / (6 * (39 : ℝ))) * 7 := by gcongr
      _ ≤ Real.log (k : ℝ) := by norm_num; linarith
  calc
    (((1 : ℝ) / (6 * Real.exp 38)) *
        (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ)) ^ k ≤
        (1 : ℝ) ^ k := by gcongr
    _ = 1 := one_pow _
    _ ≤ (triangleRamseyNumber k : ℝ) := by
      let C : SimpleGraph.TopEdgeLabeling (Fin 0) (Fin k) :=
        fun _ => ⟨0, by omega⟩
      exact_mod_cast triangleFree_lt_triangleRamseyNumber C
        (fun _ => SimpleGraph.cliqueFree_of_card_lt (by simp))

theorem quantitativeLowerBound_explicit_all :
    ∀ k : ℕ, 2 ≤ k →
      (((1 : ℝ) / (6 * Real.exp 38)) *
        (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ)) ^ k ≤
          (triangleRamseyNumber k : ℝ) := by
  intro k hk
  by_cases hlarge : paletteColourCount 3 ≤ k
  · obtain ⟨H, hH, hlower, hupper, hramsey⟩ :=
      allColourPaletteRamsey_exponential_bound_sharp k hlarge
    have hkthree : 3 ≤ k := by
      have hstage := (two_mul_stage_le_paletteColourCount H).trans hlower
      omega
    have hlog : 0 < Real.log (k : ℝ) := by
      have hone := one_le_log_nat_of_three_le k hkthree
      linarith
    have hroot :=
      paletteStage_cube_root_control_six_sharp H k hH hlower hupper
    have hbase :
        ((1 : ℝ) / (6 * Real.exp 38)) *
            (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ) ≤
          (H : ℝ) / Real.exp 38 := by
      calc
        ((1 : ℝ) / (6 * Real.exp 38)) *
            (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ) =
          (k : ℝ) ^ ((1 : ℝ) / 3) /
            (6 * Real.log (k : ℝ) * Real.exp 38) := by
          field_simp
        _ ≤ (H : ℝ) / Real.exp 38 := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith [mul_le_mul_of_nonneg_right hroot
            (Real.exp_pos 38).le]
    calc
      (((1 : ℝ) / (6 * Real.exp 38)) *
          (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ)) ^ k ≤
        ((H : ℝ) / Real.exp 38) ^ k := by gcongr
      _ ≤ (triangleRamseyNumber k : ℝ) := hramsey
  · apply quantitativeLowerBound_explicit_small k hk
    rw [paletteColourCount_three] at hlarge
    omega

theorem triangleRamseyNumber_log_sharp_coefficients :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop,
        ((1 / 3 : ℝ) - ε) * (k : ℝ) * Real.log (k : ℝ) ≤
            Real.log (triangleRamseyNumber k : ℝ) ∧
          Real.log (triangleRamseyNumber k : ℝ) ≤
            (1 + ε) * (k : ℝ) * Real.log (k : ℝ) := by
  intro ε hε
  let c : ℝ := 1 / (6 * Real.exp 38)
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall :
      ∀ᶠ k : ℕ in atTop,
        ‖Real.log (k : ℝ)‖ ≤ c * ‖(k : ℝ) ^ ε‖ := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_atTop hε).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))).bound hc
  have hfour :
      ∀ᶠ k : ℕ in atTop,
        ‖Real.log (4 : ℝ)‖ ≤ ε * ‖Real.log (k : ℝ)‖ := by
    simpa [Function.comp_def] using
      ((Real.isLittleO_const_log_atTop (c := Real.log (4 : ℝ))).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))).bound hε
  filter_upwards [hsmall, hfour, eventually_ge_atTop 2] with k hk hfour' hk2
  have hx : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hrpow : 0 < (k : ℝ) ^ ε := Real.rpow_pos_of_pos hx _
  have hsmall' : Real.log (k : ℝ) ≤ c * (k : ℝ) ^ ε := by
    rw [Real.norm_eq_abs, abs_of_pos hlog,
      Real.norm_eq_abs, abs_of_pos hrpow] at hk
    exact hk
  have hfourlog : Real.log (4 : ℝ) ≤ ε * Real.log (k : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num)),
      Real.norm_eq_abs, abs_of_pos hlog] at hfour'
    exact hfour'
  have hroot : 0 < (k : ℝ) ^ ((1 / 3 : ℝ) - ε) :=
    Real.rpow_pos_of_pos hx _
  have hbase :
      (k : ℝ) ^ ((1 / 3 : ℝ) - ε) ≤
        c * (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    calc
      (k : ℝ) ^ ((1 / 3 : ℝ) - ε) * Real.log (k : ℝ) ≤
          (k : ℝ) ^ ((1 / 3 : ℝ) - ε) *
            (c * (k : ℝ) ^ ε) := by gcongr
      _ = c * ((k : ℝ) ^ ((1 / 3 : ℝ) - ε) *
          (k : ℝ) ^ ε) := by ring
      _ = c * (k : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hx]
        congr 1
        ring_nf
  have hRamseyLower :
      ((k : ℝ) ^ ((1 / 3 : ℝ) - ε)) ^ k ≤
        (triangleRamseyNumber k : ℝ) := by
    calc
      ((k : ℝ) ^ ((1 / 3 : ℝ) - ε)) ^ k ≤
          (c * (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ)) ^ k := by
            gcongr
      _ ≤ (triangleRamseyNumber k : ℝ) := by
        simpa [c] using quantitativeLowerBound_explicit_all k hk2
  have hRamseyPositive : 0 < (triangleRamseyNumber k : ℝ) :=
    lt_of_lt_of_le (pow_pos hroot k) hRamseyLower
  have hRamseyUpper :
      (triangleRamseyNumber k : ℝ) ≤ 4 * (k : ℝ) ^ k := by
    have hnat : triangleRamseyNumber k ≤ 4 * k ^ k :=
      (triangleRamseyNumber_factorial_upper k).trans
        (Nat.mul_le_mul_left 4 (Nat.factorial_le_pow k))
    exact_mod_cast hnat
  constructor
  · calc
      ((1 / 3 : ℝ) - ε) * (k : ℝ) * Real.log (k : ℝ) =
          Real.log (((k : ℝ) ^ ((1 / 3 : ℝ) - ε)) ^ k) := by
            rw [Real.log_pow, Real.log_rpow hx]
            ring
      _ ≤ Real.log (triangleRamseyNumber k : ℝ) :=
        Real.log_le_log (pow_pos hroot k) hRamseyLower
  · calc
      Real.log (triangleRamseyNumber k : ℝ) ≤
          Real.log (4 * (k : ℝ) ^ k) :=
        Real.log_le_log hRamseyPositive hRamseyUpper
      _ = Real.log 4 + (k : ℝ) * Real.log (k : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx.ne'), Real.log_pow]
      _ ≤ (1 + ε) * (k : ℝ) * Real.log (k : ℝ) := by
        have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [mul_nonneg (sub_nonneg.mpr hkreal)
          (mul_nonneg hε.le hlog.le)]

end ErdosProblems.MulticolourTriangleRamsey
