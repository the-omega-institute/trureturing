/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergZeroBridges
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Zero Bridges. -/

-- Mathematical precedent: GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/Count.lean
-- The head_count conclusion is the precedent for the local window-partition bridge.
-- License and notice: docs/reports/third-party/goldbach-lean/.
import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergZeros
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PetojevicTamura.SelbergPort

open scoped BigOperators

/-- The finite-window bound supplied by `Zeta23.Tail.LocalCount.window` gives the global
Selberg head count. The fibers use windows open on the left and closed on the right. -/
theorem zeroHeadCount_of_localWindows {A : ℝ} (hA : 1 ≤ A)
    (localCountWindow : ∀ t : ℝ, ∀ s : Finset NZs,
      (∀ ρ ∈ s, t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + 1) →
      (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) ≤
        A * Real.log (|t| + 3)) :
    ZeroHeadCount := by
  classical
  have hA₀ : 0 ≤ A := by linarith
  refine ⟨3 * A, by positivity, ?_⟩
  intro T hT S hS
  let s : Finset NZs := S.subtype NZ
  have hsum : (∑ ρ ∈ s, mz (ρ : ℂ)) = ∑ ρ ∈ S, mz ρ :=
    Finset.sum_subtype_of_mem (f := mz) (fun ρ hρ => (hS ρ hρ).1)
  let M : ℤ := ⌈T⌉ + 1
  have hTM : T < (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Int.le_ceil T]
  have hMT : (M : ℝ) ≤ T + 2 := by
    dsimp [M]
    push_cast
    linarith [Int.ceil_lt_add_one T]
  let key : NZs → ℤ := fun ρ => ⌈(ρ : ℂ).im⌉ - 1
  have key_lt (ρ : NZs) : (key ρ : ℝ) < (ρ : ℂ).im := by
    dsimp [key]
    push_cast
    linarith [Int.ceil_lt_add_one (ρ : ℂ).im]
  have le_key_add_one (ρ : NZs) : (ρ : ℂ).im ≤ (key ρ : ℝ) + 1 := by
    dsimp [key]
    push_cast
    linarith [Int.le_ceil (ρ : ℂ).im]
  have mapsTo : ∀ ρ ∈ s, key ρ ∈ Finset.Ico (-M) M := by
    intro ρ hρ
    have hρS : (ρ : ℂ) ∈ S := Finset.mem_subtype (p := NZ) |>.mp hρ
    have hy := abs_le.mp ((Complex.abs_im_le_norm (ρ : ℂ)).trans (hS ρ hρS).2)
    have hupper : key ρ < M := by
      exact_mod_cast (show (key ρ : ℝ) < (M : ℝ) by linarith [key_lt ρ])
    have hlower : -M < key ρ + 1 := by
      exact_mod_cast (show -(M : ℝ) < (key ρ : ℝ) + 1 by linarith [le_key_add_one ρ])
    exact Finset.mem_Ico.mpr ⟨by omega, hupper⟩
  have hlog : ∀ j ∈ Finset.Ico (-M) M, Real.log (|(j : ℝ)| + 3) ≤ Real.log T + 2 := by
    intro j hj
    obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hj
    have hjabs : |(j : ℝ)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hjl, by exact_mod_cast hju.le⟩
    calc
      Real.log (|(j : ℝ)| + 3) ≤ Real.log (2 * T) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ ≤ Real.log T + 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hcard : ((Finset.Ico (-M) M).card : ℝ) = 2 * (M : ℝ) := by
    have hM₀ : (0 : ℤ) ≤ M := by exact_mod_cast (show 0 ≤ (M : ℝ) by linarith)
    have hc := Int.card_Ico_of_le (-M) M (by omega)
    exact_mod_cast (show ((Finset.Ico (-M) M).card : ℤ) = 2 * M by omega)
  rw [← hsum, ← Finset.sum_fiberwise_of_maps_to mapsTo]
  calc
    ∑ j ∈ Finset.Ico (-M) M, ∑ ρ ∈ s with key ρ = j, mz (ρ : ℂ)
        ≤ ∑ _j ∈ Finset.Ico (-M) M, A * (Real.log T + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (localCountWindow (j : ℝ) (s.filter fun ρ => key ρ = j) ?_).trans
      · exact mul_le_mul_of_nonneg_left (hlog j hj) hA₀
      · intro ρ hρ
        rw [← (Finset.mem_filter.mp hρ).2]
        exact ⟨key_lt ρ, le_key_add_one ρ⟩
    _ = (2 * (M : ℝ)) * (A * (Real.log T + 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ (3 * T) * (A * (Real.log T + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg hA₀ (by linarith [Real.log_nonneg (show 1 ≤ T by linarith)]))
    _ = (3 * A) * T * (Real.log T + 2) := by ring

/-- Under RH the Weil inverse-square weight dominates the Selberg weight up to a factor
of four. The premise is `Zeta23.WeilEF.zero_sum_inv_sq` on the strip-zero subtype. -/
theorem summableWeights_of_zero_sum_inv_sq (rh : RiemannHypothesis)
    (zero_sum_inv_sq : Summable (fun ρ : NZs =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (1 + Complex.normSq (((ρ : ℂ) - 1 / 2) / Complex.I)))) :
    Summable (fun ρ : NZs => hw (ρ : ℂ)) := by
  refine Summable.of_nonneg_of_le (fun ρ => div_nonneg (mz_nonneg ρ) (norm_nonneg _))
    (fun ρ => ?_) (zero_sum_inv_sq.mul_left 4)
  let z : ℂ := ρ
  have hz : z.re = 1 / 2 := re_half rh ρ.2
  have hshift : ‖z‖ ≤ ‖z + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, add_zero, hz]
    ring_nf
    norm_num
  have hsq : ‖z‖ ^ 2 = z.im ^ 2 + 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    ring
  have hγ : Complex.normSq ((z - 1 / 2) / Complex.I) = z.im ^ 2 := by
    simp [Complex.div_I, Complex.normSq_apply, hz, pow_two]
  have hden : (1 + Complex.normSq ((z - 1 / 2) / Complex.I)) / 4 ≤ ‖z * (z + 1)‖ := by
    calc
      (1 + Complex.normSq ((z - 1 / 2) / Complex.I)) / 4 ≤ ‖z‖ ^ 2 := by
        rw [hγ, hsq]
        nlinarith [sq_nonneg z.im]
      _ ≤ ‖z * (z + 1)‖ := by
        rw [sq, norm_mul]
        exact mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
  have hpos : 0 < (1 + Complex.normSq ((z - 1 / 2) / Complex.I)) / 4 :=
    div_pos (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)) (by norm_num)
  change mz z / ‖z * (z + 1)‖ ≤ 4 * (mz z / (1 + Complex.normSq ((z - 1 / 2) / Complex.I)))
  calc
    _ ≤ mz z / ((1 + Complex.normSq ((z - 1 / 2) / Complex.I)) / 4) :=
      div_le_div_of_nonneg_left (mz_nonneg _) hpos hden
    _ = _ := by rw [div_div_eq_mul_div]; ring

end PetojevicTamura.SelbergPort
