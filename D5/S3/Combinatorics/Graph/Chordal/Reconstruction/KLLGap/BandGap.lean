/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/BandGap
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A clique bound in a centered correlation band gives an explicit moment gap. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Band
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.CliqueWeight

/-! # A moment gap from a centered band clique bound -/

compile_only_with_mathlib

namespace KLLChordalGap

open Finset
open scoped BigOperators

/-- Edges in the band of projective inner products at distance at most h
from the equiangular correlation. -/
noncomputable def centeredBand {I : Type*} {d : ℕ} (u : I → Fin d → ℝ)
    (h : ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ abs (|dot (u i) (u j)| - kllS d) ≤ h
  symm := by
    constructor
    intro i j hij
    refine ⟨Ne.symm hij.1, ?_⟩
    have hc : dot (u j) (u i) = dot (u i) (u j) := by
      unfold dot
      exact sum_congr rfl fun a _ => mul_comm _ _
    rw [hc]
    exact hij.2
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The explicit band-gap coefficient. -/
noncomputable def bandGap (d m : ℕ) (h : ℝ) : ℝ :=
  kllC d * h^2 * ((d : ℝ) * (1 - (1 - 1 / (m : ℝ)) *
    (1 - (kllS d - h)^2)) - 1)

/-- Excluding a sufficiently large clique in a centered correlation band
of unit vectors improves the universal spherical bound. -/
theorem spherical_gap_of_clique_bound {I : Type*} [Fintype I] {d m : ℕ}
    (hd : 2 ≤ d) (hm : 0 < m)
    (u : I → Fin d → ℝ) (ν : I → ℝ) (h : ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu : ∀ i, dot (u i) (u i) = 1)
    (hh : 0 ≤ h) (hhs : h ≤ kllS d) (hdiag : h < 1 - kllS d)
    (h0 : (∑ i, ν i)^2 ≤ (d : ℝ))
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1)
    (hcl : (centeredBand u h).cliqueNum ≤ m) :
    (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) ≤
      kllBound d - bandGap d m h := by
  classical
  have hs := kllS_pos d
  have hc := kllC_pos d
  have hs1 : kllS d ≤ 1 := by linarith
  have ht (i j : I) : 0 ≤ |dot (u i) (u j)| ∧ |dot (u i) (u j)| ≤ 1 :=
    ⟨abs_nonneg _, dot_abs_le_one _ _ (hu i) (hu j)⟩
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hband := orderedAdjWeight_le_clique (centeredBand u h) ν hν hm hcl
  have heq : orderedAdjWeight (centeredBand u h) ν =
      ∑ i, ∑ j, if abs (|dot (u i) (u j)| - kllS d) ≤ h then ν i * ν j else 0 := by
    unfold orderedAdjWeight
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      have hn : ¬ abs (|dot (u i) (u i)| - kllS d) ≤ h := by
        rw [hu i, abs_one, abs_of_nonneg (sub_nonneg.mpr hs1)]
        exact not_le_of_gt hdiag
      simp [centeredBand, hn]
    · simp [centeredBand, hij]
  rw [heq] at hband
  have hA : kllC d * h ^ 2 ≤ kllA d := by
    unfold kllA
    apply mul_le_mul_of_nonneg_left _ hc.le
    have hsq : h ^ 2 ≤ (kllS d)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhs) (add_nonneg hs.le hh)]
    have hp : 0 ≤ 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) := by positivity
    nlinarith [mul_nonneg (show 0 ≤ 2 * kllS d by positivity) (sq_nonneg (kllS d))]
  have h2abs : (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|^2) ≤ 1 := by
    simpa only [sq_abs] using h2
  have hloss := band_gap_of_weight_bound ν (fun i j => |dot (u i) (u j)|)
    hν ht hs.le hs1 hh hhs hc.le hmreal hA h0 h2abs hband
  change bandGap d m h ≤ kllA d * ((d : ℝ) - (∑ i, ν i)^2) +
    ∑ i, ∑ j, ν i * ν j * kllQ d |dot (u i) (u j)| at hloss
  have hslack := spherical_slack hd u ν hν hu h0 h2
  have hb := mul_nonneg (kllB_pos hd).le (sub_nonneg.mpr h2)
  linarith

end KLLChordalGap
