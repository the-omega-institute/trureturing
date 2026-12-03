/- GID: D5/S3/Observer/Conditioning/WeightedScalarCalibration
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/WeightedScalarCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least common tolerance for a nonempty family of scalar calibrations is the supremum of its pairwise weighted discrepancies, and it is attained. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.WeightedScalarCalibration

def gaps {ι : Type*} (c w : ι → ℝ) : Set ℝ :=
  Set.range (fun p : ι × ι => |c p.1 - c p.2| / (w p.1 + w p.2))

/-- Real scalar calibrations with positive tolerance weights have a common fit precisely at
and above the supremum of their pairwise normalized gaps. -/
theorem common_tolerance {ι : Type*} [Nonempty ι] (c w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (bounded : BddAbove (gaps c w)) (M : ℝ) :
    (∃ k : ℝ, ∀ i, |k - c i| ≤ M * w i) ↔ sSup (gaps c w) ≤ M := by
  let i₀ : ι := Classical.choice inferInstance
  constructor
  · rintro ⟨k, fit⟩
    have nonempty : (gaps c w).Nonempty := ⟨_, ⟨(i₀,i₀),rfl⟩⟩
    apply csSup_le nonempty
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply (div_le_iff₀ (add_pos (hw i) (hw j))).mpr
    calc
      |c i-c j| ≤ |c i-k|+|k-c j| := abs_sub_le _ _ _
      _ ≤ M*w i+M*w j := add_le_add (by simpa only [abs_sub_comm (c i) k] using fit i) (fit j)
      _ = _ := (mul_add _ _ _).symm
  · intro upper
    have cross (i j : ι) : c i-M*w i ≤ c j+M*w j := by
      have member : |c i-c j|/(w i+w j) ∈ gaps c w := ⟨(i,j),rfl⟩
      have pair := (div_le_iff₀ (add_pos (hw i) (hw j))).mp ((le_csSup bounded member).trans upper)
      have top := (abs_le.mp pair).2
      linarith
    let lows := Set.range (fun i => c i-M*w i)
    have nonempty : lows.Nonempty := ⟨_,⟨i₀,rfl⟩⟩
    have ub (j : ι) : ∀ z ∈ lows, z ≤ c j+M*w j := by
      rintro _ ⟨i,rfl⟩
      exact cross i j
    have boundedLows : BddAbove lows := ⟨_,ub i₀⟩
    refine ⟨sSup lows, fun i => abs_le.mpr ⟨?_,?_⟩⟩
    · have left : c i-M*w i ≤ sSup lows := le_csSup boundedLows ⟨i,rfl⟩
      linarith
    · have right := csSup_le nonempty (ub i)
      linarith

end D5.S3.Observer.Conditioning.WeightedScalarCalibration
