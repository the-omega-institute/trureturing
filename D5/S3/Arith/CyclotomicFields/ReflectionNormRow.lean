/- GID: D5/S3/Arith/CyclotomicFields/ReflectionNormRow
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionNormRow
   mirror-E: none(waiver:reflection-norm-calibration)
   anchors: []
   utility: none
   digest: A calibrated nonzero scale of the wild row preserves the golden-target criterion. -/
import D5.S3.Arith.CyclotomicFields.ReflectionTwoResidues

namespace D5.S3.Arith.CyclotomicFields.ReflectionNormRow

variable {F ι : Type*} [Field F] [DecidableEq ι]

/-- Any calibrated nonzero common scale of the wild row gives the same
criterion for a golden target in its kernel. -/
theorem scaled_wild_row_criterion (s : Finset ι) (gold wild normRow : ι → F)
    (scale : F) (hscale : scale ≠ 0) (hrow : ∀ i, normRow i = scale * wild i) :
    (∃ c : ι → F, (∑ i ∈ s, c i * gold i) = 1 ∧
        (∑ i ∈ s, c i * normRow i) = 0) ↔
    (∃ i ∈ s, wild i = 0 ∧ gold i ≠ 0) ∨
    (∃ i ∈ s, ∃ j ∈ s, gold i * wild j - gold j * wild i ≠ 0) := by
  rw [ReflectionTwoResidues.twoRowCriterion]
  have hzero (i : ι) : normRow i = 0 ↔ wild i = 0 := by
    rw [hrow i, mul_eq_zero]
    simp [hscale]
  have hminor (i j : ι) :
      gold i * normRow j - gold j * normRow i =
        scale * (gold i * wild j - gold j * wild i) := by
    rw [hrow i, hrow j]
    ring
  have hnonzero (i j : ι) :
      gold i * normRow j - gold j * normRow i ≠ 0 ↔
        gold i * wild j - gold j * wild i ≠ 0 := by
    rw [hminor, mul_ne_zero_iff]
    exact ⟨And.right, fun h => ⟨hscale, h⟩⟩
  simp only [hzero, hnonzero]

end D5.S3.Arith.CyclotomicFields.ReflectionNormRow
