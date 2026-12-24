/- GID: D5/S3/Combinatorics/GilLopezWeiner/PrimitiveFactorization
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unique primitive factorization of interval permutation words. -/

import Mathlib.Data.List.Basic
import OmegaMath.Combinatorics.PrimitiveFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Gil–Lopez–Weiner, arXiv:2311.18227v3, §2.
The factors use absolute values and adjacent alphabets share one endpoint. -/

namespace GilLopezWeiner

export Omega.PrimitiveFactorization (Avoids1324 Frame split_reconstruct split_valid
  split_join split_unique join_valid shift_valid compose_suffix suffix_blocks_decreasing
  compose_valid factorization_suffix)

namespace Frame
export Omega.PrimitiveFactorization.Frame (mk lo hi left middle suffix word Valid
  Primitive distance shift join split unshift suffixBlocks Factors compose)
end Frame

/-- Corollary 2.5. The number of primitive factors is the endpoint distance. -/
theorem factorization {f : Frame} (hf : f.Valid) :
    ∃! ps : List Frame, Frame.Factors f.lo f.hi ps ∧
      Frame.compose ps = f ∧ ps.length = f.distance := by
  exact Omega.PrimitiveFactorization.factorization hf

/-- The distance in the paper counts positions in the original list. -/
theorem distance_eq_index_difference {f : Frame} (hf : f.Valid) :
    f.word.idxOf f.hi - f.word.idxOf f.lo = f.distance := by
  have hleft₁ : f.lo ∉ f.left := fun hx =>
    (Nat.lt_irrefl _) (hf.interior f.lo (by simp [hx])).1
  have hleft₂ : f.hi ∉ f.left := fun hx =>
    (Nat.lt_irrefl _) (hf.interior f.hi (by simp [hx])).2
  have hmid : f.hi ∉ f.middle := fun hx =>
    (Nat.lt_irrefl _) (hf.interior f.hi (by simp [hx])).2
  have hne : f.lo ≠ f.hi := Nat.ne_of_lt hf.1
  simp [Frame.word, Frame.distance, List.idxOf_append_of_notMem, List.idxOf_cons_ne,
    hleft₁, hleft₂, hmid, hne]

/-- Every interval permutation whose minimum precedes its maximum has the
exact prefix/middle/suffix representation used in Definition 2.2. -/
theorem frame_of_word {lo hi : Nat} {w : List Nat}
    (hlt : lo < hi) (hp : w.Perm (List.range' lo (hi + 1 - lo)))
    (ha : Avoids1324 w) (ho : w.idxOf lo < w.idxOf hi) :
    ∃ f : Frame, f.Valid ∧ f.lo = lo ∧ f.hi = hi ∧ f.word = w := by
  have hn := hp.nodup_iff.mpr List.nodup_range'
  have hm : lo ∈ w := hp.mem_iff.mpr (Omega.PrimitiveFactorization.range'_mem.mpr (by omega))
  have hh : hi ∈ w := hp.mem_iff.mpr (Omega.PrimitiveFactorization.range'_mem.mpr (by omega))
  obtain ⟨left, right, rfl⟩ := List.append_of_mem hm
  have hnl : lo ∉ left := by
    intro hx
    exact (List.nodup_append.mp hn).2.2 lo hx lo (by simp) rfl
  have hnh : hi ∉ left := by
    intro hx
    have hiIdx := List.idxOf_append_of_mem (l₂ := lo :: right) hx
    have loIdx := List.idxOf_append_of_notMem (l₂ := lo :: right) hnl
    rw [hiIdx, loIdx, List.idxOf_cons_self, Nat.add_zero] at ho
    have hiLt := List.idxOf_lt_length_of_mem hx
    omega
  have hr : hi ∈ right := by
    simpa [hnh, Nat.ne_of_gt hlt] using hh
  obtain ⟨middle, suffix, rfl⟩ := List.append_of_mem hr
  exact ⟨⟨lo, hi, left, middle, suffix⟩, ⟨hlt, hp, ha⟩, rfl, rfl, rfl⟩

end GilLopezWeiner
