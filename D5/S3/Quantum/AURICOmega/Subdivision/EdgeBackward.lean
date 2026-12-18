/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeBackward
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeBackward
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In a field with a linear order, a slope whose backward reading, t / (lam (1 - t)) below 1 and lam (t - 1) otherwise, reaches 1 is a vertex of the edge subdivision; for a positive constant lam in a linearly ordered field, a slope is a vertex exactly when its backward reading reaches 1; a set closed under the backward step that misses 1 contains no vertex, and when lam^m (1 + lam^2) = 1 no point of the orbit 2, lam, u_0, ..., u_(m+1) with u_k (1 - lam) = lam^k (1 + lam) - lam is a vertex. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by
`t ↦ lam * t / (1 + lam * t)` and `t ↦ 1 + t / lam`. The backward step `edgeBack lam` inverts
them: below `1` it takes `t / (lam * (1 - t))`, otherwise `lam * (t - 1)`. Reaching `1` under
the backward step certifies a vertex for every constant in a field with any linear order; the
order only selects the branch. In a linearly ordered field with a positive constant the converse
holds, so a set closed under the backward step that misses `1` contains no vertex. When
`lam ^ m * (1 + lam ^ 2) = 1`, the backward reading of `2` enters a cycle of length `m + 3`
through `lam` that misses `1`, so no point of that orbit is a vertex.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward

open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision

section Branch

variable {F : Type*} [Field F] [LinearOrder F]

/-- One step of the backward reading on an edge. -/
def edgeBack (lam t : F) : F := if t < 1 then t / (lam * (1 - t)) else lam * (t - 1)

/-- Reaching `1` under the backward step certifies a vertex; no condition on the constant and no
compatibility of the order with the field operations. -/
theorem edgeVertex_of_iterate_edgeBack {lam t : F} {n : ℕ}
    (hn : (edgeBack lam)^[n] t = 1) : EdgeVertex lam t := by
  induction n generalizing t with
  | zero => rw [Function.iterate_zero_apply] at hn; rw [hn]; exact EdgeVertex.root
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    rcases eq_or_ne lam 0 with rfl | hlam
    · -- the backward step is constantly `0`, which is a fixed point
      have h0 : ∀ s : F, edgeBack 0 s = 0 := by
        intro s; unfold edgeBack; split_ifs <;> simp
      rw [h0 t, Function.iterate_fixed (h0 0)] at hn
      exact absurd hn zero_ne_one
    · have hv := ih hn
      by_cases hlt : t < 1
      · rw [edgeBack, if_pos hlt] at hv
        have h1 : (1 - t) ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt).symm
        have e : lam * (t / (lam * (1 - t))) / (1 + lam * (t / (lam * (1 - t)))) = t := by
          have e1 : lam * (t / (lam * (1 - t))) = t / (1 - t) := by field_simp
          have e2 : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp; ring
          rw [e1, e2]; field_simp
        have := EdgeVertex.left hv
        rwa [e] at this
      · rw [edgeBack, if_neg hlt] at hv
        have e : 1 + lam * (t - 1) / lam = t := by field_simp; ring
        have := EdgeVertex.right hv
        rwa [e] at this

end Branch

section Ordered

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The backward step inverts the left map on positive slopes. -/
private theorem edgeBack_left {lam t : F} (hlam : 0 < lam) (ht : 0 < t) :
    edgeBack lam (lam * t / (1 + lam * t)) = t := by
  have h1 : 0 < lam * t := mul_pos hlam ht
  have h2 : (0 : F) < 1 + lam * t := by linarith
  have hlt : lam * t / (1 + lam * t) < 1 := by rw [div_lt_one h2]; linarith
  rw [edgeBack, if_pos hlt]
  field_simp
  ring

/-- The backward step inverts the right map on positive slopes. -/
private theorem edgeBack_right {lam t : F} (hlam : 0 < lam) (ht : 0 < t) :
    edgeBack lam (1 + t / lam) = t := by
  have hlt : ¬ (1 + t / lam < 1) := by have := div_pos ht hlam; linarith
  rw [edgeBack, if_neg hlt]
  field_simp
  ring

/-- For a positive constant, a slope is a vertex exactly when the backward reading reaches `1`. -/
theorem edgeVertex_iff_exists_iterate {lam : F} (hlam : 0 < lam) (t : F) :
    EdgeVertex lam t ↔ ∃ n : ℕ, (edgeBack lam)^[n] t = 1 := by
  refine ⟨fun h => ?_, fun ⟨_, hn⟩ => edgeVertex_of_iterate_edgeBack hn⟩
  induction h with
  | root => exact ⟨0, rfl⟩
  | @left t ht ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by
      rw [Function.iterate_succ_apply, edgeBack_left hlam (pos_of_edgeVertex hlam ht), hn]⟩
  | @right t ht ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by
      rw [Function.iterate_succ_apply, edgeBack_right hlam (pos_of_edgeVertex hlam ht), hn]⟩

/-- A set closed under the backward step that misses `1` contains no vertex. -/
theorem not_edgeVertex_of_invariant {lam : F} (hlam : 0 < lam) {S : Set F}
    (hS : ∀ t ∈ S, edgeBack lam t ∈ S) (h1 : (1 : F) ∉ S) {t : F} (ht : t ∈ S) :
    ¬ EdgeVertex lam t := by
  rw [edgeVertex_iff_exists_iterate hlam]
  rintro ⟨n, hn⟩
  exact h1 (hn ▸ Set.MapsTo.iterate (fun s hs => hS s hs) n ht)

/-- For `lam ^ m * (1 + lam ^ 2) = 1` the backward reading of the slope `2` enters a cycle of
length `m + 3` through `lam`; no point of that orbit is a vertex. -/
theorem not_edgeVertex_of_cycle {lam : F} (hlam : 0 < lam) (m : ℕ)
    (h : lam ^ m * (1 + lam ^ 2) = 1) {t : F}
    (hC : t = 2 ∨ t = lam ∨ ∃ k ≤ m + 1, t * (1 - lam) = lam ^ k * (1 + lam) - lam) :
    ¬ EdgeVertex lam t := by
  have hlt : lam < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ lam ^ m := one_le_pow₀ hge
    have h2 : 1 ≤ lam ^ 2 := one_le_pow₀ hge
    nlinarith
  have hpos1 : 0 < 1 - lam := by linarith
  have hsq : lam ^ 2 < lam := by nlinarith
  have hpm : 0 < lam ^ m := pow_pos hlam m
  -- `u_k * (1 - lam) > 1 - lam` for `k ≤ m`
  have hcbig : ∀ k ≤ m, 1 - lam < lam ^ k * (1 + lam) - lam := by
    intro k hk
    have hp : lam ^ m ≤ lam ^ k := pow_le_pow_of_le_one hlam.le hlt.le hk
    have h3 : lam ^ m * lam ^ 2 < lam ^ m * lam := mul_lt_mul_of_pos_left hsq hpm
    have h4 := mul_le_mul_of_nonneg_right hp (by linarith : (0 : F) ≤ 1 + lam)
    nlinarith
  -- `u_(m+1) * (1 + lam ^ 2) = lam ^ 2`
  have hlast : ∀ s : F, s * (1 - lam) = lam ^ (m + 1) * (1 + lam) - lam →
      s * (1 + lam ^ 2) = lam ^ 2 := by
    intro s hs
    have : (1 - lam) * (s * (1 + lam ^ 2)) = (1 - lam) * lam ^ 2 := by
      rw [pow_succ] at hs
      linear_combination (1 + lam ^ 2) * hs + (lam * (1 + lam)) * h
    exact mul_left_cancel₀ hpos1.ne' this
  refine not_edgeVertex_of_invariant hlam
    (S := {t | t = 2 ∨ t = lam ∨ ∃ k ≤ m + 1, t * (1 - lam) = lam ^ k * (1 + lam) - lam})
    ?_ ?_ hC
  · rintro t (rfl | rfl | ⟨k, hk, hk'⟩)
    · -- `2 ↦ lam`
      refine Or.inr (Or.inl ?_)
      rw [edgeBack, if_neg (by norm_num)]; ring
    · -- `lam ↦ u_0 = 1 / (1 - lam)`
      refine Or.inr (Or.inr ⟨0, by omega, ?_⟩)
      rw [edgeBack, if_pos hlt]
      field_simp
      ring
    · rcases Nat.lt_or_ge k (m + 1) with hk2 | hk2
      · -- `u_k > 1` and `u_k ↦ u_(k+1)`
        have hbig := hcbig k (by omega)
        have ht1 : ¬ t < 1 := by
          intro hlt1
          nlinarith
        refine Or.inr (Or.inr ⟨k + 1, by omega, ?_⟩)
        rw [edgeBack, if_neg ht1, pow_succ]
        linear_combination lam * hk'
      · -- `u_(m+1) = lam ^ 2 / (1 + lam ^ 2) < 1` and `u_(m+1) ↦ lam`
        have hkm : k = m + 1 := by omega
        subst hkm
        have h5 := hlast t hk'
        have ht1 : t < 1 := by nlinarith [sq_nonneg lam]
        refine Or.inr (Or.inl ?_)
        rw [edgeBack, if_pos ht1]
        have h1t : 0 < 1 - t := by linarith
        rw [div_eq_iff (mul_pos hlam h1t).ne']
        linear_combination h5
  · rintro (h2 | h2 | ⟨k, hk, hk'⟩)
    · norm_num at h2
    · linarith
    · rcases Nat.lt_or_ge k (m + 1) with hk2 | hk2
      · have := hcbig k (by omega); linarith
      · have hkm : k = m + 1 := by omega
        subst hkm
        have := hlast 1 hk'
        linarith

end Ordered

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
