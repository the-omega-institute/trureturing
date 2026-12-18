/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeBackward
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeBackward
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In a field with a linear order, a slope whose backward reading, t / (lam (1 - t)) below 1 and lam (t - 1) otherwise, reaches a vertex is a vertex when the reached value is 1 or lam is nonzero; for a positive constant lam in a linearly ordered field, a slope is a vertex exactly when its backward reading reaches 1, and exactly when its n-th reading is a vertex or is 0 after an earlier reading 1; a set closed under the backward step that misses 1 contains no vertex, and when lam^m (1 + lam^2) = 1 no slope whose backward reading reaches 2, lam or some u_k, with k unbounded and u_k (1 - lam) = lam^k (1 + lam) - lam, is a vertex. -/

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
`t ↦ lam * t / (1 + lam * t)` and `t ↦ 1 + t / lam`. The backward step `edgeBack lam` takes
`t / (lam * (1 - t))` below `1` and `lam * (t - 1)` otherwise; for a positive constant in a
linearly ordered field it inverts both maps on positive slopes. In a field with any
linear order (the order only selects the branch), a slope whose backward reading reaches a vertex
is a vertex when the reached value is `1` or the constant is nonzero. In a linearly ordered field
with a positive constant, a slope is a vertex exactly when its backward reading reaches `1`, so a
set closed under the backward step that misses `1` contains no vertex. Vertexhood can be tested at
any step of the reading: a slope is a vertex exactly when its `n`-th reading is a vertex, or that
reading is `0` and an earlier reading is `1`; the readings of a vertex are vertices up to the step
that reads `1` and `0` afterwards. When
`lam ^ m * (1 + lam ^ 2) = 1`, the set `2, lam, u_0, …, u_(m+1)` with
`u_k * (1 - lam) = lam ^ k * (1 + lam) - lam` is mapped into itself by the backward step and does
not contain `1`, and `u_k` is negative for `k ≥ m + 2`. So no slope whose backward reading reaches
`2`, `lam` or any `u_k` is a vertex.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward

open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision

section Branch

variable {F : Type*} [Field F] [LinearOrder F]

/-- One step of the backward reading on an edge. -/
def edgeBack (lam t : F) : F := if t < 1 then t / (lam * (1 - t)) else lam * (t - 1)

/-- For a nonzero constant, a slope whose backward step is a vertex is a vertex. -/
private theorem edgeVertex_of_edgeBack {lam t : F} (hlam : lam ≠ 0)
    (hv : EdgeVertex lam (edgeBack lam t)) : EdgeVertex lam t := by
  by_cases hlt : t < 1
  · rw [edgeBack, ite_eq_left hlt] at hv
    have h1 : (1 - t) ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt).symm
    have e : lam * (t / (lam * (1 - t))) / (1 + lam * (t / (lam * (1 - t)))) = t := by
      have e1 : lam * (t / (lam * (1 - t))) = t / (1 - t) := by field_simp
      have e2 : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp; ring
      rw [e1, e2]; field_simp
    have := EdgeVertex.left hv
    rwa [e] at this
  · rw [edgeBack, ite_eq_right hlt] at hv
    have e : 1 + lam * (t - 1) / lam = t := by field_simp; ring
    have := EdgeVertex.right hv
    rwa [e] at this

/-- A slope whose backward reading reaches a vertex is a vertex, when the reached value is `1` or
the constant is nonzero; the order need not be compatible with the field operations. -/
theorem edgeVertex_of_iterate_edgeBack {lam t : F} {n : ℕ}
    (hv : EdgeVertex lam ((edgeBack lam)^[n] t))
    (h : (edgeBack lam)^[n] t = 1 ∨ lam ≠ 0) : EdgeVertex lam t := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · -- the backward step is constantly `0`, so only `n = 0` reaches `1`
    have h1 := h.resolve_right (fun h0 => h0 rfl)
    cases n with
    | zero => exact hv
    | succ n =>
      have h0 : ∀ s : F, edgeBack 0 s = 0 := by
        intro s; unfold edgeBack; split_ifs <;> simp
      rw [Function.iterate_succ_apply, h0 t, Function.iterate_fixed (h0 0)] at h1
      exact absurd h1 zero_ne_one
  · induction n generalizing t with
    | zero => exact hv
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hv
      exact edgeVertex_of_edgeBack hlam (ih hv (Or.inr hlam))

end Branch

section Ordered

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The backward step inverts the left map on positive slopes. -/
private theorem edgeBack_left {lam t : F} (hlam : 0 < lam) (ht : 0 < t) :
    edgeBack lam (lam * t / (1 + lam * t)) = t := by
  have h1 : 0 < lam * t := mul_pos hlam ht
  have h2 : (0 : F) < 1 + lam * t := by linarith
  have hlt : lam * t / (1 + lam * t) < 1 := by rw [div_lt_one h2]; linarith
  rw [edgeBack, ite_eq_left hlt]
  field_simp
  ring

/-- The backward step inverts the right map on positive slopes. -/
private theorem edgeBack_right {lam t : F} (hlam : 0 < lam) (ht : 0 < t) :
    edgeBack lam (1 + t / lam) = t := by
  have hlt : ¬ (1 + t / lam < 1) := by have := div_pos ht hlam; linarith
  rw [edgeBack, ite_eq_right hlt]
  field_simp
  ring

/-- For a positive constant, a slope is a vertex exactly when the backward reading reaches `1`. -/
theorem edgeVertex_iff_exists_iterate {lam : F} (hlam : 0 < lam) (t : F) :
    EdgeVertex lam t ↔ ∃ n : ℕ, (edgeBack lam)^[n] t = 1 := by
  refine ⟨fun h => ?_, fun ⟨_, hn⟩ =>
    edgeVertex_of_iterate_edgeBack (by rw [hn]; exact EdgeVertex.root) (Or.inl hn)⟩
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

/-- After `1` the backward reading is `0` forever. -/
private theorem iterate_edgeBack_one (lam : F) (n : ℕ) : (edgeBack lam)^[n + 1] 1 = 0 := by
  have h0 : edgeBack lam 0 = 0 := by simp [edgeBack]
  have h1 : edgeBack lam 1 = 0 := by simp [edgeBack]
  rw [Function.iterate_succ_apply, h1, Function.iterate_fixed h0]

/-- For a positive constant, a slope is a vertex exactly when its `n`-th backward reading is a
vertex, or that reading is `0` and an earlier reading is `1`: the readings of a vertex are
vertices up to the step that reads `1` and `0` afterwards. -/
theorem edgeVertex_iff_iterate_edgeBack {lam : F} (hlam : 0 < lam) (t : F) (n : ℕ) :
    EdgeVertex lam t ↔
      EdgeVertex lam ((edgeBack lam)^[n] t) ∨
        ((edgeBack lam)^[n] t = 0 ∧ ∃ j < n, (edgeBack lam)^[j] t = 1) := by
  refine ⟨fun hv => ?_, fun h => ?_⟩
  · obtain ⟨N, hN⟩ := (edgeVertex_iff_exists_iterate hlam t).1 hv
    rcases le_or_gt n N with hle | hlt
    · -- the `n`-th reading reads back to `1` in `N - n` more steps
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hd : (edgeBack lam)^[d] ((edgeBack lam)^[n] t) = 1 := by
        rw [← Function.iterate_add_apply, add_comm]; exact hN
      exact Or.inl
        (edgeVertex_of_iterate_edgeBack (by rw [hd]; exact EdgeVertex.root) (Or.inl hd))
    · -- the `n`-th reading is `1` read `n - N ≥ 1` more steps
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      refine Or.inr ⟨?_, N, by omega, hN⟩
      rw [show N + d + 1 = (d + 1) + N by omega, Function.iterate_add_apply, hN,
        iterate_edgeBack_one]
  · rcases h with hv | ⟨-, j, -, hj⟩
    · exact edgeVertex_of_iterate_edgeBack hv (Or.inr hlam.ne')
    · exact edgeVertex_of_iterate_edgeBack (by rw [hj]; exact EdgeVertex.root) (Or.inl hj)

/-- For `lam ^ m * (1 + lam ^ 2) = 1`: `lam < 1`, `1 < lam ^ k * (1 + lam)` for `k ≤ m` and
`lam ^ k * (1 + lam) < 1` for `m + 1 ≤ k`. -/
private theorem cycle_bounds {lam : F} (hlam : 0 < lam) {m : ℕ}
    (h : lam ^ m * (1 + lam ^ 2) = 1) : lam < 1 ∧ (∀ k ≤ m, 1 < lam ^ k * (1 + lam)) ∧
      ∀ k, m + 1 ≤ k → lam ^ k * (1 + lam) < 1 := by
  have hlt : lam < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ lam ^ m := one_le_pow₀ hge
    have h2 : 1 ≤ lam ^ 2 := one_le_pow₀ hge
    nlinarith
  have hpm : 0 < lam ^ m := pow_pos hlam m
  refine ⟨hlt, fun k hk => ?_, fun k hk => ?_⟩
  · have hsq : lam ^ 2 < lam := by nlinarith
    have hp : lam ^ m ≤ lam ^ k := pow_le_pow_of_le_one hlam.le hlt.le hk
    have h3 : lam ^ m * lam ^ 2 < lam ^ m * lam := mul_lt_mul_of_pos_left hsq hpm
    have h4 := mul_le_mul_of_nonneg_right hp (by linarith : (0 : F) ≤ 1 + lam)
    nlinarith
  · -- `lam ^ (m + 1) * (1 + lam) = lam ^ m * (lam + lam ^ 2) < lam ^ m * (1 + lam ^ 2) = 1`
    have h3 : lam ^ (m + 1) * (1 + lam) < 1 := by
      have e : lam ^ (m + 1) * (1 + lam) = lam ^ m * (lam + lam ^ 2) := by ring
      rw [e, ← h]
      exact mul_lt_mul_of_pos_left (by linarith) hpm
    have hp : lam ^ k ≤ lam ^ (m + 1) := pow_le_pow_of_le_one hlam.le hlt.le hk
    have h4 := mul_le_mul_of_nonneg_right hp (by linarith : (0 : F) ≤ 1 + lam)
    linarith

/-- For `lam ^ m * (1 + lam ^ 2) = 1` no point of the set `2, lam, u_0, …, u_(m+1)` is a vertex:
the set is mapped into itself by the backward step and does not contain `1`. -/
private theorem not_edgeVertex_of_mem_cycle {lam : F} (hlam : 0 < lam) (m : ℕ)
    (h : lam ^ m * (1 + lam ^ 2) = 1) {t : F}
    (hC : t = 2 ∨ t = lam ∨ ∃ k ≤ m + 1, t * (1 - lam) = lam ^ k * (1 + lam) - lam) :
    ¬ EdgeVertex lam t := by
  obtain ⟨hlt, hbig, -⟩ := cycle_bounds hlam h
  have hpos1 : 0 < 1 - lam := by linarith
  -- `u_k * (1 - lam) > 1 - lam` for `k ≤ m`
  have hcbig : ∀ k ≤ m, 1 - lam < lam ^ k * (1 + lam) - lam := by
    intro k hk; have := hbig k hk; linarith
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
      rw [edgeBack, ite_eq_right (by norm_num)]; ring
    · -- `lam ↦ u_0 = 1 / (1 - lam)`
      refine Or.inr (Or.inr ⟨0, by omega, ?_⟩)
      rw [edgeBack, ite_eq_left hlt]
      field_simp
      ring
    · rcases Nat.lt_or_ge k (m + 1) with hk2 | hk2
      · -- `u_k > 1` and `u_k ↦ u_(k+1)`
        have hbig := hcbig k (by omega)
        have ht1 : ¬ t < 1 := by
          intro hlt1
          nlinarith
        refine Or.inr (Or.inr ⟨k + 1, by omega, ?_⟩)
        rw [edgeBack, ite_eq_right ht1, pow_succ]
        linear_combination lam * hk'
      · -- `u_(m+1) = lam ^ 2 / (1 + lam ^ 2) < 1` and `u_(m+1) ↦ lam`
        have hkm : k = m + 1 := by omega
        subst hkm
        have h5 := hlast t hk'
        have ht1 : t < 1 := by nlinarith [sq_nonneg lam]
        refine Or.inr (Or.inl ?_)
        rw [edgeBack, ite_eq_left ht1]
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

/-- For `lam ^ m * (1 + lam ^ 2) = 1`, no slope whose backward reading reaches `2`, `lam` or some
`u_k`, with `u_k * (1 - lam) = lam ^ k * (1 + lam) - lam` and `k` unbounded, is a vertex. For
`k ≤ m + 1` these are the points of a set mapped into itself by the backward step; for `k ≥ m + 2`
they are negative, while by `edgeVertex_iff_iterate_edgeBack` each reading of a vertex is a vertex,
hence positive, or `0`. -/
theorem not_edgeVertex_of_cycle {lam : F} (hlam : 0 < lam) (m : ℕ)
    (h : lam ^ m * (1 + lam ^ 2) = 1) {t : F}
    (hC : ∃ n, ((edgeBack lam)^[n] t = 2 ∨ (edgeBack lam)^[n] t = lam ∨
      ∃ k, (edgeBack lam)^[n] t * (1 - lam) = lam ^ k * (1 + lam) - lam)) :
    ¬ EdgeVertex lam t := by
  obtain ⟨n, hn⟩ := hC
  intro hv
  obtain ⟨hlt1, hbig, hsmall⟩ := cycle_bounds hlam h
  rcases (edgeVertex_iff_iterate_edgeBack hlam t n).1 hv with hvn | ⟨h0, -⟩
  · -- the `n`-th reading is a vertex, hence positive
    rcases hn with h2 | h2 | ⟨k, hk'⟩
    · exact not_edgeVertex_of_mem_cycle hlam m h (Or.inl h2) hvn
    · exact not_edgeVertex_of_mem_cycle hlam m h (Or.inr (Or.inl h2)) hvn
    · rcases le_or_gt k (m + 1) with hk | hk
      · exact not_edgeVertex_of_mem_cycle hlam m h (Or.inr (Or.inr ⟨k, hk, hk'⟩)) hvn
      · -- `k ≥ m + 2`: `u_k * (1 - lam) = lam * (lam ^ (k - 1) * (1 + lam) - 1) < 0`
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
        have hs := hsmall (m + 1 + j) (by omega)
        have e : (edgeBack lam)^[n] t * (1 - lam) =
            lam * (lam ^ (m + 1 + j) * (1 + lam) - 1) := by
          rw [hk']; ring
        have hneg : (edgeBack lam)^[n] t * (1 - lam) < 0 := by
          rw [e]; exact mul_neg_of_pos_of_neg hlam (by linarith)
        have hpos : 0 < (edgeBack lam)^[n] t * (1 - lam) :=
          mul_pos (pos_of_edgeVertex hlam hvn) (by linarith)
        linarith
  · -- the `n`-th reading is `0`, which is none of the listed values
    rw [h0] at hn
    rcases hn with h2 | h2 | ⟨k, hk'⟩
    · norm_num at h2
    · exact absurd h2 hlam.ne
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hk'
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hkpos
        -- `lam ^ j * (1 + lam) = 1`, impossible for `j ≤ m` and for `m + 1 ≤ j`
        have e : lam * (lam ^ j * (1 + lam) - 1) = 0 := by
          rw [zero_mul, zero_add, pow_succ] at hk'; linear_combination -hk'
        have e2 := (mul_eq_zero.1 e).resolve_left hlam.ne'
        rcases le_or_gt j m with hj | hj
        · have := hbig j hj; linarith
        · have := hsmall j (by omega); linarith

end Ordered

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
