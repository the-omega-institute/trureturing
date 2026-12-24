/- GID: D5/S3/Combinatorics/SquareTilings/PriorityEntropy
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop priority entropy for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.PriorityOrder

/-! Develop priority entropy for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {M V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem finitePriorityEntropy_bound {m : ℕ} (hm : 0 < m)
    (vertices : E → Finset V) (edgeOf : M → V → E)
    (matchings : Finset M) (hNonempty : matchings.Nonempty)
    (r D : ℕ) (hr : r ≠ 0) (hD : 0 < D)
    (hSize : ∀ e, (vertices e).card = r)
    (hDegree : ∀ v, (Finset.univ.filter (fun e => v ∈ vertices e)).card = D)
    (hMem : ∀ a ∈ matchings, ∀ v, v ∈ vertices (edgeOf a v))
    (hSame : ∀ a ∈ matchings, ∀ v u, u ∈ vertices (edgeOf a v) → edgeOf a u = edgeOf a v)
    (hInj : Set.InjOn edgeOf (↑matchings : Set M))
    (bad : M → V → Finset E) (B : ℝ)
    (hBad : ∀ a ∈ matchings, ∀ v, bad a v ⊆ Finset.univ.filter (fun e => v ∈ vertices e))
    (hGood : ∀ a ∈ matchings, ∀ v, ∀ e ∈ Finset.univ.filter (fun e => v ∈ vertices e),
      e ∉ bad a v →
        Set.InjOn (edgeOf a) (↑((vertices e).erase v) : Set V) ∧
          ∀ u ∈ (vertices e).erase v, edgeOf a v ≠ edgeOf a u)
    (hBadSum : ∀ a ∈ matchings, ∑ v, ((bad a v).card : ℝ) ≤ (Fintype.card V : ℝ) * B) :
    Real.log matchings.card - (Fintype.card V : ℝ) / r * Real.log D ≤
      (Fintype.card V : ℝ) * ∑ k : Fin m,
        ((1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ (r - 1)) *
          Real.log (B / D + (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((r - 1) * r)) := by
  classical
  let q (k : Fin m) : ℝ := 1 / (m : ℝ) * ((k : ℕ) / (m : ℝ)) ^ (r - 1)
  let p (k : Fin m) : ℝ := (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((r - 1) * r)
  let denom : ℝ := Fintype.card (V → Fin m)
  let N : ℝ := Fintype.card V
  let L : ℝ := Real.log matchings.card - N / r * Real.log D
  let bound : ℝ := N * ∑ k : Fin m, q k * Real.log (B / D + p k)
  let cost (a : M) (label : V → Fin m) :=
    centeredMatchingExposureCost vertices edgeOf a D [] (priorityOrder label)
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDenom : 0 < denom := by
    dsimp [denom]
    exact_mod_cast Fintype.card_pos_iff.mpr
      (show Nonempty (V → Fin m) from ⟨fun _ => ⟨0, hm⟩⟩)
  have hUpper (a : M) (ha : a ∈ matchings) : (∑ label, cost a label) / denom ≤ bound := by
    let term (v : V) (label : V → Fin m) := centeredExposureContribution vertices edgeOf a D
      (earlierVertices (priorityOrder label) v) v
    have hCost (label : V → Fin m) : cost a label = ∑ v, term v label :=
      centeredMatchingExposureCost_eq_vertexSum label vertices edgeOf a D
    have hJensen (k : Fin m) :
        (∑ v, Real.log (((bad a v).card : ℝ) / D + p k)) ≤ N * Real.log (B / D + p k) := by
      apply sum_log_le_of_sum_le
      · intro v hv
        dsimp [p]
        positivity
      · simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
        change (∑ v, ((bad a v).card : ℝ)) / D + N * p k ≤ N * (B / D + p k)
        rw [mul_add, ← mul_div_assoc]
        exact add_le_add (div_le_div_of_nonneg_right (hBadSum a ha) hD'.le) le_rfl
    calc
      _ = ∑ v, (∑ label, term v label) / denom := by
        simp only [hCost, ← Finset.sum_div]
        rw [Finset.sum_comm]
      _ ≤ ∑ v : V, ∑ k : Fin m, q k * Real.log (((bad a v).card : ℝ) / D + p k) := by
        apply Finset.sum_le_sum
        intro v hv
        simpa only [hDegree v] using averagedCenteredExposureContribution_le (m := m)
          vertices edgeOf a (hMem a ha) (hSame a ha) v r hSize (bad a v) (hBad a ha v) (hGood a ha v)
      _ ≤ bound := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, bound]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hJensen k) (by positivity)
  have hLower (label : V → Fin m) : (matchings.card : ℝ) * L ≤ ∑ a ∈ matchings, cost a label :=
    count_mul_log_le_centeredMatchingExposure_sum vertices edgeOf matchings (priorityOrder label)
      D r hr (mem_priorityOrder label) hMem hSame (fun a ha v => hSize (edgeOf a v))
      (fun a ha b hb h => hInj ha hb (funext fun v => h v (mem_priorityOrder label v)))
  have hAverage : (matchings.card : ℝ) * L ≤ ∑ a ∈ matchings, (∑ label, cost a label) / denom := by
    have hCompared := Finset.sum_le_sum (s := (Finset.univ : Finset (V → Fin m)))
      (fun label _ => hLower label)
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at hCompared ⊢
    rw [Finset.sum_comm]
    apply (le_div_iff₀ hDenom).mpr
    simpa only [denom, Finset.card_univ, mul_comm (Fintype.card (V → Fin m) : ℝ)] using hCompared
  have hBound : (matchings.card : ℝ) * L ≤ (matchings.card : ℝ) * bound := by
    apply hAverage.trans
    simpa using Finset.sum_le_sum hUpper
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hNonempty.card_pos)).mp hBound

end GKWSquareStage

end GKW
