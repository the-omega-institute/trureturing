/- GID: D5/S3/Combinatorics/SquareTilings/PriorityAverage
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop priority average for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.PriorityGrid

/-! Develop priority average for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

theorem sum_log_le_of_sum_le {A : Type*} (s : Finset A) (x : A → ℝ) (b : ℝ)
    (hPos : ∀ a ∈ s, 0 < x a) (hSum : ∑ a ∈ s, x a ≤ (s.card : ℝ) * b) :
    ∑ a ∈ s, Real.log (x a) ≤ (s.card : ℝ) * Real.log b := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let n : ℝ := s.card
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hs.card_pos
  have hWeight : ∑ _ ∈ s, (1 / n : ℝ) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    change n * (1 / n) = 1
    exact mul_one_div_cancel hn.ne'
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (w := fun _ => 1 / n) (p := x) (fun a ha => by positivity) hWeight hPos
  simp only [smul_eq_mul, one_div, ← div_eq_inv_mul, ← Finset.sum_div] at hJ
  have hMean : (∑ a ∈ s, x a) / n ≤ b := (div_le_iff₀ hn).mpr (by linarith [hSum])
  have hMeanPos : 0 < (∑ a ∈ s, x a) / n :=
    div_pos (Finset.sum_pos hPos hs) hn
  simpa only [mul_comm (Real.log b) n] using
    (div_le_iff₀ hn).mp (hJ.trans (Real.log_le_log hMeanPos hMean))

variable {M V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

omit [Fintype V] [DecidableEq E] in
theorem exposureCandidates_subset_incident
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M) (seen : List V) (v : V) :
    exposureCandidates vertices edgeOf original seen v ⊆ Finset.univ.filter (fun e => v ∈ vertices e) := by
  intro e he
  simp only [exposureCandidates, Finset.mem_filter] at he
  exact Finset.mem_filter.mpr ⟨he.1, he.2.1⟩

theorem summedCandidateCount_le {m : ℕ}
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (k : Fin m) (v : V) (r : ℕ) (hSize : ∀ e, (vertices e).card = r)
    (bad : Finset E) (hBad : bad ⊆ Finset.univ.filter (fun e => v ∈ vertices e))
    (hGood : ∀ e ∈ Finset.univ.filter (fun e => v ∈ vertices e), e ∉ bad →
      Set.InjOn (edgeOf original) (↑((vertices e).erase v) : Set V) ∧
        ∀ u ∈ (vertices e).erase v, edgeOf original v ≠ edgeOf original u)
    (seen : (V → Fin m) → List V)
    (hSeen : ∀ (label : V → Fin m) u, label v < label u → u ∈ seen label) :
    let strict := (vertices (edgeOf original v)).erase v
    let labels := Fintype.piFinset (priorityConstraints k v strict ∅)
    let degree := (Finset.univ.filter (fun e => v ∈ vertices e)).card
    (∑ l ∈ labels, ((exposureCandidates vertices edgeOf original (seen l) v).card : ℝ)) /
        (Fintype.card (V → Fin m) : ℝ) ≤
      ((1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ (r - 1)) *
        ((bad.card : ℝ) + (degree : ℝ) * (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((r - 1) * r)) := by
  classical
  let strict := (vertices (edgeOf original v)).erase v
  let labels := Fintype.piFinset (priorityConstraints k v strict ∅)
  let incident := Finset.univ.filter (fun e => v ∈ vertices e)
  let q : ℝ := (1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ (r - 1)
  let p : ℝ := (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((r - 1) * r)
  let denom := (Fintype.card (V → Fin m) : ℝ)
  let cand (l : V → Fin m) := exposureCandidates vertices edgeOf original (seen l) v
  change (∑ l ∈ labels, ((cand l).card : ℝ)) / denom ≤ q * ((bad.card : ℝ) + incident.card * p)
  have hLabels : (labels.card : ℝ) / denom = q := by
    dsimp [labels, denom, q]
    rw [priorityConstraints_probability k v strict ∅ (Finset.notMem_erase v _) (by simp) (by simp)]
    have hCard : strict.card = r - 1 := by
      dsimp [strict]
      rw [Finset.card_erase_of_mem (hMem v), hSize]
    simp [hCard]
  have hCand (l : V → Fin m) : cand l ⊆ incident := by
    exact exposureCandidates_subset_incident vertices edgeOf original (seen l) v
  have hSwap :
      (∑ l ∈ labels, ((cand l).card : ℝ)) =
        ∑ e ∈ incident, ((labels.filter (fun l => e ∈ cand l)).card : ℝ) := by
    calc
      _ = ∑ l ∈ labels, ∑ e ∈ incident, if e ∈ cand l then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
        have hFilter : incident.filter (fun e => e ∈ cand l) = cand l := by
          ext e
          exact ⟨fun he => (Finset.mem_filter.mp he).2,
            fun he => Finset.mem_filter.mpr ⟨hCand l he, he⟩⟩
        rw [hFilter]
      _ = ∑ e ∈ incident, ∑ l ∈ labels, if e ∈ cand l then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        simp
  have hBound e (he : e ∈ incident) :
      ((labels.filter (fun l => e ∈ cand l)).card : ℝ) / denom ≤
        (if e ∈ bad then q else q * p) := by
    by_cases hb : e ∈ bad
    · rw [ite_eq_left hb, ← hLabels]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (Nat.cast_nonneg _)
    · rw [ite_eq_right hb]
      obtain ⟨hDistinct, hOutside⟩ := hGood e he hb
      have h := exposureCandidate_priority_probability_le vertices edgeOf original hMem hSame k v e r
        (Finset.mem_filter.mp he).2 (fun u => hSize (edgeOf original u)) hDistinct hOutside seen hSeen
      simpa [strict, labels, cand, denom, q, p, hSize e] using h
  rw [hSwap, Finset.sum_div]
  apply (Finset.sum_le_sum hBound).trans
  have hp : 0 ≤ q * p := by positivity
  calc
    _ ≤ ∑ e ∈ incident, ((if e ∈ bad then q else 0) + q * p) := by
      apply Finset.sum_le_sum
      intro e he
      split <;> simp_all [le_add_of_nonneg_right hp]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hFilter : incident.filter (fun e => e ∈ bad) = bad := by
        ext e
        exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hBad h, h⟩⟩
      rw [hFilter]
      ring

omit [Fintype V] [DecidableEq E] in
theorem actualEdge_mem_exposureCandidates
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (seen : List V) (v : V)
    (hUncovered : ¬ ∃ u ∈ seen, v ∈ vertices (edgeOf original u)) :
    edgeOf original v ∈ exposureCandidates vertices edgeOf original seen v := by
  simp only [exposureCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hMem v, fun u hu => disjoint_matchingVertices vertices (edgeOf original) hSame ?_⟩
  intro hEq
  exact hUncovered ⟨u, hu, hEq ▸ hMem v⟩

theorem summedLogCandidateCount_le {m : ℕ}
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (k : Fin m) (v : V) (r : ℕ) (hSize : ∀ e, (vertices e).card = r)
    (bad : Finset E) (hBad : bad ⊆ Finset.univ.filter (fun e => v ∈ vertices e))
    (hGood : ∀ e ∈ Finset.univ.filter (fun e => v ∈ vertices e), e ∉ bad →
      Set.InjOn (edgeOf original) (↑((vertices e).erase v) : Set V) ∧
        ∀ u ∈ (vertices e).erase v, edgeOf original v ≠ edgeOf original u)
    (seen : (V → Fin m) → List V)
    (hLater : ∀ (label : V → Fin m) u, label v < label u → u ∈ seen label)
    (hEarlier : ∀ (label : V → Fin m) u, u ∈ seen label → label v ≤ label u)
    (hv : ∀ label, v ∉ seen label) :
    let strict := (vertices (edgeOf original v)).erase v
    let labels := Fintype.piFinset (priorityConstraints k v strict ∅)
    let degree := (Finset.univ.filter (fun e => v ∈ vertices e)).card
    (∑ l ∈ labels, (Real.log (exposureCandidates vertices edgeOf original (seen l) v).card -
        Real.log degree)) / (Fintype.card (V → Fin m) : ℝ) ≤
      ((1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ (r - 1)) *
        Real.log ((bad.card : ℝ) / degree + (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((r - 1) * r)) := by
  classical
  let strict := (vertices (edgeOf original v)).erase v
  let labels := Fintype.piFinset (priorityConstraints k v strict ∅)
  let cand (l : V → Fin m) : ℝ := (exposureCandidates vertices edgeOf original (seen l) v).card
  let D : ℝ := (Finset.univ.filter (fun e => v ∈ vertices e)).card
  let q : ℝ := (1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ (r - 1)
  let p : ℝ := (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((r - 1) * r)
  let denom : ℝ := Fintype.card (V → Fin m)
  change (∑ l ∈ labels, (Real.log (cand l) - Real.log D)) / denom ≤
    q * Real.log ((bad.card : ℝ) / D + p)
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast Finset.card_pos.mpr ⟨edgeOf original v, by simp [hMem v]⟩
  have hDenom : 0 < denom := by
    dsimp [denom]
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (V → Fin m) from ⟨fun _ => k⟩)
  have hLabels : (labels.card : ℝ) / denom = q := by
    dsimp [labels, denom, q]
    rw [priorityConstraints_probability k v strict ∅ (Finset.notMem_erase v _) (by simp) (by simp)]
    have hCard : strict.card = r - 1 := by
      dsimp [strict]
      rw [Finset.card_erase_of_mem (hMem v), hSize]
    simp [hCard]
  have hCount : (∑ l ∈ labels, cand l) / denom ≤ q * ((bad.card : ℝ) + D * p) :=
    summedCandidateCount_le vertices edgeOf original hMem hSame k v r hSize
      bad hBad hGood seen hLater
  have hCandPos l (hl : l ∈ labels) : 0 < cand l := by
    obtain ⟨hAt, hStrict, _⟩ :=
      (mem_priorityConstraints_iff k v strict ∅ (Finset.notMem_erase v _) (by simp) (by simp) l).mp hl
    have hUncovered := uncovered_of_strict_priority l vertices (edgeOf original) hMem hSame
      (seen l) v (hv l) (fun u hu => hEarlier l u hu) (hAt.symm ▸ hStrict)
    have hActual := actualEdge_mem_exposureCandidates vertices edgeOf original hMem hSame (seen l) v
      hUncovered
    dsimp [cand]
    exact_mod_cast Finset.card_pos.mpr ⟨_, hActual⟩
  have hScaled : (∑ l ∈ labels, cand l / D) ≤ (labels.card : ℝ) * ((bad.card : ℝ) / D + p) := by
    rw [← Finset.sum_div]
    have hCount' := (div_le_iff₀ hDenom).mp hCount
    have hLabels' := (div_eq_iff hDenom.ne').mp hLabels
    rw [div_le_iff₀ hD, hLabels']
    calc
      _ ≤ (q * ((bad.card : ℝ) + D * p)) * denom := hCount'
      _ = _ := by field_simp [hD.ne']
  have hLog := sum_log_le_of_sum_le labels (fun l => cand l / D) ((bad.card : ℝ) / D + p)
    (fun l hl => div_pos (hCandPos l hl) hD) hScaled
  have hTerm l (hl : l ∈ labels) :
      Real.log (cand l / D) = Real.log (cand l) - Real.log D :=
    Real.log_div (hCandPos l hl).ne' hD.ne'
  rw [Finset.sum_congr rfl hTerm] at hLog
  calc
    _ ≤ ((labels.card : ℝ) * Real.log ((bad.card : ℝ) / D + p)) / denom :=
      div_le_div_of_nonneg_right hLog hDenom.le
    _ = _ := by rw [mul_comm, mul_div_assoc, hLabels, mul_comm]

end GKWSquareStage

end GKW
