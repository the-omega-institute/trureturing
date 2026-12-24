/- GID: D5/S3/Combinatorics/SquareTilings/PriorityOrder
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop priority order for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.PriorityAverage

/-! Develop priority order for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {V : Type*} [DecidableEq V]

def earlierVertices (order : List V) (v : V) : List V :=
  (order.takeWhile (fun u => decide (u ≠ v))).reverse

theorem earlierVertices_append_cons (initial tail : List V) (v : V) (hv : v ∉ initial) :
    earlierVertices (initial ++ v :: tail) v = initial.reverse := by
  have hInitial : ∀ u ∈ initial, decide (u ≠ v) = true := by
    intro u hu
    exact decide_eq_true (fun heq => hv (heq ▸ hu))
  rw [earlierVertices, List.takeWhile_append_of_pos hInitial]
  simp

section

variable [Fintype V] {m : ℕ}

noncomputable def priorityOrder (label : V → Fin m) : List V :=
  (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (label b ≤ label a))

omit [DecidableEq V] in
theorem priorityOrder_nodup (label : V → Fin m) : (priorityOrder label).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

omit [DecidableEq V] in
theorem mem_priorityOrder (label : V → Fin m) (v : V) : v ∈ priorityOrder label := by
  simp [priorityOrder]

omit [DecidableEq V] in
theorem priorityOrder_pairwise (label : V → Fin m) :
    (priorityOrder label).Pairwise (fun a b => label b ≤ label a) := by
  unfold priorityOrder
  have hTrans a b c :
      decide (label b ≤ label a) → decide (label c ≤ label b) → decide (label c ≤ label a) := by
    simpa using (fun (h₁ : label b ≤ label a) (h₂ : label c ≤ label b) => h₂.trans h₁)
  have hTotal a b : decide (label b ≤ label a) || decide (label a ≤ label b) := by
    simpa using le_total (label b) (label a)
  simpa using List.pairwise_mergeSort hTrans hTotal (Finset.univ : Finset V).toList

theorem priorityOrder_earlier (label : V → Fin m) (v : V) :
    let earlier := earlierVertices (priorityOrder label) v
    v ∉ earlier ∧ (∀ u, label v < label u → u ∈ earlier) ∧
      ∀ u ∈ earlier, label v ≤ label u := by
  obtain ⟨initial, tail, hDecomp⟩ := List.append_of_mem (mem_priorityOrder label v)
  have hNodup := priorityOrder_nodup label
  have hSorted := priorityOrder_pairwise label
  rw [hDecomp, List.nodup_append] at hNodup
  rw [hDecomp, List.pairwise_append, List.pairwise_cons] at hSorted
  have hv : v ∉ initial := fun huv => hNodup.2.2 v huv v (by simp) rfl
  dsimp
  rw [hDecomp, earlierVertices_append_cons initial tail v hv]
  simp only [List.mem_reverse]
  refine ⟨hv, fun u hu => ?_, fun u hu => hSorted.2.2 u hu v (by simp)⟩
  have hMem := mem_priorityOrder label u
  rw [hDecomp, List.mem_append, List.mem_cons] at hMem
  rcases hMem with h | h | h
  · exact h
  · subst u
    exact (lt_irrefl _ hu).elim
  · exact (not_lt_of_ge (hSorted.2.1.1 _ h) hu).elim

end

variable {M E : Type*} [Fintype E]

noncomputable def centeredExposureContribution (vertices : E → Finset V) (edgeOf : M → V → E)
    (original : M) (degree : ℝ) (seen : List V) (v : V) : ℝ :=
  open Classical in
  if ∃ u ∈ seen, v ∈ vertices (edgeOf original u) then 0
  else Real.log (exposureCandidates vertices edgeOf original seen v).card - Real.log degree

theorem centeredMatchingExposureCost_eq_sum (vertices : E → Finset V) (edgeOf : M → V → E)
    (original : M) (degree : ℝ) (seen order : List V) (hNoDup : order.Nodup) :
    centeredMatchingExposureCost vertices edgeOf original degree seen order =
      (order.map fun v => centeredExposureContribution vertices edgeOf original degree
        (earlierVertices order v ++ seen) v).sum := by
  classical
  induction order generalizing seen with
  | nil => simp [centeredMatchingExposureCost]
  | cons u order ih =>
    obtain ⟨hu, hNoDup⟩ := List.nodup_cons.mp hNoDup
    rw [centeredMatchingExposureCost, ih (u :: seen) hNoDup, List.map_cons, List.sum_cons]
    change centeredExposureContribution vertices edgeOf original degree seen u + _ = _
    have hFirst : earlierVertices (u :: order) u ++ seen = seen := by
      simp [earlierVertices]
    rw [hFirst]
    congr 2
    apply List.map_congr_left
    intro v hv
    have hne : u ≠ v := fun hEq => hu (hEq ▸ hv)
    simp [earlierVertices, hne]

theorem centeredMatchingExposureCost_eq_vertexSum [Fintype V] {m : ℕ}
    (label : V → Fin m) (vertices : E → Finset V) (edgeOf : M → V → E)
    (original : M) (degree : ℝ) :
    centeredMatchingExposureCost vertices edgeOf original degree [] (priorityOrder label) =
      ∑ v, centeredExposureContribution vertices edgeOf original degree
        (earlierVertices (priorityOrder label) v) v := by
  classical
  rw [centeredMatchingExposureCost_eq_sum _ _ _ _ _ _ (priorityOrder_nodup label)]
  simp only [List.append_nil]
  have hAll : (priorityOrder label).toFinset = Finset.univ := by
    ext v
    simp [mem_priorityOrder]
  rw [← hAll]
  exact (List.sum_toFinset _ (priorityOrder_nodup label)).symm

theorem centeredExposureContribution_nonpos
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (seen : List V) (v : V) :
    centeredExposureContribution vertices edgeOf original
      (Finset.univ.filter (fun e => v ∈ vertices e)).card seen v ≤ 0 := by
  classical
  unfold centeredExposureContribution
  split
  · rfl
  rename_i hUncovered
  apply sub_nonpos.mpr
  apply Real.log_le_log
  · have hMem' := actualEdge_mem_exposureCandidates vertices edgeOf original hMem hSame
      seen v hUncovered
    exact_mod_cast Finset.card_pos.mpr ⟨_, hMem'⟩
  · exact_mod_cast Finset.card_le_card
      (exposureCandidates_subset_incident vertices edgeOf original seen v)

theorem averagedCenteredExposureContribution_le [Fintype V] [DecidableEq E] {m : ℕ}
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (v : V) (r : ℕ) (hSize : ∀ e, (vertices e).card = r)
    (bad : Finset E) (hBad : bad ⊆ Finset.univ.filter (fun e => v ∈ vertices e))
    (hGood : ∀ e ∈ Finset.univ.filter (fun e => v ∈ vertices e), e ∉ bad →
      Set.InjOn (edgeOf original) (↑((vertices e).erase v) : Set V) ∧
        ∀ u ∈ (vertices e).erase v, edgeOf original v ≠ edgeOf original u) :
    let D := (Finset.univ.filter (fun e => v ∈ vertices e)).card
    (∑ label : V → Fin m, centeredExposureContribution vertices edgeOf original D
          (earlierVertices (priorityOrder label) v) v) / (Fintype.card (V → Fin m) : ℝ) ≤
      ∑ k : Fin m, ((1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ (r - 1)) *
        Real.log ((bad.card : ℝ) / D + (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((r - 1) * r)) := by
  classical
  let D : ℝ := (Finset.univ.filter (fun e => v ∈ vertices e)).card
  let strict := (vertices (edgeOf original v)).erase v
  let seen (l : V → Fin m) := earlierVertices (priorityOrder l) v
  let term (l : V → Fin m) := centeredExposureContribution vertices edgeOf original D (seen l) v
  let keep (l : V → Fin m) := ∀ u ∈ strict, l u < l v
  let good : Finset (V → Fin m) := Finset.univ.filter keep
  let slice (k : Fin m) := Fintype.piFinset (priorityConstraints k v strict ∅)
  let denom : ℝ := Fintype.card (V → Fin m)
  have hSlice (k : Fin m) : good.filter (fun l => l v = k) = slice k := by
    ext l
    rw [show l ∈ slice k ↔ l v = k ∧ (∀ u ∈ strict, l u < k) ∧
      (∀ u ∈ (∅ : Finset V), l u ≤ k) from
      mem_priorityConstraints_iff k v strict ∅ (Finset.notMem_erase v _) (by simp) (by simp) l]
    simp only [good, keep, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      false_implies, implies_true, and_true]
    constructor
    · rintro ⟨hs, hAt⟩
      exact ⟨hAt, hAt ▸ hs⟩
    · rintro ⟨hAt, hs⟩
      exact ⟨hAt.symm ▸ hs, hAt⟩
  have hNonpos : ∀ l, term l ≤ 0 := fun l =>
    centeredExposureContribution_nonpos vertices edgeOf original hMem hSame (seen l) v
  have hSum : (∑ l : V → Fin m, term l) ≤ ∑ l ∈ good, term l := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := keep) (f := term)]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun l _ => hNonpos l)
  have hFibers : (∑ l ∈ good, term l) = ∑ k : Fin m, ∑ l ∈ slice k, term l := by
    simpa only [hSlice] using
      (Finset.sum_fiberwise_of_maps_to (s := good) (t := Finset.univ)
        (g := fun l : V → Fin m => l v) (fun l _ => Finset.mem_univ (l v)) term).symm
  change (∑ l : V → Fin m, term l) / denom ≤ _
  calc
    _ ≤ (∑ l ∈ good, term l) / denom :=
      div_le_div_of_nonneg_right hSum (Nat.cast_nonneg _)
    _ = ∑ k : Fin m, (∑ l ∈ slice k, term l) / denom := by rw [hFibers, Finset.sum_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hEq : ∀ l ∈ slice k, term l =
          Real.log (exposureCandidates vertices edgeOf original (seen l) v).card - Real.log D := by
        intro l hl
        obtain ⟨hAt, hs, _⟩ :=
          (mem_priorityConstraints_iff k v strict ∅ (Finset.notMem_erase v _) (by simp) (by simp) l).mp hl
        have hEarlier := priorityOrder_earlier l v
        have hOpen := uncovered_of_strict_priority l vertices (edgeOf original) hMem hSame
          (seen l) v hEarlier.1 hEarlier.2.2 (hAt.symm ▸ hs)
        exact ite_eq_right hOpen
      rw [Finset.sum_congr rfl hEq]
      exact summedLogCandidateCount_le vertices edgeOf original hMem hSame k v r hSize
        bad hBad hGood seen (fun l => (priorityOrder_earlier l v).2.1)
        (fun l => (priorityOrder_earlier l v).2.2) (fun l => (priorityOrder_earlier l v).1)

end GKWSquareStage

end GKW
