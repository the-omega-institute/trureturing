/- GID: D5/S3/Combinatorics/SquareTilings/MatchingExposure
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop matching exposure for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.FiniteExposure

/-! Develop matching exposure for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {M V E : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

def exposureCandidates (vertices : E → Finset V) (edgeOf : M → V → E)
    (original : M) (seen : List V) (v : V) : Finset E :=
  open Classical in Finset.univ.filter fun e =>
    v ∈ vertices e ∧ ∀ u ∈ seen, Disjoint (vertices e) (vertices (edgeOf original u))

noncomputable def matchingExposureCost (vertices : E → Finset V) (edgeOf : M → V → E)
    (original : M) (seen : List V) : List V → ℝ
  | [] => 0
  | v :: order =>
    (open Classical in
      if ∃ u ∈ seen, v ∈ vertices (edgeOf original u) then 0
      else Real.log (exposureCandidates vertices edgeOf original seen v).card) +
    matchingExposureCost vertices edgeOf original (v :: seen) order

theorem exposureCost_le_matchingExposure
    (vertices : E → Finset V) (edgeOf : M → V → E)
    (valid : M → Prop) (hMem : ∀ m, valid m → ∀ v, v ∈ vertices (edgeOf m v))
    (hSame : ∀ m, valid m → ∀ v u, u ∈ vertices (edgeOf m v) → edgeOf m u = edgeOf m v)
    (s : Finset M) (original : M) (hs : original ∈ s) (hValid : ∀ m ∈ s, valid m)
    (seen order : List V) (hSeen : ∀ m ∈ s, ∀ u ∈ seen, edgeOf m u = edgeOf original u) :
    exposureCost s original (order.map (fun v m => edgeOf m v)) ≤
      matchingExposureCost vertices edgeOf original seen order := by
  classical
  induction order generalizing s seen with
  | nil => simp [exposureCost, matchingExposureCost]
  | cons v order ih =>
    have hHead :
        Real.log (s.image (fun m => edgeOf m v)).card ≤
        (if ∃ u ∈ seen, v ∈ vertices (edgeOf original u) then 0
          else Real.log (exposureCandidates vertices edgeOf original seen v).card) := by
      by_cases hCovered : ∃ u ∈ seen, v ∈ vertices (edgeOf original u)
      · rw [ite_eq_left hCovered]
        obtain ⟨u, hu, hvu⟩ := hCovered
        have hSingleton : s.image (fun m => edgeOf m v) = {edgeOf original u} := by
          ext e
          constructor
          · intro he
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
            rw [Finset.mem_singleton]
            have hEdge := hSeen m hm u hu
            exact (hSame m (hValid m hm) u v (hEdge.symm ▸ hvu)).trans hEdge
          · intro he
            have heq := Finset.mem_singleton.mp he
            exact Finset.mem_image.mpr ⟨original, hs, (hSame original (hValid original hs) u v hvu).trans heq.symm⟩
        simp [hSingleton]
      · rw [ite_eq_right hCovered]
        have hSub : s.image (fun m => edgeOf m v) ⊆ exposureCandidates vertices edgeOf original seen v := by
          intro e he
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, hMem m (hValid m hm) v, ?_⟩
          intro u hu
          have hEdge := hSeen m hm u hu
          rw [← hEdge]
          apply Finset.disjoint_left.mpr
          intro w hvw huw
          have hEq := (hSame m (hValid m hm) v w hvw).symm.trans
            (hSame m (hValid m hm) u w huw)
          apply hCovered
          refine ⟨u, hu, ?_⟩
          rw [← hEdge, ← hEq]
          exact hMem m (hValid m hm) v
        apply Real.log_le_log
        · have hNonempty : (s.image (fun m => edgeOf m v)).Nonempty :=
            ⟨edgeOf original v, Finset.mem_image_of_mem _ hs⟩
          exact_mod_cast Finset.card_pos.mpr hNonempty
        · exact_mod_cast Finset.card_le_card hSub
    let t := exposureFiber s (fun m => edgeOf m v) (edgeOf original v)
    have ht : original ∈ t := Finset.mem_filter.mpr ⟨hs, rfl⟩
    have hTail : exposureCost t original (order.map (fun v m => edgeOf m v)) ≤
        matchingExposureCost vertices edgeOf original (v :: seen) order := by
      apply ih t ht (fun m hm => hValid m (Finset.mem_filter.mp hm).1)
      intro m hm u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (Finset.mem_filter.mp hm).2
      · exact hSeen m (Finset.mem_filter.mp hm).1 u hu
    change Real.log (s.image (fun m => edgeOf m v)).card + exposureCost t original _ ≤ _
    exact add_le_add hHead hTail

theorem matchingExposure_sum_lower (vertices : E → Finset V) (edgeOf : M → V → E)
    (s : Finset M) (order : List V)
    (hMem : ∀ m ∈ s, ∀ v, v ∈ vertices (edgeOf m v))
    (hSame : ∀ m ∈ s, ∀ v u, u ∈ vertices (edgeOf m v) → edgeOf m u = edgeOf m v)
    (hInj : ∀ m ∈ s, ∀ k ∈ s, (∀ v ∈ order, edgeOf m v = edgeOf k v) → m = k) :
    (s.card : ℝ) * Real.log s.card ≤
      ∑ m ∈ s, matchingExposureCost vertices edgeOf m [] order := by
  apply (exposureCost_sum_lower s (order.map (fun v m => edgeOf m v)) ?_).trans
  · apply Finset.sum_le_sum
    intro m hm
    exact exposureCost_le_matchingExposure vertices edgeOf (· ∈ s) hMem hSame s m hm
      (fun _ h => h) [] order (by simp)
  · intro m hm k hk hEq
    apply hInj m hm k hk
    intro v hv
    exact hEq _ (List.mem_map_of_mem hv)

end GKWSquareStage

end GKW
