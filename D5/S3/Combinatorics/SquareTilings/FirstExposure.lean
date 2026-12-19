/- GID: D5/S3/Combinatorics/SquareTilings/FirstExposure
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop first exposure for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.MatchingExposure

/-! Develop first exposure for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def firstExposureCount (edge : V → E) (seen : Finset E) : List V → ℕ
  | [] => 0
  | v :: rest =>
    (if edge v ∈ seen then 0 else 1) +
      firstExposureCount edge (insert (edge v) seen) rest

theorem firstExposureCount_add_card (edge : V → E) (seen : Finset E) (order : List V) :
    firstExposureCount edge seen order + seen.card = (seen ∪ (order.toFinset.image edge)).card := by
  induction order generalizing seen with
  | nil => simp [firstExposureCount]
  | cons v order ih =>
    have hSeen : (if edge v ∈ seen then 0 else 1) + seen.card =
        (insert (edge v) seen).card := by
      by_cases h : edge v ∈ seen
      · simp [h]
      · rw [Finset.card_insert_of_notMem h, ite_eq_right h, Nat.add_comm]
    rw [firstExposureCount, add_right_comm, hSeen, Nat.add_comm, ih]
    congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, Finset.image_insert]
    tauto

theorem firstExposureCount_full (edge : V → E) (order : List V) [Fintype V]
    (hOrder : ∀ v, v ∈ order) (vertices : E → Finset V) (r : ℕ)
    (hMem : ∀ v, v ∈ vertices (edge v))
    (hSame : ∀ v u, u ∈ vertices (edge v) → edge u = edge v)
    (hSize : ∀ v, (vertices (edge v)).card = r) :
    Fintype.card V = firstExposureCount edge ∅ order * r := by
  classical
  have hAll : order.toFinset = (Finset.univ : Finset V) := by
    ext v
    simp [hOrder v]
  have hCount := firstExposureCount_add_card edge ∅ order
  simp only [hAll, Finset.card_empty, add_zero, Finset.empty_union] at hCount
  have hFiber (e : E) (he : e ∈ Finset.univ.image edge) :
      (Finset.univ.filter (fun v => edge v = e)).card = r := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    have hEq : (Finset.univ.filter (fun u => edge u = edge v)) = vertices (edge v) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => hu ▸ hMem u, hSame v u⟩
    rw [hEq, hSize]
  have hSum := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset V).image edge) edge
  rw [Finset.sum_congr rfl hFiber] at hSum
  simpa [← hCount, Nat.mul_comm] using hSum.symm

variable {M : Type*} [Fintype E]

noncomputable def centeredMatchingExposureCost (vertices : E → Finset V) (edgeOf : M → V → E)
    (original : M) (degree : ℝ) (seen : List V) : List V → ℝ
  | [] => 0
  | v :: order =>
    (open Classical in
      if ∃ u ∈ seen, v ∈ vertices (edgeOf original u) then 0
      else Real.log (exposureCandidates vertices edgeOf original seen v).card - Real.log degree) +
    centeredMatchingExposureCost vertices edgeOf original degree (v :: seen) order

theorem centeredMatchingExposureCost_eq
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M) (degree : ℝ)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (seen order : List V) :
    centeredMatchingExposureCost vertices edgeOf original degree seen order =
      matchingExposureCost vertices edgeOf original seen order -
        (firstExposureCount (edgeOf original) (seen.toFinset.image (edgeOf original)) order : ℝ) *
          Real.log degree := by
  classical
  induction order generalizing seen with
  | nil => simp [centeredMatchingExposureCost, matchingExposureCost, firstExposureCount]
  | cons v order ih =>
    have hCovered :
        (∃ u ∈ seen, v ∈ vertices (edgeOf original u)) ↔
          edgeOf original v ∈ seen.toFinset.image (edgeOf original) := by
      simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨u, hu, hv⟩
        exact ⟨u, hu, (hSame u v hv).symm⟩
      · rintro ⟨u, hu, hEq⟩
        exact ⟨u, hu, hEq.symm ▸ hMem v⟩
    rw [centeredMatchingExposureCost, matchingExposureCost, firstExposureCount, ih (v :: seen)]
    simp only [List.toFinset_cons, Finset.image_insert, hCovered]
    split <;> (simp_all; try ring)

theorem count_mul_log_le_centeredMatchingExposure_sum [Fintype V]
    (vertices : E → Finset V) (edgeOf : M → V → E)
    (s : Finset M) (order : List V) (degree : ℝ) (r : ℕ) (hr : r ≠ 0)
    (hOrder : ∀ v, v ∈ order)
    (hMem : ∀ m ∈ s, ∀ v, v ∈ vertices (edgeOf m v))
    (hSame : ∀ m ∈ s, ∀ v u, u ∈ vertices (edgeOf m v) → edgeOf m u = edgeOf m v)
    (hSize : ∀ m ∈ s, ∀ v, (vertices (edgeOf m v)).card = r)
    (hInj : ∀ m ∈ s, ∀ k ∈ s, (∀ v ∈ order, edgeOf m v = edgeOf k v) → m = k) :
    (s.card : ℝ) * (Real.log s.card - (Fintype.card V : ℝ) / r * Real.log degree) ≤
      ∑ m ∈ s, centeredMatchingExposureCost vertices edgeOf m degree [] order := by
  classical
  have hCount m (hm : m ∈ s) :
      (firstExposureCount (edgeOf m) ∅ order : ℝ) = (Fintype.card V : ℝ) / r := by
    apply (eq_div_iff (by exact_mod_cast hr)).mpr
    exact_mod_cast (firstExposureCount_full (edgeOf m) order hOrder vertices r
      (hMem m hm) (hSame m hm) (hSize m hm)).symm
  have hCost : ∀ m ∈ s, centeredMatchingExposureCost vertices edgeOf m degree [] order =
      matchingExposureCost vertices edgeOf m [] order -
        (Fintype.card V : ℝ) / r * Real.log degree := by
    intro m hm
    rw [centeredMatchingExposureCost_eq vertices edgeOf m degree (hMem m hm) (hSame m hm)]
    simp only [List.toFinset_nil, Finset.image_empty, hCount m hm]
  rw [Finset.sum_congr rfl hCost, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
  exact sub_le_sub_right (matchingExposure_sum_lower vertices edgeOf s order hMem hSame hInj) _

end GKWSquareStage

end GKW
