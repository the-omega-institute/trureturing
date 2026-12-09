/- GID: D5/S3/Geometry/LineAllEvenTenPoint/IsolatedFourSliceSchedules
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/IsolatedFourSlicePlanar.sixPoint_planar_not_lineAllEven; premises=D5/S3/Geometry/LineAllEvenTenPoint/IsolatedFourSliceSchedules.realSchedule_not_mem_sliceSixSchedules
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Isolated Four Slice Schedules). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantRows

/-! The deficit-two six-point schedules all imply one impossible set of
parallelisms, with two specified pairs of directions distinct. -/

namespace LineAllEven42059.Sweep.RealSweep

open scoped Classical

def sliceSixSchedules : List Schedule :=
  sixSchedules.filter fun path => path.all fun event => lineDeficit event == 2

private def edgeOccurs (path : Schedule) (index : ℕ) (e : Edge) : Bool :=
  decide (e.1 ≠ e.2) && decide (e.1 < 6) && decide (e.2 < 6) &&
    (path[index]?).any (fun event =>
      event.any fun block => block.contains e.1 && block.contains e.2)

private theorem time_eq_slope_of_occurs {x y : ℕ → ℝ} (hx : IncreasingAbscissa x)
    {path : Schedule} (hp : realSchedule (List.range 6) x y = path)
    {index : ℕ} {e : Edge} (he : edgeOccurs path index e = true) :
    x e.2 ≠ x e.1 ∧ (eventTimes (List.range 6) x y)[index]? = some (slope x y e.1 e.2) := by
  have hocc : e.1 ≠ e.2 ∧ e.1 < 6 ∧ e.2 < 6 ∧
      ∃ event, path[index]? = some event ∧
        ∃ block ∈ event, e.1 ∈ block ∧ e.2 ∈ block := by
    cases h : path[index]?
    · simp [edgeOccurs, h] at he
    · simpa [edgeOccurs, h, and_assoc, Bool.and_eq_true, List.any_eq_true] using he
  obtain ⟨hne, h₁, h₂, event, hindex, block, hb, hi, hj⟩ := hocc
  have hdx : x e.2 ≠ x e.1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hx _ h₁ _ h₂ hlt).ne'
    · exact (hx _ h₂ _ h₁ hgt).ne
  refine ⟨hdx, ?_⟩
  rw [← hp] at hindex
  simp only [realSchedule, List.getElem?_map] at hindex
  cases ht : (eventTimes (List.range 6) x y)[index]? with
  | none => simp [ht] at hindex
  | some t =>
    have hEvent : blocks (List.range 6) (score x y t) = event := by
      simpa only [ht, Option.map_some, Option.some.injEq] using hindex
    rw [← hEvent] at hb
    have htScore := (same_block_iff.mp ⟨block, hb, hi, hj⟩).2.2
    rw [(score_eq_iff x y hdx).mp htScore]

private def edgeDet (x y : ℕ → ℝ) (e f : Edge) : ℝ :=
  (x e.2 - x e.1) * (y f.2 - y f.1) - (y e.2 - y e.1) * (x f.2 - x f.1)

private theorem edgeDet_eq_zero_iff_index_eq {x y : ℕ → ℝ} (hx : IncreasingAbscissa x)
    {path : Schedule} (hp : realSchedule (List.range 6) x y = path)
    {i j : ℕ} {e f : Edge} (he : edgeOccurs path i e = true) (hf : edgeOccurs path j f = true) :
    edgeDet x y e f = 0 ↔ i = j := by
  obtain ⟨hx₁, htime₁⟩ := time_eq_slope_of_occurs hx hp he
  obtain ⟨hx₂, htime₂⟩ := time_eq_slope_of_occurs hx hp hf
  obtain ⟨hi, hti⟩ := List.getElem?_eq_some_iff.mp htime₁
  obtain ⟨hj, htj⟩ := List.getElem?_eq_some_iff.mp htime₂
  have hSlope : edgeDet x y e f = 0 ↔ slope x y e.1 e.2 = slope x y f.1 f.2 := by
    unfold slope edgeDet
    rw [div_eq_div_iff (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂), sub_eq_zero]
    rw [mul_comm (x e.2 - x e.1), mul_comm (y e.2 - y e.1)]
    exact eq_comm
  rw [hSlope, ← hti, ← htj]
  constructor
  · intro h
    have hs := List.pairwise_iff_getElem.mp (eventTimes_sorted (List.range 6) x y)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ((hs i j hi hj hlt).ne h).elim
    · rfl
    · exact ((hs j i hj hi hgt).ne h.symm).elim
  · rintro rfl
    rfl

private abbrev EdgePair := Edge × Edge

private def parallelPairs : List EdgePair :=
  [((0, 1), (2, 3)), ((0, 3), (2, 4)), ((1, 3), (2, 5)),
   ((0, 4), (0, 5)), ((0, 2), (1, 5)), ((1, 4), (3, 5)), ((1, 2), (3, 4))]

private def distinctPairs : List EdgePair :=
  [((0, 1), (0, 4)), ((0, 3), (0, 4))]

private def relabelEdge (labels : List ℕ) (e : Edge) : Edge :=
  (labels[e.1]?.getD 0, labels[e.2]?.getD 0)

private def edgeEvent (path : Schedule) (e : Edge) : Option ℕ :=
  (List.range path.length).find? (fun i => edgeOccurs path i e)

private theorem edgeOccurs_of_edgeEvent {path : Schedule} {e : Edge} {i : ℕ}
    (h : edgeEvent path e = some i) : edgeOccurs path i e = true :=
  List.find?_some (p := fun i => edgeOccurs path i e) h

private def checksPair (path : Schedule) (labels : List ℕ) (same : Bool) (es : EdgePair) : Bool :=
  match edgeEvent path (relabelEdge labels es.1), edgeEvent path (relabelEdge labels es.2) with
  | some i, some j => (i == j) == same
  | _, _ => false

private theorem checksPair_sound {x y : ℕ → ℝ} (hx : IncreasingAbscissa x)
    {path : Schedule} (hp : realSchedule (List.range 6) x y = path)
    {labels : List ℕ} {same : Bool} {es : EdgePair}
    (h : checksPair path labels same es = true) :
    edgeDet (fun i => x (labels[i]?.getD 0)) (fun i => y (labels[i]?.getD 0)) es.1 es.2 = 0 ↔
      same = true := by
  unfold checksPair at h
  split at h
  next i j hi hj =>
    exact (edgeDet_eq_zero_iff_index_eq hx hp (edgeOccurs_of_edgeEvent hi)
      (edgeOccurs_of_edgeEvent hj)).trans (by simpa using congrArg (· = true) (beq_iff_eq.mp h))
  next => contradiction

private def relabelings : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [1, 0, 3, 2, 4, 5], [1, 4, 2, 0, 3, 5], [0, 4, 3, 1, 2, 5],
   [1, 0, 4, 5, 2, 3], [1, 4, 0, 5, 2, 3], [0, 3, 1, 5, 2, 4], [0, 2, 1, 4, 3, 5],
   [2, 0, 4, 1, 3, 5], [0, 3, 4, 2, 1, 5], [0, 2, 5, 3, 1, 4], [0, 1, 5, 4, 2, 3],
   [2, 5, 1, 0, 3, 4], [2, 1, 5, 0, 3, 4]]

private theorem certificates_cover :
    (sliceSixSchedules.all fun path => relabelings.any fun labels =>
      parallelPairs.all (checksPair path labels true) &&
        distinctPairs.all (checksPair path labels false)) = true := by decide +kernel

private theorem anchoredDet_plucker (x y : ℕ → ℝ) (a b c d : ℕ) :
    anchoredDet x y a b * anchoredDet x y c d -
      anchoredDet x y a c * anchoredDet x y b d +
      anchoredDet x y a d * anchoredDet x y b c = 0 := by
  unfold anchoredDet
  ring

private theorem normalized_impossible (x y : ℕ → ℝ)
    (hPar : ∀ es ∈ parallelPairs, edgeDet x y es.1 es.2 = 0)
    (hSep : ∀ es ∈ distinctPairs, edgeDet x y es.1 es.2 ≠ 0) : False := by
  let D := anchoredDet x y
  have h0 := hPar ((0, 1), (2, 3)) (by decide)
  have h1 := hPar ((0, 3), (2, 4)) (by decide)
  have h2 := hPar ((1, 3), (2, 5)) (by decide)
  have h3 := hPar ((0, 4), (0, 5)) (by decide)
  have h4 := hPar ((0, 2), (1, 5)) (by decide)
  have h5 := hPar ((1, 4), (3, 5)) (by decide)
  have h6 := hPar ((1, 2), (3, 4)) (by decide)
  have h12 : D 1 2 = D 1 3 := by
    unfold D anchoredDet at *
    unfold edgeDet at h0
    linear_combination -h0
  have h34 : D 2 3 = -D 3 4 := by
    unfold D anchoredDet at *
    unfold edgeDet at h1
    linear_combination h1
  have h45 : D 4 5 = 0 := h3
  have h15 : D 1 5 = D 1 2 + D 3 4 := by
    unfold D anchoredDet at *
    unfold edgeDet at h5
    linear_combination -h5 - h12 + h45
  have h25 : D 2 5 = -D 1 2 := by
    unfold D anchoredDet at *
    unfold edgeDet at h4
    linear_combination h4
  have h35 : D 3 5 = 2 * D 3 4 := by
    unfold D anchoredDet at *
    unfold edgeDet at h2
    linear_combination h2 + h15 - h34
  have h14 : D 1 4 = D 1 5 + D 2 4 := by
    unfold D anchoredDet at *
    unfold edgeDet at h6
    linear_combination -h6 - h12 - h34 - h15
  have h14ne : D 1 4 ≠ 0 := hSep ((0, 1), (0, 4)) (by decide)
  have h34ne : D 3 4 ≠ 0 := hSep ((0, 3), (0, 4)) (by decide)
  have hP := anchoredDet_plucker x y 1 3 4 5
  change D 1 3 * D 4 5 - D 1 4 * D 3 5 + D 1 5 * D 3 4 = 0 at hP
  rw [h45, mul_zero, zero_sub, h35] at hP
  have hP' : (D 1 5 - 2 * D 1 4) * D 3 4 = 0 := by
    linear_combination hP
  have hS : D 1 5 = 2 * D 1 4 := sub_eq_zero.mp
    ((mul_eq_zero.mp hP').resolve_right h34ne)
  have hQ := anchoredDet_plucker x y 1 2 4 5
  change D 1 2 * D 4 5 - D 1 4 * D 2 5 + D 1 5 * D 2 4 = 0 at hQ
  rw [h45, h25, hS] at hQ
  have hQ' : D 1 4 * (D 1 2 + 2 * D 2 4) = 0 := by
    linear_combination hQ
  have hh := (mul_eq_zero.mp hQ').resolve_left h14ne
  exact h34ne (by linarith only [hS, hh, h14, h15])

/-- Every deficit-two schedule in the exhaustive list fails real realizability. -/
theorem realSchedule_not_mem_sliceSixSchedules {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x) : realSchedule (List.range 6) x y ∉ sliceSixSchedules := by
  intro hmem
  obtain ⟨labels, _, hcert⟩ := List.any_eq_true.mp (List.all_eq_true.mp certificates_cover _ hmem)
  obtain ⟨hpar, hsep⟩ := by simpa only [Bool.and_eq_true] using hcert
  apply normalized_impossible (fun i => x (labels[i]?.getD 0)) (fun i => y (labels[i]?.getD 0))
  · intro es hes
    exact (checksPair_sound hx rfl (List.all_eq_true.mp hpar es hes)).mpr rfl
  · intro es hes he
    have h := (checksPair_sound hx rfl (List.all_eq_true.mp hsep es hes)).mp he
    contradiction

#print axioms certificates_cover

end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.realSchedule_not_mem_sliceSixSchedules
