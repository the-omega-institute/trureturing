/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedEightWithoutFour
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Marked Eight Without Four). -/
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightSweep
import D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSliceEvent

/-! The exact real eight-point sweep of a ten-point configuration survives
the isolated marked four-block filter. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical

private theorem isolatedMarkedFour_eq_false_of_realSchedule
    {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Finset V} {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (hd : d ≠ 0)
    {n : ℕ} (p : ℕ → QuotientPlane d) (mark : ℕ)
    (hCover : ∀ q, q ∈ S.image (directionProjection d) ↔ ∃ i < n, p i = q)
    (hRank : ∀ i < n, ∀ j < n, p i = p j → i = j)
    (hEven : Even S.card) (hLines : LineAllEven S)
    (hWeights : ∀ i < n,
      (S.filter (fun a => directionProjection d a = p i)).card =
        if i = mark then 3 else 1)
    {event : Event} (hevent : event ∈
      realSchedule (List.range n) (fun i => (e (p i)).1) (fun i => (e (p i)).2)) :
    isolatedMarkedFour mark event = false := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hevent
  let allBlocks := blocks (List.range n)
    (score (fun i => (e (p i)).1) (fun i => (e (p i)).2) s)
  change isolatedMarkedFour mark allBlocks = false
  rw [← Bool.not_eq_true]
  intro hiso
  unfold isolatedMarkedFour at hiso
  split at hiso
  · rename_i block hFiltered
    have hFiltered' : allBlocks.filter (fun b => 1 < b.length) = [block] := hFiltered
    have hb : block ∈ allBlocks := by
      have hmem : block ∈ allBlocks.filter (fun b => 1 < b.length) := by
        rw [hFiltered']
        simp
      exact (List.mem_filter.mp hmem).1
    have hOnly : ∀ b ∈ allBlocks, 1 < b.length → b = block := by
      intro b hb' hlen
      have hmem : b ∈ allBlocks.filter (fun b => 1 < b.length) :=
        List.mem_filter.mpr ⟨hb', decide_eq_true hlen⟩
      simpa only [hFiltered', List.mem_singleton] using hmem
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hiso
    obtain ⟨hFour, hMark⟩ := hiso
    refine isolatedMarkedFour_event_impossible e hd p hCover hRank hEven hLines
      hb hOnly hFour hMark ?_
    intro i hi
    exact hWeights i (List.mem_range.mp (mem_blocks_flatten.mp
      (List.mem_flatten.mpr ⟨block, hb, hi⟩)))
  · contradiction

private def vertical : LiftedPoint := (0, 1)

private def verticalQuotient : QuotientPlane vertical ≃ₗ[ℝ] QuotientPoint := by
  let fst := LinearMap.fst ℝ QuotientPoint ℝ
  have hKer : Submodule.span ℝ {vertical} = LinearMap.ker fst := by
    ext a
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    change (∃ t : ℝ, t • vertical = a) ↔ a.1 = 0
    constructor
    · rintro ⟨t, rfl⟩
      simp [vertical]
    · intro ha
      exact ⟨a.2, Prod.ext (by simpa [vertical] using ha.symm) (by simp [vertical])⟩
  exact (Submodule.quotEquivOfEq _ _ hKer).trans
    (fst.quotKerEquivOfSurjective (fun a => ⟨(a, 0), rfl⟩))

private theorem verticalQuotient_projection (a : LiftedPoint) :
    verticalQuotient (directionProjection vertical a) = a.1 := by
  simp only [verticalQuotient, directionProjection, LinearEquiv.trans_apply,
    Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- For the actual marked lift, every ranked real sweep already in the marked
finite search also belongs to its filter excluding isolated marked fours. -/
theorem liftedFinset_realSchedule_mem_markedEightSchedulesWithoutFour
    (q : Fin 8 → QuotientPoint) (M : Fin 8) (H : Finset ℝ) (z : Fin 8 → ℝ)
    (E : QuotientPoint ≃ₗ[ℝ] QuotientPoint) (σ : Fin 8 ≃ Fin 8)
    (hq : Function.Injective q) (hH : H.card = 3)
    (hEven : Even (liftedFinset q M H z).card)
    (hLines : LineAllEven (liftedFinset q M H z)) :
    let x := fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).1 else 0
    let y := fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).2 else 0
    ((σ.symm M).val, realSchedule (List.range 8) x y) ∈ markedEightSchedules →
    ((σ.symm M).val, realSchedule (List.range 8) x y) ∈ markedEightSchedulesWithoutFour := by
  dsimp only
  intro hSchedule
  let S := liftedFinset q M H z
  let e := verticalQuotient.trans E
  let p (i : ℕ) := if hi : i < 8 then verticalQuotient.symm (q (σ ⟨i, hi⟩)) else 0
  have hd : vertical ≠ 0 := by simp [vertical, Prod.ext_iff]
  have hp (i : ℕ) (hi : i < 8) : verticalQuotient (p i) = q (σ ⟨i, hi⟩) := by
    simp [p, hi]
  have hMem (a : LiftedPoint) :
      a ∈ S ↔ ∃ j, a.1 = q j ∧ if j = M then a.2 ∈ H else a.2 = z j := by
    change a ∈ (S : Set LiftedPoint) ↔ _
    rw [coe_liftedFinset]
    rfl
  have hCover (v : QuotientPlane vertical) :
      v ∈ S.image (directionProjection vertical) ↔ ∃ i < 8, p i = v := by
    constructor
    · intro hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, hj, _⟩ := (hMem a).mp ha
      refine ⟨σ.symm j, (σ.symm j).isLt, verticalQuotient.injective ?_⟩
      rw [hp _ (σ.symm j).isLt, verticalQuotient_projection, σ.apply_symm_apply, hj]
    · rintro ⟨i, hi, rfl⟩
      let j := σ ⟨i, hi⟩
      have hLift : ∃ u : ℝ, if j = M then u ∈ H else u = z j := by
        by_cases hj : j = M
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
          exact ⟨u, by simpa [hj] using hu⟩
        · exact ⟨z j, by simp [hj]⟩
      obtain ⟨u, hu⟩ := hLift
      refine Finset.mem_image.mpr ⟨(q j, u), (hMem _).mpr ⟨j, rfl, hu⟩,
        verticalQuotient.injective ?_⟩
      rw [verticalQuotient_projection, hp]
  have hRank (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) (h : p i = p j) : i = j := by
    have he := congrArg verticalQuotient h
    rw [hp i hi, hp j hj] at he
    exact congrArg Fin.val (σ.injective (hq he))
  have hWeights (i : ℕ) (hi : i < 8) :
      (S.filter (fun a => directionProjection vertical a = p i)).card =
        if i = (σ.symm M).val then 3 else 1 := by
    let j := σ ⟨i, hi⟩
    have hFiber :
        S.filter (fun a => directionProjection vertical a = p i) =
          if j = M then H.image (fun u => (q j, u)) else {(q j, z j)} := by
      ext a
      rw [Finset.mem_filter, hMem, ← verticalQuotient.injective.eq_iff,
        verticalQuotient_projection, hp i hi]
      change ((∃ k, a.1 = q k ∧ if k = M then a.2 ∈ H else a.2 = z k) ∧
        a.1 = q j) ↔ _
      have hAtLabel :
          ((∃ k, a.1 = q k ∧ if k = M then a.2 ∈ H else a.2 = z k) ∧ a.1 = q j) ↔
            a.1 = q j ∧ if j = M then a.2 ∈ H else a.2 = z j := by
        constructor
        · rintro ⟨⟨k, hk, hz⟩, ha⟩
          have hkj := hq (hk.symm.trans ha)
          exact ⟨ha, hkj ▸ hz⟩
        · intro ha
          exact ⟨⟨j, ha.1, ha.2⟩, ha.1⟩
      rw [hAtLabel]
      split
      · simp only [Finset.mem_image]
        exact ⟨fun ⟨hx, hz⟩ => ⟨a.2, hz, Prod.ext hx.symm rfl⟩,
          fun ⟨u, hu, ha⟩ => ⟨(congrArg Prod.fst ha).symm, congrArg Prod.snd ha ▸ hu⟩⟩
      · rw [Finset.mem_singleton]
        exact ⟨fun ⟨hx, hz⟩ => Prod.ext hx hz,
          fun ha => ⟨congrArg Prod.fst ha, congrArg Prod.snd ha⟩⟩
    have hMark : j = M ↔ i = (σ.symm M).val := by
      exact σ.eq_symm_apply.symm.trans Fin.ext_iff
    rw [hFiber, ← if_congr hMark rfl rfl]
    split
    · rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), hH]
    · rw [Finset.card_singleton]
  have hx : (fun i => (e (p i)).1) =
      (fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).1 else 0) := by
    funext i
    by_cases hi : i < 8 <;> simp [e, p, hi]
  have hy : (fun i => (e (p i)).2) =
      (fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).2 else 0) := by
    funext i
    by_cases hi : i < 8 <;> simp [e, p, hi]
  obtain ⟨hMark, hPath⟩ := mem_markedEightSchedules.mp hSchedule
  refine mem_markedEightSchedulesWithoutFour.mpr ⟨hMark, hPath, ?_⟩
  intro event hevent
  rw [← hx, ← hy] at hevent
  exact isolatedMarkedFour_eq_false_of_realSchedule e hd p _ hCover hRank hEven hLines
    hWeights hevent

/-- Every affinely spanning line-all-even ten-point set supplies its actual
marked lift and its ranked real sweep in the filtered finite search. -/
theorem tenPoint_exists_markedEightScheduleWithoutFour {S : Finset LiftedPoint}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) :
    ∃ (T : LiftedPoint ≃ₗ[ℝ] LiftedPoint) (q : Fin 8 → QuotientPoint) (M : Fin 8)
      (H : Finset ℝ) (z : Fin 8 → ℝ) (E : QuotientPoint ≃ₗ[ℝ] QuotientPoint) (σ : Fin 8 ≃ Fin 8),
      Function.Injective q ∧ H.card = 3 ∧ S.image T = liftedFinset q M H z ∧
      affineSpan ℝ (liftedFinset q M H z : Set LiftedPoint) = ⊤ ∧
      LineAllEven (liftedFinset q M H z) ∧
      let x := fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).1 else 0
      let y := fun i : ℕ => if hi : i < 8 then (E (q (σ ⟨i, hi⟩))).2 else 0
      (σ.symm M).val < 4 ∧ (∀ i < 8, ∀ j < 8, i < j → x i < x j) ∧
        ((σ.symm M).val, realSchedule (List.range 8) x y) ∈ markedEightSchedulesWithoutFour := by
  obtain ⟨T, q, M, H, z, E, σ, hq, hH, hImage, hSpan', hLines', hMark, hx, hSchedule⟩ :=
    tenPoint_exists_markedEightSchedule hCard hSpan hLines
  have hEven : Even (liftedFinset q M H z).card := by
    rw [← hImage, Finset.card_image_of_injective _ T.injective, hCard]
    exact ⟨5, rfl⟩
  exact ⟨T, q, M, H, z, E, σ, hq, hH, hImage, hSpan', hLines', hMark, hx,
    liftedFinset_realSchedule_mem_markedEightSchedulesWithoutFour q M H z E σ hq hH
      hEven hLines' hSchedule⟩

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.liftedFinset_realSchedule_mem_markedEightSchedulesWithoutFour
#print axioms LineAllEven42059.Sweep.RealSweep.tenPoint_exists_markedEightScheduleWithoutFour
