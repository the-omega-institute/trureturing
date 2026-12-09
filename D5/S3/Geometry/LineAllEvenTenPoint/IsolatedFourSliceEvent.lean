/- GID: D5/S3/Geometry/LineAllEvenTenPoint/IsolatedFourSliceEvent
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Isolated Four Slice Event). -/
import D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSlice

/-! The isolated marked four-block exclusion in the exact real sweep interface. -/

namespace LineAllEven42059.Sweep.RealSweep

open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real quotient score event with one nonsingleton block of length four
cannot contain the triple-fiber mark. This uses the occupied quotient points
and the original spatial fibers, so it applies to any ranking of the quotient. -/
theorem isolatedMarkedFour_event_impossible {S : Finset V} {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (hd : d ≠ 0)
    {n : ℕ} (p : ℕ → QuotientPlane d)
    (hCover : ∀ q, q ∈ S.image (directionProjection d) ↔ ∃ i < n, p i = q)
    (hRank : ∀ i < n, ∀ j < n, p i = p j → i = j)
    (hEven : Even S.card) (hLines : LineAllEven S)
    {s : ℝ} {block : Order} {M : ℕ}
    (hBlock : block ∈ blocks (List.range n)
      (score (fun i => (e (p i)).1) (fun i => (e (p i)).2) s))
    (hOnly : ∀ b ∈ blocks (List.range n)
      (score (fun i => (e (p i)).1) (fun i => (e (p i)).2) s), 1 < b.length → b = block)
    (hFour : block.length = 4) (hMark : M ∈ block)
    (hWeights : ∀ i ∈ block,
      (S.filter (fun a => directionProjection d a = p i)).card = if i = M then 3 else 1) :
    False := by
  let f := score (fun i => (e (p i)).1) (fun i => (e (p i)).2) s
  let bs := baseScore e s
  let L := List.range n
  let P := directionProjection d
  obtain ⟨l, hl, hBlockEq⟩ := mem_blocks.mp hBlock
  change l ∈ values L f at hl
  change fiber L f l = block at hBlockEq
  have hBaseScore {a : V} {i : ℕ} (hi : p i = P a) : f i = bs a := by
    change (e (p i)).2 - s * (e (p i)).1 = (e (P a)).2 - s * (e (P a)).1
    rw [hi]
  have hImage (v : ℝ) :
      (scoreFiber S bs v).image P = (fiber L f v).toFinset.image p := by
    ext q
    simp only [scoreFiber, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
      mem_fiber, L, List.mem_range]
    constructor
    · rintro ⟨a, ⟨ha, hbs⟩, rfl⟩
      obtain ⟨i, hi, hiP⟩ := (hCover (P a)).mp (Finset.mem_image_of_mem P ha)
      exact ⟨i, ⟨hi, (hBaseScore hiP).trans hbs⟩, hiP⟩
    · rintro ⟨i, ⟨hi, hf⟩, rfl⟩
      obtain ⟨a, ha, hiP⟩ := Finset.mem_image.mp ((hCover (p i)).mpr ⟨i, hi, rfl⟩)
      exact ⟨a, ⟨ha, (hBaseScore hiP.symm).symm.trans hf⟩, hiP⟩
  have hImageCard (v : ℝ) : ((scoreFiber S bs v).image P).card = (fiber L f v).length := by
    rw [hImage, Finset.card_image_of_injOn, List.toFinset_card_of_nodup]
    · exact List.nodup_range.filter _
    · intro i hi j hj he
      have hi' := (mem_fiber.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hi))).1
      have hj' := (mem_fiber.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hj))).1
      exact hRank i (List.mem_range.mp hi') j (List.mem_range.mp hj') he
  have hValues (v : ℝ) : v ∈ S.image bs ↔ v ∈ values L f := by
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, hi, hiP⟩ := (hCover (P a)).mp (Finset.mem_image_of_mem P ha)
      exact mem_values.mpr ⟨i, List.mem_range.mpr hi, hBaseScore hiP⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_values.mp h
      obtain ⟨a, ha, hiP⟩ := Finset.mem_image.mp
        ((hCover (p i)).mpr ⟨i, List.mem_range.mp hi, rfl⟩)
      exact Finset.mem_image.mpr ⟨a, ha, (hBaseScore hiP.symm).symm⟩
  have hM := mem_fiber.mp (show M ∈ fiber L f l from hBlockEq.symm ▸ hMark)
  have hIso : activeBaseScores S e s = {l} := by
    ext v
    rw [activeBaseScores, Finset.mem_singleton, Finset.mem_filter, hValues, hImageCard]
    constructor
    · rintro ⟨hv, hlen⟩
      have he := hOnly _ (mem_blocks.mpr ⟨v, hv, rfl⟩) hlen
      have hvM := (mem_fiber.mp (show M ∈ fiber L f v from he.symm ▸ hMark)).2
      exact hvM.symm.trans hM.2
    · rintro rfl
      rw [hBlockEq, hFour]
      exact ⟨hl, by decide⟩
  apply isolatedMarkedFour_impossible e hd (m := p M) hEven hLines hIso
  · rw [hImageCard, hBlockEq, hFour]
  · rw [hImage, hBlockEq]
    exact Finset.mem_image_of_mem p (List.mem_toFinset.mpr hMark)
  · intro q hq
    change q ∈ (scoreFiber S bs l).image P at hq
    rw [hImage, hBlockEq] at hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hiBlock := List.mem_toFinset.mp hi
    have hiFiber := mem_fiber.mp (show i ∈ fiber L f l from hBlockEq.symm ▸ hiBlock)
    have hFilter : ((scoreFiber S bs l).filter fun a => P a = p i) =
        S.filter (fun a => P a = p i) := by
      ext a
      simp only [scoreFiber, Finset.mem_filter]
      constructor
      · exact fun ⟨⟨ha, _⟩, he⟩ => ⟨ha, he⟩
      · exact fun ⟨ha, he⟩ => ⟨⟨ha, (hBaseScore he.symm).symm.trans hiFiber.2⟩, he⟩
    change ((scoreFiber S bs l).filter fun a => P a = p i).card =
      if p i = p M then 3 else 1
    rw [hFilter, hWeights i hiBlock]
    by_cases he : i = M
    · subst i
      simp
    · have he' : p i ≠ p M := fun hp =>
        he (hRank i (List.mem_range.mp hiFiber.1) M (List.mem_range.mp hM.1) hp)
      simp [he, he']

end LineAllEven42059.Sweep.RealSweep

#check LineAllEven42059.Sweep.RealSweep.isolatedMarkedFour_event_impossible
#print axioms LineAllEven42059.Sweep.RealSweep.isolatedMarkedFour_event_impossible
