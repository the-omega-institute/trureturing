/- GID: D5/S3/Geometry/LineAllEvenTenPoint/IsolatedFourSlicePlanar
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Isolated Four Slice Planar). -/
import D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSliceSchedules

/-! The ordered score fibers represent actual projection fibers in the plane. -/

namespace LineAllEven42059.Sweep.RealSweep

open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem slice_card_images_eq_of_same_fibers {A B C : Type*} [DecidableEq B] [DecidableEq C]
    (S : Finset A) (f : A → B) (g : A → C)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b) :
    (S.image f).card = (S.image g).card := by
  choose a ha using fun x (hx : x ∈ S.image f) => Finset.mem_image.mp hx
  refine Finset.card_bij (fun x hx => g (a x hx))
    (fun x hx => Finset.mem_image_of_mem g (ha x hx).1) ?_ ?_
  · intro x hx y hy he
    rw [← (ha x hx).2, ← (ha y hy).2]
    exact (h _ (ha x hx).1 _ (ha y hy).1).mpr he
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨f b, Finset.mem_image_of_mem f hb, ?_⟩
    exact (h _ (ha _ _).1 _ hb).mp (ha _ _).2

private theorem noncollinear_of_six_lineAllEven {I : Finset V} (hCard : I.card = 6)
    (hLines : LineAllEven I) : ¬ Collinear ℝ (I : Set V) := by
  intro hcol
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hp)).mp hcol
  have hdne : d ≠ 0 := by
    intro he
    have hsub : I ⊆ {p} := by
      intro q hq
      obtain ⟨a, ha⟩ := hd q (Finset.mem_coe.mpr hq)
      simpa [he, eq_comm] using ha
    have hh := Finset.card_le_card hsub
    rw [Finset.card_singleton, hCard] at hh
    omega
  have himage : I.image (directionProjection d) = {directionProjection d p} := by
    ext u
    constructor
    · intro hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨a, ha⟩ := hd q (Finset.mem_coe.mpr hq)
      exact Finset.mem_singleton.mpr (directionProjection_eq_iff.mpr
        ⟨a, by rw [ha]; exact add_sub_cancel_right _ _⟩).symm
    · intro hu
      rw [Finset.mem_singleton.mp hu]
      exact Finset.mem_image_of_mem _ hp
  obtain ⟨n, hn⟩ := hLines d hdne
  rw [himage, Finset.card_singleton] at hn
  omega

private theorem card_direction_of_secant {I : Finset V} (hCard : I.card = 6)
    (hLines : LineAllEven I) (hnc : ¬ Collinear ℝ (I : Set V))
    {d a b : V} (hd : d ≠ 0) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hproj : directionProjection d a = directionProjection d b) :
    (I.image (directionProjection d)).card = 4 := by
  let J := I.image (directionProjection d)
  have hUpper : J.card < 6 := by
    rw [← hCard]
    exact lt_of_le_of_ne Finset.card_image_le
      (fun he => hab (Finset.injOn_of_card_image_eq he ha hb hproj))
  have hLower : 1 < J.card := by
    by_contra! h
    apply hnc
    refine (collinear_iff_of_mem (Finset.mem_coe.mpr ha)).mpr ⟨d, ?_⟩
    intro q hq
    have he := Finset.card_le_one.mp h _ (Finset.mem_image_of_mem _ ha)
      _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq))
    obtain ⟨r, hr⟩ := directionProjection_eq_iff.mp he
    exact ⟨r, eq_add_of_sub_eq hr⟩
  have hNotTwo : J.card ≠ 2 := by
    intro hTwo
    obtain ⟨u, v, huv, hJ⟩ := Finset.card_eq_two.mp hTwo
    have hu : u ∈ J := by simp [hJ]
    have hv : v ∈ J := by simp [hJ]
    have huDir : UniqueSecantDirection J u v := by
      intro r hr s hs c hc he
      have hrs : r ≠ s := by
        intro h
        subst s
        rw [sub_self] at he
        exact (smul_ne_zero hc (sub_ne_zero.mpr huv.symm)) he.symm
      rw [hJ] at hr hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · exact (hrs rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hrs rfl).elim
    obtain ⟨p, hp, q, hq, _, _, hpq, hdir⟩ :=
      exists_uniqueSecantDirection_lift_of_unique_projection hd hu hv huv huDir
    have hEven : Even I.card := hCard ▸ (show Even 6 from ⟨3, rfl⟩)
    obtain ⟨r, hr, s, hs, hDiff, t, ht, he⟩ :=
      another_secant_of_lineAllEven hEven hLines hp hq hpq
    exact hDiff (hdir r hr s hs t ht he)
  obtain ⟨n, hn⟩ := hLines d hd
  change J.card = n + n at hn
  change J.card = 4
  clear_value J
  omega

/-- Six distinct points in a real plane cannot occupy an even number of
parallel lines in every direction. -/
theorem sixPoint_planar_not_lineAllEven [Module.Finite ℝ V]
    (hDim : Module.finrank ℝ V = 2) {I : Finset V} (hCard : I.card = 6) :
    ¬ LineAllEven I := by
  intro hLines
  have hnc := noncollinear_of_six_lineAllEven hCard hLines
  have hEven : Even I.card := hCard ▸ (show Even 6 from ⟨3, rfl⟩)
  have hrep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ UniqueSecantDirection I a b := by
    intro a ha b hb hab hu
    obtain ⟨r, hr, s, hs, hd, c, hc, h⟩ :=
      another_secant_of_lineAllEven hEven hLines ha hb hab
    exact hd (hu r hr s hs c hc h)
  obtain ⟨e, p, hp, hx, hpath⟩ := exists_quotient_mem_sixSchedules hDim hCard hnc hrep
  let x := fun i => (e (p i)).1
  let y := fun i => (e (p i)).2
  apply realSchedule_not_mem_sliceSixSchedules (x := x) (y := y) hx
  apply List.mem_filter.mpr
  refine ⟨hpath, List.all_eq_true.mpr ?_⟩
  intro event he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have hint := mem_eventTimes.mp ht
  obtain ⟨i, hi, j, hj, hij, htSlope⟩ := mem_times.mp hint
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hxi : x i < x j := hx i hi' j hj' hij
  have hpᵢ := (hp (p i)).mpr ⟨i, hi', rfl⟩
  have hpⱼ := (hp (p j)).mpr ⟨j, hj', rfl⟩
  have hpij : p i ≠ p j := fun h => hxi.ne (congrArg (fun v => (e v).1) h)
  let d := e.symm (1, t)
  have hd : d ≠ 0 := by
    intro he
    have hz : ((1 : ℝ), t) = 0 := e.symm.injective (he.trans e.symm.map_zero.symm)
    have h₁ := congrArg Prod.fst hz
    norm_num at h₁
  let f := fun v => (e v).2 - t * (e v).1
  have hProjection {a b : V} : f a = f b ↔ directionProjection d a = directionProjection d b :=
    score_eq_iff_direction.trans directionProjection_eq_iff.symm
  have htScore : f (p i) = f (p j) := (score_eq_iff x y hxi.ne' (t := t)).mpr htSlope
  have hproj := card_direction_of_secant hCard hLines hnc hd hpᵢ hpⱼ hpij (hProjection.mp htScore)
  have hvalues : values (List.range 6) (score x y t) = I.image f := by
    ext v
    simp only [mem_values, List.mem_range, Finset.mem_image, hp]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨p i, ⟨i, hi, rfl⟩, he⟩,
      fun ⟨a, ⟨i, hi, hia⟩, he⟩ => ⟨i, hi, show f (p i) = v from hia ▸ he⟩⟩
  have hc : (values (List.range 6) (score x y t)).card = 4 := by
    rw [hvalues, slice_card_images_eq_of_same_fibers I f (directionProjection d)
      (fun _ _ _ _ => hProjection), hproj]
  have hdef := lineDeficit_of_blocks (List.range 6) (score x y t) id List.nodup_range
  simpa [hc] using congrArg (· == 2) hdef

/-- The equivalent secant-loss formulation of the six-point obstruction. -/
theorem sixPoint_planar_secantLoss_two_impossible [Module.Finite ℝ V]
    (hDim : Module.finrank ℝ V = 2) {I : Finset V} (hCard : I.card = 6)
    (hLoss : ∀ d : V, d ≠ 0 →
      (∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ directionProjection d a = directionProjection d b) →
      I.card - (I.image (directionProjection d)).card = 2) : False := by
  apply sixPoint_planar_not_lineAllEven hDim hCard
  intro d hd
  by_cases hSecant : ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧
      directionProjection d a = directionProjection d b
  · have hl := hLoss d hd hSecant
    rw [hCard] at hl
    have hc : (I.image (directionProjection d)).card = 4 := by omega
    rw [hc]
    exact ⟨2, rfl⟩
  · have hInj : Set.InjOn (directionProjection d) (I : Set V) := by
      intro a ha b hb h
      by_contra hab
      exact hSecant ⟨a, Finset.mem_coe.mp ha, b, Finset.mem_coe.mp hb, hab, h⟩
    rw [Finset.card_image_of_injOn hInj, hCard]
    exact ⟨3, rfl⟩

end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.sixPoint_planar_not_lineAllEven
#print axioms LineAllEven42059.Sweep.RealSweep.sixPoint_planar_secantLoss_two_impossible
