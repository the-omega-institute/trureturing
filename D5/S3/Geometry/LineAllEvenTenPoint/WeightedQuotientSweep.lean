/- GID: D5/S3/Geometry/LineAllEvenTenPoint/WeightedQuotientSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Weighted Quotient Sweep). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SimultaneousLiftSweep
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointSweepCounts
import Mathlib.Order.Prod.Lex.Basic

/-! The simultaneous lifts of a six-point quotient use its actual fiber sizes. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical BigOperators

private def quotientRank {B : Type*} (p : ℕ → B) (b : B) : ℕ :=
  if h : ∃ i < 6, p i = b then h.choose else 0

private theorem quotientRank_spec {B : Type*} {p : ℕ → B} {b : B}
    (h : ∃ i < 6, p i = b) : quotientRank p b < 6 ∧ p (quotientRank p b) = b := by
  simpa only [quotientRank, dite_eq_left h] using h.choose_spec

abbrev LiftLabel := ℕ ×ₗ ℝ
private def labelIndex (v : LiftLabel) : ℕ := (ofLex v).1
private def labelHeight (v : LiftLabel) : ℝ := (ofLex v).2

private theorem map_index_sort_eq_expand (T : Finset LiftLabel) (line : Order)
    (weights : Weights) (hs : line.Pairwise (· < ·))
    (hcover : ∀ v ∈ T, labelIndex v ∈ line)
    (hcount : ∀ i ∈ line, (T.filter fun v => labelIndex v = i).card = weights[i]?.getD 0) :
    T.sort.map labelIndex = expandLine weights line := by
  let L := fun i => (T.filter fun v => labelIndex v = i).sort
  have hL (i : ℕ) (v : LiftLabel) : v ∈ L i ↔ v ∈ T ∧ labelIndex v = i := by
    exact (Finset.mem_sort _).trans Finset.mem_filter
  have hs' : (line.flatMap L).Pairwise (· < ·) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (Finset.sortedLT_sort _).pairwise, ?_⟩
    apply hs.imp
    intro i j hij v hv w hw
    apply Prod.Lex.lt_iff.mpr
    left
    change labelIndex v < labelIndex w
    rwa [((hL i v).mp hv).2, ((hL j w).mp hw).2]
  have hperm : T.sort.Perm (line.flatMap L) := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hs'.imp fun h => h.ne)).mpr
    intro v
    rw [Finset.mem_sort, List.mem_flatMap]
    exact ⟨fun h => ⟨labelIndex v, hcover v h, (hL _ _).mpr ⟨h, rfl⟩⟩,
      fun ⟨i, _, hv⟩ => ((hL i v).mp hv).1⟩
  rw [List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (lt_asymm h g).elim)
    (Finset.sortedLT_sort T).pairwise hs' hperm, List.map_flatMap, expandLine]
  apply List.flatMap_congr
  intro i hi
  have hlen : (L i).length = (T.filter fun v => labelIndex v = i).card := by simp [L]
  rw [← hcount i hi, ← hlen]
  exact List.map_eq_replicate_iff.mpr fun v hv => ((hL i v).mp hv).2

private theorem card_encoded_score_fiber {V : Type*} (S : Finset V)
    (base lift : V → ℝ) (enc : V → LiftLabel) (encLift : LiftLabel → ℝ)
    (hinj : Set.InjOn enc S) (hscore : ∀ a ∈ S, encLift (enc a) = lift a) (l : ℝ) :
    lineDeficit ((blocks ((scoreFiber S base l).image enc).sort encLift).map
      (List.map labelIndex)) = scoreDeficit S base lift l := by
  rw [lineDeficit_of_blocks _ _ _ (Finset.sort_nodup _ _)]
  simp only [Finset.length_sort, values, Finset.sort_toFinset, Finset.image_image, scoreDeficit]
  have hsub : scoreFiber S base l ⊆ S := Finset.filter_subset _ _
  rw [Finset.card_image_of_injOn (hinj.mono hsub)]
  have he : Set.EqOn (encLift ∘ enc) lift (scoreFiber S base l) :=
    fun a ha => hscore a (hsub ha)
  rw [Finset.image_congr he]

private theorem liftDeficit_eq_spatial_sum {V : Type*} (S : Finset V)
    (base lift : V → ℝ) (enc : V → LiftLabel) (encLift : LiftLabel → ℝ)
    (hinj : Set.InjOn enc S) (hscore : ∀ a ∈ S, encLift (enc a) = lift a) (active : Finset ℝ) :
    liftDeficit (active.sort.map fun l =>
      (blocks ((scoreFiber S base l).image enc).sort encLift).map (List.map labelIndex)) =
      ∑ l ∈ active, scoreDeficit S base lift l := by
  simp only [liftDeficit, List.map_map, Function.comp_def,
    card_encoded_score_fiber S base lift enc encLift hinj hscore]
  change ((active.sort : Multiset ℝ).map (scoreDeficit S base lift)).sum =
    (active.val.map (scoreDeficit S base lift)).sum
  rw [Finset.sort_eq]

section RankedLift

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {d : V}

theorem ranked_spatial_event_legalLiftTo {S : Finset V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (p : ℕ → QuotientPlane d)
    (hcover : ∀ q, q ∈ S.image (directionProjection d) ↔ ∃ i < 6, p i = q)
    (hx : ∀ i < 6, ∀ j < 6, i < j → (e (p i)).1 < (e (p j)).1)
    (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    (heven : Even S.card) (hLines : LineAllEven S) (s : ℝ) :
    let event := blocks (List.range 6)
      (score (fun i => (e (p i)).1) (fun i => (e (p i)).2) s)
    let words := expandedLines (fiberWeights S (directionProjection d) p) event
    ∃ path, LegalLiftTo (words.map List.reverse) words path := by
  let q := directionProjection d
  let base := baseScore e s
  let f := score (fun i => (e (p i)).1) (fun i => (e (p i)).2) s
  let weights := fiberWeights S q p
  let rank := fun a => quotientRank p (q a)
  let enc : V → LiftLabel := fun a => toLex (rank a, height a)
  let x := fun v : LiftLabel => (e (p (labelIndex v))).1
  let y := labelHeight
  have hrank (a : V) (ha : a ∈ S) : rank a < 6 ∧ p (rank a) = q a :=
    quotientRank_spec ((hcover _).mp (Finset.mem_image_of_mem q ha))
  have habscissa (a : V) (ha : a ∈ S) : x (enc a) = (baseCoordinates e a).1 := by
    change (e (p (rank a))).1 = (e (q a)).1
    rw [(hrank a ha).2]
  have hbase (a : V) (ha : a ∈ S) : f (rank a) = base a := by
    change (e (p (rank a))).2 - s * (e (p (rank a))).1 = (e (q a)).2 - s * (e (q a)).1
    rw [(hrank a ha).2]
  have hp (i j : ℕ) (hi : i < 6) (hj : j < 6) (he : p i = p j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact ((hx i hi j hj h).ne (congrArg (fun v => (e v).1) he)).elim
    · exact h
    · exact ((hx j hj i hi h).ne (congrArg (fun v => (e v).1) he.symm)).elim
  have hrank_iff (a : V) (ha : a ∈ S) (i : ℕ) (hi : i < 6) :
      rank a = i ↔ q a = p i := by
    refine ⟨fun h => by rw [← h, (hrank a ha).2], fun h => ?_⟩
    exact hp _ i (hrank a ha).1 hi ((hrank a ha).2.trans h)
  have henc : Set.InjOn enc S := by
    intro a ha b hb he
    have hi : rank a = rank b := congrArg labelIndex he
    have hh' : height a = height b := congrArg labelHeight he
    have hq : q a = q b := by rw [← (hrank a ha).2, ← (hrank b hb).2, hi]
    exact eq_of_baseCoordinates_eq_height_eq e height hh (congrArg e hq) hh'
  have hscore (t : ℝ) (a : V) (ha : a ∈ S) :
      score x y t (enc a) = spatialLiftScore e height t a := by
    exact congrArg (fun u => height a - t * u) (habscissa a ha)
  have hvals : values (List.range 6) f = S.image base := by
    ext l
    rw [mem_values, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hf⟩
      have hi' := List.mem_range.mp hi
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp ((hcover (p i)).mpr ⟨i, hi', rfl⟩)
      exact ⟨a, ha, (hbase a ha).symm.trans (by rwa [(hrank_iff a ha i hi').mpr he])⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨rank a, List.mem_range.mpr (hrank a ha).1, hbase a ha⟩
  let L := fun l => ((scoreFiber S base l).image enc).sort
  have hL (l : ℝ) (v : LiftLabel) : v ∈ L l ↔ ∃ a ∈ scoreFiber S base l, enc a = v :=
    (Finset.mem_sort _).trans Finset.mem_image
  have hcard (l : ℝ) :
      (fiber (List.range 6) f l).length = ((scoreFiber S base l).image q).card := by
    have hnodup : (fiber (List.range 6) f l).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun i _ => p i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi, hf⟩ := mem_fiber.mp (List.mem_toFinset.mp hi)
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp ((hcover (p i)).mpr
        ⟨i, List.mem_range.mp hi, rfl⟩)
      have hr := (hrank_iff a ha i (List.mem_range.mp hi)).mpr he
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by rw [← hbase a ha, hr, hf]⟩, he⟩
    · intro i hi j hj he
      exact hp i j (List.mem_range.mp (mem_fiber.mp (List.mem_toFinset.mp hi)).1)
        (List.mem_range.mp (mem_fiber.mp (List.mem_toFinset.mp hj)).1) he
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨ha, hl⟩ := Finset.mem_filter.mp ha
      exact ⟨rank a, List.mem_toFinset.mpr (mem_fiber.mpr
        ⟨List.mem_range.mpr (hrank a ha).1, (hbase a ha).trans hl⟩), (hrank a ha).2⟩
  let active := activeBaseScores S e s
  let lines := active.sort.map L
  have hlineMap (l : ℝ) : (L l).map labelIndex = expandLine weights (fiber (List.range 6) f l) := by
    apply map_index_sort_eq_expand
    · exact List.pairwise_lt_range.filter _
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ha, hl⟩ := Finset.mem_filter.mp ha
      exact mem_fiber.mpr ⟨List.mem_range.mpr (hrank a ha).1, (hbase a ha).trans hl⟩
    · intro i hi
      obtain ⟨hi, hf⟩ := mem_fiber.mp hi
      have hi' := List.mem_range.mp hi
      rw [getElem?_fiberWeights S q p hi']
      have he : (((scoreFiber S base l).image enc).filter fun v => labelIndex v = i) =
          (S.filter fun a => q a = p i).image enc := by
        ext v
        constructor
        · intro hv
          obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨ha, _⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
            ⟨ha, (hrank_iff a ha i hi').mp hv'⟩, rfl⟩
        · intro hv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨ha, hq⟩ := Finset.mem_filter.mp ha
          have hr := (hrank_iff a ha i hi').mpr hq
          have hb : base a = l := by rw [← hbase a ha, hr, hf]
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩, rfl⟩, hr⟩
      rw [he, Finset.card_image_of_injOn (henc.mono (Finset.filter_subset _ _))]
  have hwords : lines.map (List.map labelIndex) = expandedLines weights (blocks (List.range 6) f) := by
    have hactive : active.sort =
        (values (List.range 6) f).sort.filter (fun l => decide (1 < (fiber (List.range 6) f l).length)) := by
      rw [hvals]
      have hl := (Finset.sortedLT_sort (S.image base)).pairwise.filter
        (fun l => decide (1 < (fiber (List.range 6) f l).length))
      apply List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (lt_asymm h g).elim)
        (Finset.sortedLT_sort active).pairwise hl
      apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hl.imp fun h => h.ne)).mpr
      intro l
      simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq, hcard]
      exact Finset.mem_filter
    simp only [lines, expandedLines, blocks, List.map_map, Function.comp_def, hlineMap,
      List.filter_map, hactive]
  have hbnd (l : ℝ) (v : LiftLabel) (hv : v ∈ L l) : labelIndex v < 6 := by
    obtain ⟨a, ha, rfl⟩ := (hL _ _).mp hv
    exact (hrank a (Finset.mem_filter.mp ha).1).1
  have hlt (l : ℝ) (i j : LiftLabel) (hi : i ∈ L l) (hj : j ∈ L l) :
      x i < x j ↔ labelIndex i < labelIndex j := by
    refine ⟨fun h => ?_, hx _ (hbnd l i hi) _ (hbnd l j hj)⟩
    rcases lt_trichotomy (labelIndex i) (labelIndex j) with he | he | he
    · exact he
    · exact (h.ne (congrArg (fun k => (e (p k)).1) he)).elim
    · exact (lt_asymm h (hx _ (hbnd l j hj) _ (hbnd l i hi) he)).elim
  have hdeficit (t : ℝ) (ht : t ∈ globalLiftTimes lines x y) :
      0 < liftDeficit (simultaneousEvent lines x y labelIndex t) ∧
      liftDeficit (simultaneousEvent lines x y labelIndex t) % 2 = 0 := by
    obtain ⟨labels, hlabels, htime⟩ := mem_globalLiftTimes.mp ht
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlabels
    obtain ⟨i, hi, j, hj, hxij, hs⟩ := mem_liftTimes.mp htime
    obtain ⟨a, ha, rfl⟩ := (hL _ _).mp hi
    obtain ⟨b, hb, rfl⟩ := (hL _ _).mp hj
    obtain ⟨ha, hal⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbl⟩ := Finset.mem_filter.mp hb
    have htie := (score_eq_iff x y hxij.ne.symm).mpr hs
    rw [hscore t a ha, hscore t b hb] at htie
    have hne : a ≠ b := fun h => hxij.ne (congrArg (fun a => x (enc a)) h)
    have heq : liftDeficit (simultaneousEvent lines x y labelIndex t) =
        ∑ l ∈ active, scoreDeficit S base (spatialLiftScore e height t) l := by
      simpa only [lines, L, simultaneousEvent, List.map_map, Function.comp_def, liftLineEvent] using
        liftDeficit_eq_spatial_sum S base _ enc _ henc (hscore t) active
    rw [heq]
    exact sum_active_spatialLiftDeficit_pos_even e height hh heven hLines ha hb hne
      (hal.trans hbl.symm) htie
  have hlegal := legal_simultaneousLiftSweep lines x y labelIndex
    (fun labels hl => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
      exact (Finset.sortedLT_sort _).pairwise)
    (fun labels hl => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
      intro i hi j hj hij
      rcases Prod.Lex.lt_iff.mp hij with h | ⟨h, hy⟩
      · exact Or.inl ((hlt l i j hi hj).mpr h)
      · exact Or.inr ⟨congrArg (fun k => (e (p k)).1) h, hy⟩)
    (fun labels hl => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
      exact fun i hi j hj => hlt l i j hi hj)
    hdeficit
  rw [hwords] at hlegal
  exact ⟨_, hlegal⟩

/-- Once the abscissa ranking is chosen, the single weight list is fixed by
the actual occupied spatial fibers and is shared by every base event. -/
theorem ranked_spatial_mem_weightedSixSchedules {S : Finset V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (p : ℕ → QuotientPlane d)
    (hcover : ∀ q, q ∈ S.image (directionProjection d) ↔ ∃ i < 6, p i = q)
    (hx : ∀ i < 6, ∀ j < 6, i < j → (e (p i)).1 < (e (p j)).1)
    (hd : d ≠ 0) (hCard : S.card = 10) (hLines : LineAllEven S)
    (hbase : realSchedule (List.range 6) (fun i => (e (p i)).1)
      (fun i => (e (p i)).2) ∈ sixSchedules) :
    (realSchedule (List.range 6) (fun i => (e (p i)).1) (fun i => (e (p i)).2),
      fiberWeights S (directionProjection d) p) ∈ weightedSixSchedules := by
  obtain ⟨height, hh⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  have hp : Function.Injective (fun i : Fin 6 => p i) := by
    intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((hx i i.isLt j j.isLt h).ne (congrArg (fun v => (e v).1) he)).elim
    · exact h
    · exact ((hx j j.isLt i i.isLt h).ne (congrArg (fun v => (e v).1) he.symm)).elim
  have hweights := fiberWeights_mem_tenWeights (directionProjection d) p hCard hcover hp
  apply mem_weightedSixSchedules.mpr
  refine ⟨mem_sixSchedules.mp hbase, mem_positiveCompositions.mp hweights, ?_⟩
  intro event he
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
  have heven : Even S.card := hCard.symm ▸ (show Even 10 from ⟨5, rfl⟩)
  exact ranked_spatial_event_legalLiftTo e p hcover hx height hh heven hLines s

theorem schedule_mem_paritySixSchedules_of_weighted {schedule : Schedule} {weights : Weights}
    (h : (schedule, weights) ∈ weightedSixSchedules) : schedule ∈ paritySixSchedules := by
  unfold weightedSixSchedules at h
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
  cases he
  apply List.mem_filter.mpr
  refine ⟨hs, ?_⟩
  cases eq : admissibleWeights schedule with
  | nil => simp [eq] at hw
  | cons a as => simp

/-- A real spatial ten-point set with a six-point quotient gives a member
of the weighted enumeration, with the weights of that particular quotient. -/
theorem lineAllEven_quotient_mem_weightedSixSchedules {S : Finset LiftedPoint} {d : LiftedPoint}
    (hd : d ≠ 0) (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) (hSix : (S.image (directionProjection d)).card = 6) :
    ∃ (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (p : ℕ → QuotientPlane d),
      (∀ q, q ∈ S.image (directionProjection d) ↔ ∃ i < 6, p i = q) ∧
      (∀ i < 6, ∀ j < 6, i < j → (e (p i)).1 < (e (p j)).1) ∧
      let schedule := realSchedule (List.range 6) (fun i => (e (p i)).1) (fun i => (e (p i)).2)
      (schedule, fiberWeights S (directionProjection d) p) ∈ weightedSixSchedules ∧
      schedule ∈ paritySixSchedules := by
  obtain ⟨e, p, hcover, hx, hbase⟩ :=
    lineAllEven_quotient_mem_sixSchedules hd hCard hSpan hLines hSix
  have hw := ranked_spatial_mem_weightedSixSchedules e p hcover hx hd hCard hLines hbase
  exact ⟨e, p, hcover, hx, hw, schedule_mem_paritySixSchedules_of_weighted hw⟩

end RankedLift
end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.ranked_spatial_event_legalLiftTo

#print axioms LineAllEven42059.Sweep.RealSweep.ranked_spatial_mem_weightedSixSchedules
#print axioms LineAllEven42059.Sweep.RealSweep.schedule_mem_paritySixSchedules_of_weighted
#print axioms LineAllEven42059.Sweep.RealSweep.lineAllEven_quotient_mem_weightedSixSchedules

#check LineAllEven42059.Sweep.weightedSixSchedules_count
#check LineAllEven42059.Sweep.paritySixSchedules_count
#print axioms LineAllEven42059.Sweep.weightedSixSchedules_count
#print axioms LineAllEven42059.Sweep.paritySixSchedules_count
