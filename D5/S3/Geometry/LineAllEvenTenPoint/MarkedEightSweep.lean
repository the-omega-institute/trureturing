/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedEightSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Marked Eight Sweep). -/
import D5.S3.Geometry.LineAllEvenTenPoint.ExactSpatialLiftSweep

/-! Exact finite schedules for the marked eight-point quotient of a spatial
ten-point line-all-even configuration. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical

section Ranking

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem slope_ties_of_parallel {e : V ≃ₗ[ℝ] ℝ × ℝ} {p q r s : V}
    {a t : ℝ} (h : s - r = a • (q - p))
    (ht : (e p).2 - t * (e p).1 = (e q).2 - t * (e q).1) :
    (e r).2 - t * (e r).1 = (e s).2 - t * (e s).1 := by
  obtain ⟨b, hb⟩ := score_eq_iff_direction.mp ht
  exact score_eq_iff_direction.mpr ⟨a * b, by rw [h, hb, mul_smul]⟩

theorem ranked_quotient_legalEight {I : Finset V}
    (e : V ≃ₗ[ℝ] ℝ × ℝ) (p : ℕ → V)
    (hcover : ∀ q, q ∈ I ↔ ∃ i < 8, p i = q)
    (hx : ∀ i < 8, ∀ j < 8, i < j → (e (p i)).1 < (e (p j)).1)
    (hnc : ¬ Collinear ℝ (I : Set V))
    (hrep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ UniqueSecantDirection I a b) :
    LegalTo (List.range 8).reverse (List.range 8)
      (realSchedule (List.range 8) (fun i => (e (p i)).1) (fun i => (e (p i)).2)) := by
  let x := fun i => (e (p i)).1
  let y := fun i => (e (p i)).2
  have hl {i : ℕ} (hi : i < 8) : p i ∈ I := (hcover _).mpr ⟨i, hi, rfl⟩
  have hinj {i j : ℕ} (hi : i < 8) (hj : j < 8) (he : p i = p j) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact ((hx i hi j hj hij).ne (congrArg (fun q => (e q).1) he)).elim
    · exact hij
    · exact ((hx j hj i hi hji).ne (congrArg (fun q => (e q).1) he.symm)).elim
  apply legal_realSchedule List.pairwise_lt_range
    (by simpa only [List.mem_range] using hx)
  · intro t _
    by_contra! he
    apply hnc
    refine (collinear_iff_of_mem (Finset.mem_coe.mpr (hl (i := 0) (by decide)))).mpr ⟨e.symm (1, t), ?_⟩
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (hcover q).mp (Finset.mem_coe.mp hq)
    obtain ⟨a, ha⟩ := score_eq_iff_direction.mp (he 0 (by decide) i (List.mem_range.mpr hi))
    exact ⟨a, eq_add_of_sub_eq ha⟩
  · intro t ht
    obtain ⟨i, hi, j, hj, hij, he⟩ := mem_times.mp ht
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have htij : score x y t i = score x y t j :=
      (score_eq_iff x y (ne_of_gt (hx _ hi' _ hj' hij))).mpr he
    have hij' : p i ≠ p j := fun h => hij.ne (hinj hi' hj' h)
    have h := hrep _ (hl hi') _ (hl hj') hij'
    unfold UniqueSecantDirection at h
    push Not at h
    obtain ⟨r, hr, s, hs, a, ha, hrs, hdiff⟩ := h
    obtain ⟨k, hk, rfl⟩ := (hcover r).mp hr
    obtain ⟨l, hl', rfl⟩ := (hcover s).mp hs
    have hkl : k ≠ l := by
      intro heq
      subst l
      rw [sub_self] at hrs
      exact (smul_ne_zero ha (sub_ne_zero.mpr hij'.symm)) hrs.symm
    have htk : score x y t k = score x y t l := slope_ties_of_parallel hrs htij
    have hpair (u v : ℕ) (hu : u < 8) (hv : v < 8) (huv : u < v)
        (htuv : score x y t u = score x y t v)
        (hdiff : ¬ SameUnorderedPair (p i) (p j) (p u) (p v)) :
        2 ≤ (tiePairs (List.range 8) (score x y t)).card := by
      apply Finset.one_lt_card.mpr
      refine ⟨(i, j), mem_tiePairs.mpr ⟨hi, hj, hij, htij⟩, (u, v),
        mem_tiePairs.mpr ⟨List.mem_range.mpr hu, List.mem_range.mpr hv, huv, htuv⟩, ?_⟩
      intro hh
      cases hh
      exact hdiff (Or.inl ⟨rfl, rfl⟩)
    rcases lt_or_gt_of_ne hkl with hh | hh
    · exact hpair k l hk hl' hh htk hdiff
    · apply hpair l k hl' hk hh htk.symm
      rintro (h | h)
      · exact hdiff (Or.inr h)
      · exact hdiff (Or.inl h)

private theorem exists_ranked_enum {I : Finset V} {n : ℕ} (hCard : I.card = n)
    {e : V ≃ₗ[ℝ] ℝ × ℝ}
    (he : Set.InjOn (fun p => (e p).1) (I : Set V)) :
    ∃ p : ℕ → V, (∀ q, q ∈ I ↔ ∃ i < n, p i = q) ∧
      (∀ i < n, ∀ j < n, i < j → (e (p i)).1 < (e (p j)).1) := by
  let f := fun p : V => (e p).1
  let L := (I.image f).sort
  have hlen : L.length = n := by
    rw [Finset.length_sort, Finset.card_image_of_injOn he, hCard]
  have hx (r : ℝ) (hr : r ∈ L) : ∃ q ∈ I, f q = r :=
    Finset.mem_image.mp ((Finset.mem_sort _).mp hr)
  let q (r : ℝ) : V := if hr : r ∈ L then (hx r hr).choose else 0
  have hq (r : ℝ) (hr : r ∈ L) : q r ∈ I ∧ f (q r) = r := by
    simpa only [q, dite_eq_left hr] using (hx r hr).choose_spec
  let p (i : ℕ) := q (L[i]?.getD 0)
  have hi (i : ℕ) (h : i < L.length) : p i ∈ I ∧ f (p i) = L[i] := by
    simpa only [p, List.getElem?_eq_getElem h, Option.getD_some] using
      hq L[i] (List.getElem_mem h)
  refine ⟨p, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      have hmem : f v ∈ L := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem f hv)
      obtain ⟨i, hil, hidx⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨i, hlen ▸ hil, he (hi i hil).1 hv ((hi i hil).2.trans hidx)⟩
    · rintro ⟨i, hi', rfl⟩
      exact (hi i (hlen.symm ▸ hi')).1
  · intro i hi' j hj' hij
    have hil : i < L.length := hlen.symm ▸ hi'
    have hjl : j < L.length := hlen.symm ▸ hj'
    change f (p i) < f (p j)
    rw [(hi i hil).2, (hi j hjl).2]
    exact List.pairwise_iff_getElem.mp (Finset.sortedLT_sort _).pairwise i j hil hjl hij

/-- Orient the first coordinate so the marked point has one of the first four ranks. -/
private theorem orient_marked_rank (r : Fin 8 → V) (M : Fin 8)
    (e : V ≃ₗ[ℝ] QuotientPoint) (σ : Fin 8 ≃ Fin 8)
    (hx : StrictMono fun i => (e (r (σ i))).1) :
    ∃ (e' : V ≃ₗ[ℝ] QuotientPoint) (σ' : Fin 8 ≃ Fin 8),
      (σ'.symm M).val < 4 ∧ StrictMono (fun i => (e' (r (σ' i))).1) := by
  by_cases hMark : (σ.symm M).val < 4
  · exact ⟨e, σ, hMark, hx⟩
  · let reflection := (LinearEquiv.neg ℝ (M := ℝ)).prodCongr (LinearEquiv.refl ℝ ℝ)
    refine ⟨e.trans reflection, Fin.revPerm.trans σ, ?_, ?_⟩
    · change (σ.symm M).rev.val < 4
      have hBound := (σ.symm M).isLt
      simp only [Fin.val_rev]
      omega
    · intro i j hij
      change -(e (r (σ i.rev))).1 < -(e (r (σ j.rev))).1
      exact neg_lt_neg (hx (Fin.rev_lt_rev.mpr hij))

end Ranking

theorem ranked_spatial_quotient_legalEight {S : Finset LiftedPoint} {d : LiftedPoint}
    (e : QuotientPlane d ≃ₗ[ℝ] QuotientPoint) (p : ℕ → QuotientPlane d)
    (hcover : ∀ q, q ∈ S.image (directionProjection d) ↔ ∃ i < 8, p i = q)
    (hx : ∀ i < 8, ∀ j < 8, i < j → (e (p i)).1 < (e (p j)).1)
    (hd : d ≠ 0) (hCard : S.card = 10)
    (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤) (hLines : LineAllEven S) :
    LegalTo (List.range 8).reverse (List.range 8)
      (realSchedule (List.range 8) (fun i => (e (p i)).1) (fun i => (e (p i)).2)) := by
  let I := S.image (directionProjection d)
  have hRank : Module.finrank ℝ (QuotientPlane d) = 2 := by
    rw [e.finrank_eq]
    simp [Module.finrank_prod]
  have hImageSpan : affineSpan ℝ (I : Set (QuotientPlane d)) = ⊤ := by
    rw [show (I : Set _) = directionProjection d '' (S : Set LiftedPoint) from Finset.coe_image]
    exact AffineMap.span_eq_top_of_surjective (directionProjection d).toAffineMap
      (Submodule.mkQ_surjective _) hSpan
  have hnc : ¬ Collinear ℝ (I : Set (QuotientPlane d)) := by
    intro hc
    have hLow := hc.finrank_le_one
    rw [← direction_affineSpan, hImageSpan, AffineSubspace.direction_top, finrank_top, hRank]
      at hLow
    omega
  have hEven : Even S.card := hCard.symm ▸ (show Even 10 from ⟨5, rfl⟩)
  apply ranked_quotient_legalEight e p hcover hx hnc
  intro a ha b hb hab hunique
  obtain ⟨u, hu, v, hv, _, _, huv, hlift⟩ :=
    exists_uniqueSecantDirection_lift_of_unique_projection hd ha hb hab hunique
  obtain ⟨r, hr, s, hs, hdiff, t, ht, he⟩ := another_secant_of_lineAllEven hEven hLines hu hv huv
  exact hdiff (hlift r hr s hs t ht he)

theorem ranked_spatial_quotient_mem_markedEightSchedules {S : Finset LiftedPoint}
    {d : LiftedPoint}
    (e : QuotientPlane d ≃ₗ[ℝ] QuotientPoint) (p : ℕ → QuotientPlane d)
    (hcover : ∀ q, q ∈ S.image (directionProjection d) ↔ ∃ i < 8, p i = q)
    (hx : ∀ i < 8, ∀ j < 8, i < j → (e (p i)).1 < (e (p j)).1)
    (height : LiftedPoint →ₗ[ℝ] ℝ) (hh : height d = 1)
    (hd : d ≠ 0) (hCard : S.card = 10)
    (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤) (hLines : LineAllEven S)
    (mark : Fin 8)
    (hweights : ∀ i < 8, (projectionFiber S (directionProjection d) (p i)).card =
      if i = mark.val then 3 else 1) :
    (mark.val, realSchedule (List.range 8) (fun i => (e (p i)).1)
      (fun i => (e (p i)).2)) ∈ markedEightSchedules := by
  apply mem_markedEightSchedules.mpr
  refine ⟨mark.isLt, mem_markedEightSchedulesAt.mpr ⟨
    ranked_spatial_quotient_legalEight e p hcover hx hd hCard hSpan hLines, ?_⟩⟩
  intro event he
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
  apply localDeficitTwo_iff.mpr
  apply ranked_spatial_event_exactTwo e p hcover hx height hh hCard hSpan hLines
  intro i hi
  simp [markedWeights, hi, hweights i hi]

/-- Rank the actual eight quotient labels, retaining the correspondence with
the marked lift and the ordered list of real base events. -/
theorem marked_lift_mem_markedEightSchedules {S : Finset LiftedPoint} {d : LiftedPoint}
    (e₀ : QuotientPlane d ≃ₗ[ℝ] QuotientPoint)
    (height : LiftedPoint →ₗ[ℝ] ℝ) (T : LiftedPoint ≃ₗ[ℝ] LiftedPoint)
    (q : Fin 8 → QuotientPoint) (M : Fin 8) (H : Finset ℝ) (z : Fin 8 → ℝ)
    (hd : d ≠ 0) (hh : height d = 1)
    (hT : ∀ a, T a = (baseCoordinates e₀ a, height a))
    (hq : Function.Injective q) (hH : H.card = 3)
    (hImage : S.image T = liftedFinset q M H z)
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) :
    ∃ (e : QuotientPlane d ≃ₗ[ℝ] QuotientPoint) (σ : Fin 8 ≃ Fin 8),
      let x := fun i : ℕ => if hi : i < 8 then (e (e₀.symm (q (σ ⟨i, hi⟩)))).1 else 0
      let y := fun i : ℕ => if hi : i < 8 then (e (e₀.symm (q (σ ⟨i, hi⟩)))).2 else 0
      (σ.symm M).val < 4 ∧ (∀ i < 8, ∀ j < 8, i < j → x i < x j) ∧
        ((σ.symm M).val, realSchedule (List.range 8) x y) ∈ markedEightSchedules := by
  let f := directionProjection d
  let I := S.image f
  let r := fun i => e₀.symm (q i)
  have hr : Function.Injective r := e₀.symm.injective.comp hq
  have hmem (v : LiftedPoint) :
      v ∈ liftedFinset q M H z ↔
        ∃ i, v.1 = q i ∧ if i = M then v.2 ∈ H else v.2 = z i := by
    change v ∈ (liftedFinset q M H z : Set LiftedPoint) ↔ _
    rw [coe_liftedFinset]
    rfl
  have hTop (i : Fin 8) : ∃ u : ℝ, (q i, u) ∈ liftedFinset q M H z := by
    by_cases hi : i = M
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
      exact ⟨u, (hmem _).mpr ⟨i, rfl, by simpa [hi] using hu⟩⟩
    · exact ⟨z i, (hmem _).mpr ⟨i, rfl, by simp [hi]⟩⟩
  have hI : I = Finset.univ.image r := by
    ext v
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hm : T a ∈ liftedFinset q M H z :=
        hImage ▸ Finset.mem_image_of_mem T ha
      obtain ⟨i, hi, _⟩ := (hmem _).mp hm
      rw [hT] at hi
      exact ⟨i, e₀.symm_apply_eq.mpr hi.symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨u, hu⟩ := hTop i
      rw [← hImage] at hu
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hu
      rw [hT] at he
      exact ⟨a, ha, e₀.eq_symm_apply.mpr (congrArg Prod.fst he)⟩
  have hEight : I.card = 8 := by
    rw [hI, Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  obtain ⟨e, he⟩ := exists_separating_coordinates (V := QuotientPlane d)
    (by rw [e₀.finrank_eq]; simp [Module.finrank_prod]) I
  obtain ⟨p, hp, hx⟩ := exists_ranked_enum hEight he
  have hpr (i : Fin 8) : ∃ j, r j = p i := by
    have hi := (hp (p i)).mpr ⟨i, i.isLt, rfl⟩
    rw [hI] at hi
    simpa using hi
  let label (i : Fin 8) := (hpr i).choose
  have hlabel (i : Fin 8) : r (label i) = p i := (hpr i).choose_spec
  have hlabelInj : Function.Injective label := by
    intro i j hij
    have hpij := (hlabel i).symm.trans ((congrArg r hij).trans (hlabel j))
    rcases lt_trichotomy i.val j.val with hl | hl | hl
    · exact ((hx i i.isLt j j.isLt hl).ne (congrArg (fun v => (e v).1) hpij)).elim
    · exact Fin.ext hl
    · exact ((hx j j.isLt i i.isLt hl).ne (congrArg (fun v => (e v).1) hpij.symm)).elim
  let σ := Equiv.ofBijective label ⟨hlabelInj, Finite.injective_iff_surjective.mp hlabelInj⟩
  have hσ (i : Fin 8) : r (σ i) = p i := hlabel i
  have hIncreasing : StrictMono (fun i => (e (r (σ i))).1) := by
    intro i j hij
    simpa only [hσ] using hx i i.isLt j j.isLt hij
  obtain ⟨e', σ', hMark, hRank⟩ := orient_marked_rank r M e σ hIncreasing
  have hWeight (i : Fin 8) :
      (projectionFiber S f (r (σ' i))).card = if i.val = (σ'.symm M).val then 3 else 1 := by
    let U := projectionFiber S f (r (σ' i))
    have hU : U.image T =
        if σ' i = M then H.image (fun u => (q M, u)) else {(q (σ' i), z (σ' i))} := by
      ext v
      have hv : v ∈ U.image T ↔ v ∈ liftedFinset q M H z ∧ v.1 = q (σ' i) := by
        constructor
        · intro hm
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨ha, hi⟩ := Finset.mem_filter.mp ha
          refine ⟨hImage ▸ Finset.mem_image_of_mem T ha, ?_⟩
          rw [hT]
          change e₀ (f a) = q (σ' i)
          rw [hi, show r (σ' i) = e₀.symm (q (σ' i)) from rfl, e₀.apply_symm_apply]
        · rintro ⟨hm, hi⟩
          rw [← hImage] at hm
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
          apply Finset.mem_image_of_mem
          refine Finset.mem_filter.mpr ⟨ha, e₀.injective ?_⟩
          rw [hT] at hi
          change e₀ (f a) = q (σ' i) at hi
          change e₀ (f a) = e₀ (e₀.symm (q (σ' i)))
          rw [e₀.apply_symm_apply]
          exact hi
      rw [hv, hmem]
      have he :
          (∃ j, v.1 = q j ∧ if j = M then v.2 ∈ H else v.2 = z j) ∧
            v.1 = q (σ' i) ↔
          v.1 = q (σ' i) ∧ if σ' i = M then v.2 ∈ H else v.2 = z (σ' i) := by
        constructor
        · rintro ⟨⟨j, hj, hz⟩, hi⟩
          obtain rfl := hq (hj.symm.trans hi)
          exact ⟨hi, hz⟩
        · intro h
          exact ⟨⟨σ' i, h.1, h.2⟩, h.1⟩
      rw [he]
      split
      · rename_i hi
        simp only [hi, Finset.mem_image]
        exact ⟨fun ⟨hv, hz⟩ => ⟨v.2, hz, Prod.ext hv.symm rfl⟩,
          fun ⟨u, hu, hv⟩ => ⟨(congrArg Prod.fst hv).symm, (congrArg Prod.snd hv) ▸ hu⟩⟩
      · rw [Finset.mem_singleton]
        exact ⟨fun ⟨hfst, hsnd⟩ => Prod.ext hfst hsnd,
          fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    have hm : σ' i = M ↔ i.val = (σ'.symm M).val :=
      σ'.eq_symm_apply.symm.trans Fin.ext_iff
    change U.card = _
    rw [← Finset.card_image_of_injective U T.injective, hU, ← if_congr hm rfl rfl]
    by_cases hi : σ' i = M
    · rw [ite_eq_left hi, ite_eq_left hi,
        Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he), hH]
    · rw [ite_eq_right hi, ite_eq_right hi, Finset.card_singleton]
  let p' (i : ℕ) := if hi : i < 8 then r (σ' ⟨i, hi⟩) else 0
  have hcover' (v : QuotientPlane d) : v ∈ I ↔ ∃ i < 8, p' i = v := by
    simp only [hI, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ'.symm i, (σ'.symm i).isLt, by simp [p', (σ'.symm i).isLt]⟩
    · rintro ⟨i, hi, hv⟩
      exact ⟨σ' ⟨i, hi⟩, by simpa [p', hi] using hv⟩
  have hx' (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) (hij : i < j) :
      (e' (p' i)).1 < (e' (p' j)).1 := by
    simpa only [p', hi, hj, dite_true] using
      hRank (show (⟨i, hi⟩ : Fin 8) < ⟨j, hj⟩ from hij)
  have h := ranked_spatial_quotient_mem_markedEightSchedules e' p' hcover' hx'
    height hh hd hCard hSpan hLines (σ'.symm M) (fun i hi => by
      simpa only [p', hi, dite_true] using hWeight ⟨i, hi⟩)
  refine ⟨e', σ', hMark, ?_, ?_⟩
  · intro i hi j hj hij
    simpa [p', r, hi, hj] using hx' i hi j hj hij
  · simpa only [p', r, apply_dite e', apply_dite Prod.fst, apply_dite Prod.snd,
      map_zero, Prod.fst_zero, Prod.snd_zero] using h

/-- Every configuration satisfying the ten-point hypotheses supplies a
ranked marked quotient in the finite exact-deficit search. -/
theorem tenPoint_exists_markedEightSchedule {S : Finset LiftedPoint}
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
        ((σ.symm M).val, realSchedule (List.range 8) x y) ∈ markedEightSchedules := by
  obtain ⟨d, e₀, height, T, q, M, H, z, hd, hh, hT, hq, hH, hImage, hSpan', hLines'⟩ :=
    tenPoint_exists_marked_lift hCard hSpan hLines
  obtain ⟨e, σ, hMark, hx, hm⟩ :=
    marked_lift_mem_markedEightSchedules e₀ height T q M H z hd hh hT hq hH hImage hCard hSpan hLines
  exact ⟨T, q, M, H, z, e₀.symm.trans e, σ, hq, hH, hImage, hSpan', hLines', hMark, hx, hm⟩

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.ranked_quotient_legalEight
#print axioms LineAllEven42059.Sweep.RealSweep.ranked_spatial_quotient_legalEight
#print axioms LineAllEven42059.Sweep.RealSweep.ranked_spatial_quotient_mem_markedEightSchedules

#print axioms LineAllEven42059.Sweep.RealSweep.marked_lift_mem_markedEightSchedules
#print axioms LineAllEven42059.Sweep.RealSweep.tenPoint_exists_markedEightSchedule
