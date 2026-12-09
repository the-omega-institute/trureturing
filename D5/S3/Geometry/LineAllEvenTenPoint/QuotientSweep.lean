/- GID: D5/S3/Geometry/LineAllEvenTenPoint/QuotientSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Quotient Sweep). -/
import D5.S3.Geometry.LineAllEvenTenPoint.RealSweep
import D5.S3.Geometry.LineAllEvenTenPoint.FourPointProjection

/-! The exhaustive sweep applies to actual two-dimensional quotient configurations. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Equality of scores is precisely parallelism
to the vector with coordinates `(1,t)`. -/
theorem score_eq_iff_direction {e : V ≃ₗ[ℝ] ℝ × ℝ} {p q : V} {t : ℝ} :
    (e p).2 - t * (e p).1 = (e q).2 - t * (e q).1 ↔
      ∃ a : ℝ, q - p = a • e.symm (1, t) := by
  constructor
  · intro h
    refine ⟨(e q).1 - (e p).1, e.injective ?_⟩
    rw [map_sub, map_smul, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp
    · change (e q).2 - (e p).2 = ((e q).1 - (e p).1) * t
      linarith only [h, show ((e q).1 - (e p).1) * t = t * (e q).1 - t * (e p).1 by ring]
  · rintro ⟨a, h⟩
    have hh := congrArg e h
    rw [map_sub, map_smul, LinearEquiv.apply_symm_apply] at hh
    have hx : (e q).1 - (e p).1 = a := by simpa using congrArg Prod.fst hh
    have hy : (e q).2 - (e p).2 = a * t := by simpa using congrArg Prod.snd hh
    linarith only [hy, congrArg (t * ·) hx, mul_comm a t,
      show t * ((e q).1 - (e p).1) = t * (e q).1 - t * (e p).1 by ring]

private theorem slope_ties_of_parallel {e : V ≃ₗ[ℝ] ℝ × ℝ} {p q r s : V}
    {a t : ℝ} (h : s - r = a • (q - p))
    (ht : (e p).2 - t * (e p).1 = (e q).2 - t * (e q).1) :
    (e r).2 - t * (e r).1 = (e s).2 - t * (e s).1 := by
  obtain ⟨b, hb⟩ := score_eq_iff_direction.mp ht
  exact score_eq_iff_direction.mpr ⟨a * b, by rw [h, hb, mul_smul]⟩

/-- Exact geometric interpretation of the finite event multiplicity. -/
theorem crossedPairs_eq_direction_card {e : V ≃ₗ[ℝ] ℝ × ℝ}
    (p : ℕ → V) (labels : Order) (h : labels.Pairwise (· < ·)) (t : ℝ) :
    crossedPairs (blocks labels (score (fun i => (e (p i)).1) (fun i => (e (p i)).2) t)) =
      ((labels.toFinset ×ˢ labels.toFinset).filter fun ij =>
        ij.1 < ij.2 ∧ ∃ a : ℝ, p ij.2 - p ij.1 = a • e.symm (1, t)).card := by
  unfold crossedPairs
  rw [← card_tiePairs h (f := score _ _ t)]
  congr 1
  ext ⟨i, j⟩
  simp only [tiePairs, Finset.mem_filter, score, score_eq_iff_direction]

/-- A ranked enumeration of six noncollinear points with repeated secant
directions gives a member of the checked exhaustive schedule. -/
theorem ranked_quotient_mem_sixSchedules {I : Finset V}
    (e : V ≃ₗ[ℝ] ℝ × ℝ) (p : ℕ → V)
    (hcover : ∀ q, q ∈ I ↔ ∃ i < 6, p i = q)
    (hx : ∀ i < 6, ∀ j < 6, i < j → (e (p i)).1 < (e (p j)).1)
    (hnc : ¬ Collinear ℝ (I : Set V))
    (hrep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ UniqueSecantDirection I a b) :
    realSchedule (List.range 6) (fun i => (e (p i)).1) (fun i => (e (p i)).2) ∈
      sixSchedules := by
  let x := fun i => (e (p i)).1
  let y := fun i => (e (p i)).2
  have hl {i : ℕ} (hi : i < 6) : p i ∈ I := (hcover _).mpr ⟨i, hi, rfl⟩
  have hinj {i j : ℕ} (hi : i < 6) (hj : j < 6) (he : p i = p j) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact ((hx i hi j hj hij).ne (congrArg (fun q => (e q).1) he)).elim
    · exact hij
    · exact ((hx j hj i hi hji).ne (congrArg (fun q => (e q).1) he.symm)).elim
  apply realSchedule_mem_sixSchedules hx
  · intro t _
    by_contra! he
    apply hnc
    refine (collinear_iff_of_mem (Finset.mem_coe.mpr (hl (i := 0) (by decide)))).mpr ⟨e.symm (1, t), ?_⟩
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (hcover q).mp (Finset.mem_coe.mp hq)
    obtain ⟨a, ha⟩ := score_eq_iff_direction.mp (he 0 (by decide) i hi)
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
    have hpair (u v : ℕ) (hu : u < 6) (hv : v < 6) (huv : u < v)
        (htuv : score x y t u = score x y t v)
        (hdiff : ¬ SameUnorderedPair (p i) (p j) (p u) (p v)) :
        2 ≤ (tiePairs (List.range 6) (score x y t)).card := by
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

private def shear (c : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1 + c * p.2, p.2)
  invFun p := (p.1 - c * p.2, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl
  map_add' p q := by
    apply Prod.ext
    · change p.1 + q.1 + c * (p.2 + q.2) = (p.1 + c * p.2) + (q.1 + c * q.2)
      ring
    · rfl
  map_smul' a p := by
    apply Prod.ext
    · change a * p.1 + c * (a * p.2) = a * (p.1 + c * p.2)
      ring
    · rfl

/-- A shear avoiding finitely many forbidden coefficients separates the
abscissas of any finite planar configuration. -/
theorem exists_separating_coordinates [Module.Finite ℝ V]
    (hDim : Module.finrank ℝ V = 2) (I : Finset V) :
    ∃ e : V ≃ₗ[ℝ] ℝ × ℝ, Set.InjOn (fun p => (e p).1) (I : Set V) := by
  let e : V ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.ofFinrankEq (R := ℝ) V (ℝ × ℝ)
    (by simpa [Module.finrank_prod, Module.finrank_self] using hDim)
  let bad : Finset ℝ := (I ×ˢ I).image fun pq =>
    ((e pq.2).1 - (e pq.1).1) / ((e pq.1).2 - (e pq.2).2)
  have hex : ∃ c : ℝ, c ∉ bad := by
    by_cases h : bad.Nonempty
    · obtain ⟨b, _, hb⟩ := Finset.exists_max_image bad id h
      refine ⟨b + 1, fun hc => ?_⟩
      have hh : b + 1 ≤ b := hb _ hc
      linarith
    · exact ⟨0, fun h' => h ⟨0, h'⟩⟩
  obtain ⟨c, hc⟩ := hex
  refine ⟨e.trans (shear c), ?_⟩
  intro p hp q hq h
  change (e p).1 + c * (e p).2 = (e q).1 + c * (e q).2 at h
  by_cases he : (e p).2 = (e q).2
  · exact e.injective (Prod.ext (by rw [he] at h; linarith) he)
  · exfalso
    apply hc
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change ((e q).1 - (e p).1) / ((e p).2 - (e q).2) = c
    apply (div_eq_iff (sub_ne_zero.mpr he)).mpr
    calc
      (e q).1 - (e p).1 = c * (e p).2 - c * (e q).2 := by linarith
      _ = _ := by ring

private theorem exists_ranked_enum {I : Finset V} (hCard : I.card = 6)
    {e : V ≃ₗ[ℝ] ℝ × ℝ}
    (he : Set.InjOn (fun p => (e p).1) (I : Set V)) :
    ∃ p : ℕ → V, (∀ q, q ∈ I ↔ ∃ i < 6, p i = q) ∧
      (∀ i < 6, ∀ j < 6, i < j → (e (p i)).1 < (e (p j)).1) := by
  let f := fun p : V => (e p).1
  let L := (I.image f).sort
  have hlen : L.length = 6 := by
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

/-- The actual planar configuration determines an exhaustive schedule after
choosing separating coordinates and ranking the points by abscissa. -/
theorem exists_quotient_mem_sixSchedules [Module.Finite ℝ V]
    (hDim : Module.finrank ℝ V = 2) {I : Finset V} (hCard : I.card = 6)
    (hnc : ¬ Collinear ℝ (I : Set V))
    (hrep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ UniqueSecantDirection I a b) :
    ∃ (e : V ≃ₗ[ℝ] ℝ × ℝ) (p : ℕ → V),
      (∀ q, q ∈ I ↔ ∃ i < 6, p i = q) ∧
      (∀ i < 6, ∀ j < 6, i < j → (e (p i)).1 < (e (p j)).1) ∧
      realSchedule (List.range 6) (fun i => (e (p i)).1) (fun i => (e (p i)).2) ∈
        sixSchedules := by
  obtain ⟨e, he⟩ := exists_separating_coordinates hDim I
  obtain ⟨p, hp, hx⟩ := exists_ranked_enum hCard he
  exact ⟨e, p, hp, hx, ranked_quotient_mem_sixSchedules e p hp hx hnc hrep⟩

/-- An actual six-point quotient of a spanning ten-point line-all-even
configuration yields a schedule in the checked list. -/
theorem lineAllEven_quotient_mem_sixSchedules {S : Finset LiftedPoint} {d : LiftedPoint}
    (hd : d ≠ 0) (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) (hSix : (S.image (directionProjection d)).card = 6) :
    let I := S.image (directionProjection d)
    ∃ (e : (LiftedPoint ⧸ Submodule.span ℝ {d}) ≃ₗ[ℝ] ℝ × ℝ)
      (p : ℕ → LiftedPoint ⧸ Submodule.span ℝ {d}),
      (∀ q, q ∈ I ↔ ∃ i < 6, p i = q) ∧
      (∀ i < 6, ∀ j < 6, i < j → (e (p i)).1 < (e (p j)).1) ∧
      realSchedule (List.range 6) (fun i => (e (p i)).1) (fun i => (e (p i)).2) ∈
        sixSchedules := by
  let I := S.image (directionProjection d)
  have hRank : Module.finrank ℝ (LiftedPoint ⧸ Submodule.span ℝ {d}) = 2 := by
    have h := (Submodule.span ℝ {d}).finrank_quotient_add_finrank
    rw [finrank_span_singleton hd] at h
    change _ + 1 = Module.finrank ℝ ((ℝ × ℝ) × ℝ) at h
    simp only [Module.finrank_prod, Module.finrank_self] at h
    omega
  have hImageSpan : affineSpan ℝ (I : Set (LiftedPoint ⧸ Submodule.span ℝ {d})) = ⊤ := by
    rw [show (I : Set _) = directionProjection d '' (S : Set LiftedPoint) from Finset.coe_image]
    change affineSpan ℝ ((directionProjection d).toAffineMap '' (S : Set LiftedPoint)) = ⊤
    exact AffineMap.span_eq_top_of_surjective (directionProjection d).toAffineMap
      (Submodule.mkQ_surjective _) hSpan
  have hnc : ¬ Collinear ℝ (I : Set (LiftedPoint ⧸ Submodule.span ℝ {d})) := by
    intro hc
    have hLow := hc.finrank_le_one
    rw [← direction_affineSpan, hImageSpan, AffineSubspace.direction_top, finrank_top, hRank]
      at hLow
    omega
  have hEven : Even S.card := hCard.symm ▸ (show Even 10 from ⟨5, rfl⟩)
  apply exists_quotient_mem_sixSchedules hRank hSix hnc
  intro a ha b hb hab hunique
  obtain ⟨p, hp, q, hq, _, _, hpq, hlift⟩ :=
    exists_uniqueSecantDirection_lift_of_unique_projection hd ha hb hab hunique
  obtain ⟨r, hr, s, hs, hdiff, t, ht, he⟩ := another_secant_of_lineAllEven hEven hLines hp hq hpq
  exact hdiff (hlift r hr s hs t ht he)

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.score_eq_iff_direction
#print axioms LineAllEven42059.Sweep.RealSweep.crossedPairs_eq_direction_card
#print axioms LineAllEven42059.Sweep.RealSweep.ranked_quotient_mem_sixSchedules
#print axioms LineAllEven42059.Sweep.RealSweep.exists_separating_coordinates
#print axioms LineAllEven42059.Sweep.RealSweep.exists_quotient_mem_sixSchedules
#print axioms LineAllEven42059.Sweep.RealSweep.lineAllEven_quotient_mem_sixSchedules
