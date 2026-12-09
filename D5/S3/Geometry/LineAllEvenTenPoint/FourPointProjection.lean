/- GID: D5/S3/Geometry/LineAllEvenTenPoint/FourPointProjection
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Four Point Projection). -/
import D5.S3.Geometry.LineAllEvenTenPoint.RepeatedSecants
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Excluding four projected points in the ten-point case of
Kalmanovich and Nivasch, arXiv:2612.11566v1, Problem 5.1.
-/

namespace LineAllEven42059

open scoped Classical

section Directions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The secant from a to b determines a direction realized by just one
unordered pair in I. The caller supplies distinct endpoints in I. -/
def UniqueSecantDirection (I : Finset V) (a b : V) : Prop :=
  ∀ r ∈ I, ∀ s ∈ I, ∀ t : ℝ, t ≠ 0 →
    s - r = t • (b - a) → SameUnorderedPair a b r s

private theorem exists_projection_ne {I : Finset V} (hI : ¬ Collinear ℝ (I : Set V))
    {a : V} (ha : a ∈ I) (d : V) :
    ∃ b ∈ I, directionProjection d a ≠ directionProjection d b := by
  by_contra! h
  apply hI
  refine (collinear_iff_of_mem (Finset.mem_coe.mpr ha)).mpr ⟨d, ?_⟩
  intro x hx
  obtain ⟨t, ht⟩ := directionProjection_eq_iff.mp (h x hx)
  exact ⟨t, eq_add_of_sub_eq ht⟩

private theorem projection_pair_injective {u v : V}
    (h : directionProjection u v ≠ 0) {x y : V}
    (hu : directionProjection u x = directionProjection u y)
    (hv : directionProjection v x = directionProjection v y) : x = y := by
  obtain ⟨t, ht⟩ := directionProjection_eq_iff.mp hv
  have he := congrArg (directionProjection u) ht
  rw [map_sub, hu, sub_self, map_smul] at he
  have ht0 := (smul_eq_zero.mp he.symm).resolve_right h
  rw [ht0, zero_smul] at ht
  exact (sub_eq_zero.mp ht).symm

private theorem unique_secant_of_three_in_fiber {I : Finset V} {a b c e d : V}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (he : e ∈ I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hCard : I.card = 4)
    (hAB : directionProjection d a = directionProjection d b)
    (hAC : directionProjection d a = directionProjection d c)
    (hAE : directionProjection d a ≠ directionProjection d e) :
    UniqueSecantDirection I a e := by
  have hae : a ≠ e := fun h => hAE (congrArg _ h)
  have hbe : b ≠ e := fun h => hAE (hAB.trans (congrArg _ h))
  have hce : c ≠ e := fun h => hAE (hAC.trans (congrArg _ h))
  have hFull : I = {a, b, c, e} := by
    symm
    refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb, hc, he]) ?_
    rw [hCard, Finset.card_eq_four.mpr ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩]
  have hSame : ∀ x ∈ I, x ≠ e → directionProjection d x = directionProjection d a := by
    intro x hx hxe
    rw [hFull] at hx
    simp at hx
    rcases hx with (rfl | rfl | rfl | rfl)
    · rfl
    · exact hAB.symm
    · exact hAC.symm
    · exact (hxe rfl).elim
  have hNonzero : directionProjection d (e - a) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    exact Ne.symm hAE
  let Q := directionProjection (e - a)
  have hQae : Q a = Q e :=
    directionProjection_eq_iff.mpr ⟨1, by rw [one_smul]⟩
  intro r hr s hs t ht h
  have hrs : r ≠ s := by
    intro heq
    rw [heq, sub_self] at h
    exact (smul_ne_zero ht (sub_ne_zero.mpr hae.symm)) h.symm
  have hQrs : Q r = Q s := directionProjection_eq_iff.mpr ⟨t, h⟩
  have hEnd : r = e ∨ s = e := by
    by_contra! h
    exact hrs (projection_pair_injective hNonzero
      ((hSame r hr h.1).trans (hSame s hs h.2).symm) hQrs)
  rcases hEnd with rfl | rfl
  · have hsa : s = a := projection_pair_injective hNonzero
      (hSame s hs hrs.symm) (hQrs.symm.trans hQae.symm)
    exact Or.inr ⟨hsa.symm, rfl⟩
  · have hra : r = a := projection_pair_injective hNonzero
      (hSame r hr hrs) (hQrs.trans hQae.symm)
    exact Or.inl ⟨hra.symm, rfl⟩

private theorem repeat_on_opposite_pair {I : Finset V} {a b c e : V}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hCover : ∀ x ∈ I, x = a ∨ x = b ∨ x = c ∨ x = e)
    (hNoTriple : ∀ {d x y z : V}, x ∈ I → y ∈ I → z ∈ I →
      x ≠ y → x ≠ z → y ≠ z →
      directionProjection d x = directionProjection d y →
      directionProjection d x = directionProjection d z → False)
    (hRepeat : ¬ UniqueSecantDirection I a b) :
    ∃ t : ℝ, t ≠ 0 ∧ e - c = t • (b - a) := by
  unfold UniqueSecantDirection at hRepeat
  push Not at hRepeat
  obtain ⟨r, hr, s, hs, t, ht, h, hDifferent⟩ := hRepeat
  let Q := directionProjection (b - a)
  have hQab : Q a = Q b :=
    directionProjection_eq_iff.mpr ⟨1, by rw [one_smul]⟩
  have hQrs : Q r = Q s := directionProjection_eq_iff.mpr ⟨t, h⟩
  have hrs : r ≠ s := by
    intro heq
    rw [heq, sub_self] at h
    exact (smul_ne_zero ht (sub_ne_zero.mpr hab.symm)) h.symm
  have hOnly : ∀ x ∈ I, Q x = Q a → x = a ∨ x = b := by
    intro x hx hxQ
    by_contra! hxne
    exact hNoTriple ha hb hx hab hxne.1.symm hxne.2.symm hQab hxQ.symm
  have hDisjoint : r ≠ a ∧ r ≠ b ∧ s ≠ a ∧ s ≠ b := by
    have hr' := hOnly r hr
    have hs' := hOnly s hs
    grind [SameUnorderedPair]
  have hOpposite : (r = c ∧ s = e) ∨ (r = e ∧ s = c) := by
    have hr' := hCover r hr
    have hs' := hCover s hs
    grind
  rcases hOpposite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨t, ht, h⟩
  · exact ⟨-t, neg_ne_zero.mpr ht, by rw [neg_smul, ← h, neg_sub]⟩

/-- Four noncollinear points determine a direction realized by exactly one
unordered pair. The proof only uses the real vector-space structure. -/
theorem exists_uniqueSecantDirection_of_card_four {I : Finset V}
    (hCard : I.card = 4) (hI : ¬ Collinear ℝ (I : Set V)) :
    ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ UniqueSecantDirection I a b := by
  by_contra hNone
  have hRepeat : ∀ {a b : V}, a ∈ I → b ∈ I → a ≠ b → ¬ UniqueSecantDirection I a b :=
    fun ha hb hab h => hNone ⟨_, ha, _, hb, hab, h⟩
  have hNoTriple : ∀ {d x y z : V}, x ∈ I → y ∈ I → z ∈ I →
      x ≠ y → x ≠ z → y ≠ z →
      directionProjection d x = directionProjection d y →
      directionProjection d x = directionProjection d z → False := by
    intro d x y z hx hy hz hxy hxz hyz hPxy hPxz
    obtain ⟨e, he, hPxe⟩ := exists_projection_ne hI hx d
    have hxe : x ≠ e := fun h => hPxe (congrArg _ h)
    exact hRepeat hx he hxe
      (unique_secant_of_three_in_fiber hx hy hz he hxy hxz hyz hCard hPxy hPxz hPxe)
  obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, hFull⟩ := Finset.card_eq_four.mp hCard
  have ha : a ∈ I := by simp [hFull]
  have hb : b ∈ I := by simp [hFull]
  have hc : c ∈ I := by simp [hFull]
  have he : e ∈ I := by simp [hFull]
  have hCover (x : V) (hx : x ∈ I) : x = a ∨ x = b ∨ x = c ∨ x = e := by
    simpa [hFull] using hx
  obtain ⟨u, _, hu⟩ := repeat_on_opposite_pair ha hb hab hCover hNoTriple (hRepeat ha hb hab)
  obtain ⟨v, _, hv⟩ := repeat_on_opposite_pair (c := b) (e := e) ha hc hac
    (fun x hx => by have := hCover x hx; grind) hNoTriple (hRepeat ha hc hac)
  let P := directionProjection (b - a)
  let Q := directionProjection (c - a)
  have hPb : P (b - a) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact directionProjection_eq_iff.mpr ⟨1, by rw [one_smul]⟩ |>.symm
  have hQc : Q (c - a) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact directionProjection_eq_iff.mpr ⟨1, by rw [one_smul]⟩ |>.symm
  have hPc : P (c - a) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    intro h
    exact hNoTriple ha hb hc hab hac hbc (sub_eq_zero.mp (by simpa only [map_sub] using hPb)).symm h.symm
  have hQb : Q (b - a) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    intro h
    exact hNoTriple ha hc hb hac hab hbc.symm
      (sub_eq_zero.mp (by simpa only [map_sub] using hQc)).symm h.symm
  have hVect : (u - 1) • (b - a) = (v - 1) • (c - a) := by
    calc
      (u - 1) • (b - a) = (e - c) - (b - a) := by rw [sub_smul, one_smul, hu]
      _ = (e - b) - (c - a) := by abel
      _ = (v - 1) • (c - a) := by rw [sub_smul, one_smul, hv]
  have hu1 : u = 1 := by
    have h := congrArg Q hVect
    rw [map_smul, map_smul, hQc, smul_zero] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hQb)
  have hDiag : e - a = (b - a) + (c - a) := by
    rw [hu1, one_smul] at hu
    calc
      e - a = (e - c) + (c - a) := by abel
      _ = _ := by rw [hu]
  obtain ⟨t, _, ht⟩ := repeat_on_opposite_pair (c := b) (e := c) ha he hae
    (fun x hx => by have := hCover x hx; grind) hNoTriple (hRepeat ha he hae)
  have hOtherDiag : c - b = (c - a) - (b - a) := by abel
  rw [hDiag, hOtherDiag] at ht
  have ht1 : t = 1 := by
    have h := congrArg P ht
    rw [map_sub, map_smul, map_add, hPb, sub_zero, zero_add] at h
    apply smul_left_injective ℝ hPc
    simpa only [one_smul] using h.symm
  have htNeg : t = -1 := by
    have h := congrArg Q ht
    rw [map_sub, map_smul, map_add, hQc, zero_sub, add_zero] at h
    apply smul_left_injective ℝ hQb
    simpa only [neg_one_smul] using h.symm
  linarith

/-- A unique projected secant direction gives a unique spatial secant by choosing
the lowest lift above a and the highest lift above b. -/
theorem exists_uniqueSecantDirection_lift_of_unique_projection
    {S : Finset V} {d : V} (hd : d ≠ 0)
    {a b : V ⧸ Submodule.span ℝ {d}}
    (ha : a ∈ S.image (directionProjection d))
    (hb : b ∈ S.image (directionProjection d)) (hab : a ≠ b)
    (hUnique : UniqueSecantDirection (S.image (directionProjection d)) a b) :
    ∃ p ∈ S, ∃ q ∈ S, directionProjection d p = a ∧ directionProjection d q = b ∧
      p ≠ q ∧ UniqueSecantDirection S p q := by
  let P := directionProjection d
  obtain ⟨height, hHeight⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  let fiber (x : V ⧸ Submodule.span ℝ {d}) := S.filter fun y => P y = x
  have hMem (x : V ⧸ Submodule.span ℝ {d}) (y : V) :
      y ∈ fiber x ↔ y ∈ S ∧ P y = x := Finset.mem_filter
  have hNonempty {x : V ⧸ Submodule.span ℝ {d}} (hx : x ∈ S.image P) :
      (fiber x).Nonempty := by
    obtain ⟨y, hy, hPy⟩ := Finset.mem_image.mp hx
    exact ⟨y, (hMem x y).mpr ⟨hy, hPy⟩⟩
  obtain ⟨p, hp, hpMin⟩ := Finset.exists_min_image (fiber a) height (hNonempty ha)
  obtain ⟨q, hq, hqMax⟩ := Finset.exists_max_image (fiber b) height (hNonempty hb)
  obtain ⟨hpS, hPa⟩ := (hMem a p).mp hp
  obtain ⟨hqS, hQb⟩ := (hMem b q).mp hq
  have hpq : p ≠ q := fun h => hab (hPa.symm.trans ((congrArg P h).trans hQb))
  have hFiberInjective {x y : V} (hP : P x = P y) (hh : height x = height y) : x = y := by
    obtain ⟨t, ht⟩ := directionProjection_eq_iff.mp hP
    have he := congrArg height ht
    rw [map_sub, hh, sub_self, map_smul, hHeight, smul_eq_mul, mul_one] at he
    rw [← he, zero_smul] at ht
    exact (sub_eq_zero.mp ht).symm
  have hAligned {r s : V} (hr : r ∈ S) (hs : s ∈ S) {t : ℝ}
      (hrP : P r = a) (hsP : P s = b) (h : s - r = t • (q - p)) : r = p ∧ s = q := by
    have hProj := congrArg P h
    rw [map_sub, map_smul, map_sub, hrP, hsP, hPa, hQb] at hProj
    have ht : t = 1 := by
      apply smul_left_injective ℝ (sub_ne_zero.mpr hab.symm)
      simpa only [one_smul] using hProj.symm
    rw [ht, one_smul] at h
    have hDiff := congrArg height h
    rw [map_sub, map_sub] at hDiff
    have hrMin := hpMin r ((hMem a r).mpr ⟨hr, hrP⟩)
    have hsMax := hqMax s ((hMem b s).mpr ⟨hs, hsP⟩)
    exact ⟨hFiberInjective (hrP.trans hPa.symm) (by linarith),
      hFiberInjective (hsP.trans hQb.symm) (by linarith)⟩
  refine ⟨p, hpS, q, hqS, hPa, hQb, hpq, ?_⟩
  intro r hr s hs t ht h
  have hProj := congrArg P h
  rw [map_sub, map_smul, map_sub, hPa, hQb] at hProj
  have hPair := hUnique (P r) (Finset.mem_image_of_mem P hr)
    (P s) (Finset.mem_image_of_mem P hs) t ht hProj
  rcases hPair with ⟨hrP, hsP⟩ | ⟨hsP, hrP⟩
  · obtain ⟨hrp, hsq⟩ := hAligned hr hs hrP.symm hsP.symm h
    exact Or.inl ⟨hrp.symm, hsq.symm⟩
  · have hRev : r - s = (-t) • (q - p) := by rw [neg_smul, ← h, neg_sub]
    obtain ⟨hsp, hrq⟩ := hAligned hs hr hsP.symm hrP.symm hRev
    exact Or.inr ⟨hsp.symm, hrq.symm⟩

/-- Even cardinality and even line occupancies rule out four noncollinear
quotient points in every nonzero direction. -/
theorem projection_card_ne_four_of_lineAllEven
    {S : Finset V} (hEven : Even S.card) (hLines : LineAllEven S)
    {d : V} (hd : d ≠ 0)
    (hNoncollinear : ¬ Collinear ℝ (↑(S.image (directionProjection d)) :
      Set (V ⧸ Submodule.span ℝ {d}))) :
    (S.image (directionProjection d)).card ≠ 4 := by
  intro hCard
  obtain ⟨a, ha, b, hb, hab, hUnique⟩ :=
    exists_uniqueSecantDirection_of_card_four hCard hNoncollinear
  obtain ⟨p, hp, q, hq, _, _, hpq, hLift⟩ :=
    exists_uniqueSecantDirection_lift_of_unique_projection hd ha hb hab hUnique
  obtain ⟨r, hr, s, hs, hDifferent, t, ht, he⟩ :=
    another_secant_of_lineAllEven hEven hLines hp hq hpq
  exact hDifferent (hLift r hr s hs t ht he)

end Directions

/-- A secant direction of an affinely spanning ten-point line-all-even set
meets six or eight parallel lines. -/
theorem tenPoint_direction_occupancy_six_or_eight {S : Finset LiftedPoint}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) {d p q : LiftedPoint} (hd : d ≠ 0)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hSecant : ∃ t : ℝ, q - p = t • d) :
    let n := (S.image (directionProjection d)).card
    n = 6 ∨ n = 8 := by
  let I := S.image (directionProjection d)
  change I.card = 6 ∨ I.card = 8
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
      (Submodule.mkQ_surjective (Submodule.span ℝ {d})) hSpan
  have hNoncollinear : ¬ Collinear ℝ (I : Set (LiftedPoint ⧸ Submodule.span ℝ {d})) := by
    intro hc
    have hLow := hc.finrank_le_one
    rw [← direction_affineSpan, hImageSpan, AffineSubspace.direction_top,
      finrank_top, hRank] at hLow
    omega
  have hEven : Even S.card := by rw [hCard]; exact ⟨5, rfl⟩
  exact (tenPoint_direction_occupancy hCard hSpan hLines hd hp hq hpq hSecant).resolve_left
    (projection_card_ne_four_of_lineAllEven hEven hLines hd hNoncollinear)

end LineAllEven42059

#check LineAllEven42059.UniqueSecantDirection
#check LineAllEven42059.exists_uniqueSecantDirection_of_card_four
#check LineAllEven42059.exists_uniqueSecantDirection_lift_of_unique_projection
#check LineAllEven42059.projection_card_ne_four_of_lineAllEven
#check LineAllEven42059.tenPoint_direction_occupancy_six_or_eight
#print axioms LineAllEven42059.exists_uniqueSecantDirection_of_card_four
#print axioms LineAllEven42059.exists_uniqueSecantDirection_lift_of_unique_projection
#print axioms LineAllEven42059.projection_card_ne_four_of_lineAllEven
#print axioms LineAllEven42059.tenPoint_direction_occupancy_six_or_eight
