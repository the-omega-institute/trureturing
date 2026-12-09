/- GID: D5/S3/Geometry/LineAllEvenTenPoint/RepeatedSecants
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Repeated Secants). -/
import D5.S3.Geometry.LineAllEvenTenPoint.IsolatedMarkedTriple
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
Projection parity and repeated spatial secants for the ten-point endpoint of
Kalmanovich and Nivasch, arXiv:2612.11566v1, Problem 5.1.
-/

namespace LineAllEven42059

open scoped Classical

/-- If both a finite set and its image have even cardinality, every collision
has a second unordered collision pair, possibly in a different fiber. -/
theorem another_collision_of_even_card_image {α β : Type*} (f : α → β) (S : Finset α)
    (hS : Even S.card) (hImage : Even (S.image f).card)
    {p q : α} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) (hf : f p = f q) :
    ∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ f r = f s ∧ ¬ SameUnorderedPair p q r s := by
  by_contra hnone
  have hInjective : Set.InjOn f (↑(S.erase q) : Set α) := by
    intro r hr s hs hrs
    by_contra hne
    obtain ⟨hrq, hrS⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hr)
    obtain ⟨hsq, hsS⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hs)
    apply hnone
    refine ⟨r, hrS, s, hsS, hne, hrs, ?_⟩
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact hsq h.symm
    · exact hrq h.symm
  have hSameImage : (S.erase q).image f = S.image f := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset q S))
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxq : x = q
    · subst x
      exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpq, hp⟩, hf⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hx⟩, rfl⟩
  have hCard : (S.image f).card + 1 = S.card := by
    rw [← hSameImage, Finset.card_image_of_injOn hInjective, Finset.card_erase_add_one hq]
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hImage
  omega

section Projection

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Linear projection along the span of a direction vector. -/
def directionProjection (d : V) : V →ₗ[ℝ] V ⧸ Submodule.span ℝ {d} :=
  (Submodule.span ℝ {d}).mkQ

/-- Equal projected points are exactly the points on the same line parallel to
a nonzero d. The equality holds for d = 0 as well, when both fibers are singletons. -/
theorem directionProjection_eq_iff {d p q : V} :
    directionProjection d p = directionProjection d q ↔ ∃ t : ℝ, q - p = t • d := by
  rw [eq_comm, directionProjection, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, Submodule.mem_span_singleton]
  exact exists_congr (fun _ => eq_comm)

/-- The image size counts occupied cosets of each one-dimensional subspace,
equivalently the number of parallel affine lines meeting S. -/
def LineAllEven (S : Finset V) : Prop :=
  ∀ d : V, d ≠ 0 → Even (S.image (directionProjection d)).card

/-- Each secant direction of a line-all-even set of even size is realized by
another unordered pair of distinct points of the same set. -/
theorem another_secant_of_lineAllEven {S : Finset V}
    (hEven : Even S.card) (hLines : LineAllEven S)
    {p q : V} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    ∃ r ∈ S, ∃ s ∈ S, ¬ SameUnorderedPair p q r s ∧
      ∃ t : ℝ, t ≠ 0 ∧ s - r = t • (q - p) := by
  let d := q - p
  have hd : d ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hProj : directionProjection d p = directionProjection d q :=
    directionProjection_eq_iff.mpr ⟨1, (one_smul ℝ d).symm⟩
  obtain ⟨r, hr, s, hs, hrs, hProj', hDifferent⟩ :=
    another_collision_of_even_card_image (directionProjection d) S hEven
      (hLines d hd) hp hq hpq hProj
  obtain ⟨t, ht⟩ := directionProjection_eq_iff.mp hProj'
  refine ⟨r, hr, s, hs, hDifferent, t, ?_, ht⟩
  intro ht0
  rw [ht0, zero_smul] at ht
  exact hrs (sub_eq_zero.mp ht).symm

end Projection

/-- Spatial projection parity supplies the exact nonvertical secant premise
used by the midpoint and determinant-row lemmas. -/
theorem repeatedNonverticalSecants_of_lineAllEven {S : Finset LiftedPoint}
    (hEven : Even S.card) (hLines : LineAllEven S) :
    RepeatedNonverticalSecants (S : Set LiftedPoint) := by
  intro p hp q hq hpq
  exact another_secant_of_lineAllEven hEven hLines hp hq
    (fun h => hpq (congrArg Prod.fst h))

/-- A secant direction of an affinely spanning ten-point line-all-even set
meets four, six, or eight parallel lines. -/
theorem tenPoint_direction_occupancy {S : Finset LiftedPoint}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) {d p q : LiftedPoint} (hd : d ≠ 0)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hSecant : ∃ t : ℝ, q - p = t • d) :
    let n := (S.image (directionProjection d)).card
    n = 4 ∨ n = 6 ∨ n = 8 := by
  let I := S.image (directionProjection d)
  change I.card = 4 ∨ I.card = 6 ∨ I.card = 8
  have hRank : Module.finrank ℝ (LiftedPoint ⧸ Submodule.span ℝ {d}) = 2 := by
    have h := (Submodule.span ℝ {d}).finrank_quotient_add_finrank
    rw [finrank_span_singleton hd] at h
    change _ + 1 = Module.finrank ℝ ((ℝ × ℝ) × ℝ) at h
    simp only [Module.finrank_prod, Module.finrank_self] at h
    omega
  have hImageSpan : affineSpan ℝ (I : Set (LiftedPoint ⧸ Submodule.span ℝ {d})) = ⊤ := by
    rw [show (I : Set _) = directionProjection d '' (S : Set LiftedPoint) from
      Finset.coe_image]
    change affineSpan ℝ ((directionProjection d).toAffineMap '' (S : Set LiftedPoint)) = ⊤
    exact AffineMap.span_eq_top_of_surjective (directionProjection d).toAffineMap
      (Submodule.mkQ_surjective (Submodule.span ℝ {d})) hSpan
  have hLower : 2 < I.card := by
    by_contra! hSmall
    have hSmall' : (I : Set (LiftedPoint ⧸ Submodule.span ℝ {d})).encard ≤
        Module.finrank ℝ (LiftedPoint ⧸ Submodule.span ℝ {d}) := by
      rw [Set.encard_coe_eq_coe_finsetCard, hRank, ENat.natCast_le_natCast]
      exact hSmall
    apply affineSpan_image_ne_top_of_encard_le_finrank ℝ I.finite_toSet hSmall' id
    simpa using hImageSpan
  have hUpper : I.card < 10 := by
    have hLe : I.card ≤ S.card := Finset.card_image_le
    have hNe : I.card ≠ S.card := by
      intro heq
      exact hpq (Finset.injOn_of_card_image_eq heq hp hq (directionProjection_eq_iff.mpr hSecant))
    exact hCard ▸ lt_of_le_of_ne hLe hNe
  obtain ⟨k, hk⟩ := hLines d hd
  change I.card = k + k at hk
  omega

/-- A finite representation of the marked lift used in IsolatedMarkedTriple. -/
noncomputable def liftedFinset (q : Fin 8 → QuotientPoint) (M : Fin 8)
    (H : Finset ℝ) (z : Fin 8 → ℝ) : Finset LiftedPoint :=
  (H.image fun h => (q M, h)) ∪ ((Finset.univ.erase M).image fun i => (q i, z i))

@[simp]
theorem coe_liftedFinset (q : Fin 8 → QuotientPoint) (M : Fin 8)
    (H : Finset ℝ) (z : Fin 8 → ℝ) :
    (liftedFinset q M H z : Set LiftedPoint) = liftedConfiguration q M H z := by
  ext p
  change p ∈ liftedFinset q M H z ↔ ∃ i, p.1 = q i ∧ if i = M then p.2 ∈ H else p.2 = z i
  simp only [liftedFinset, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro (⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨M, rfl, by simpa using hh⟩
    · exact ⟨i, rfl, by simp [hi]⟩
  · rintro ⟨i, hi, hHeight⟩
    by_cases hMark : i = M
    · subst i
      exact Or.inl ⟨p.2, by simpa using hHeight, Prod.ext hi.symm rfl⟩
    · exact Or.inr ⟨i, hMark, Prod.ext hi.symm (by simpa [hMark, eq_comm] using hHeight)⟩

theorem card_liftedFinset {q : Fin 8 → QuotientPoint} {M : Fin 8}
    {H : Finset ℝ} {z : Fin 8 → ℝ} (hq : Function.Injective q) :
    (liftedFinset q M H z).card = H.card + 7 := by
  have hDisjoint : Disjoint (H.image fun h => (q M, h))
      ((Finset.univ.erase M).image fun i => (q i, z i)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hp'
    exact (Finset.mem_erase.mp hi).1 (hq (congrArg Prod.fst he))
  rw [liftedFinset, Finset.card_union_of_disjoint hDisjoint,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Finset.card_image_of_injective _ (fun _ _ h => hq (congrArg Prod.fst h)),
    Finset.card_erase_of_mem (Finset.mem_univ M), Finset.card_univ, Fintype.card_fin]

/-- With three marked heights, parity for the actual ten lifted points supplies
the pinned Repeat premise without any assumption on the singleton heights. -/
theorem repeatedNonverticalSecants_liftedConfiguration
    {q : Fin 8 → QuotientPoint} {M : Fin 8} {H : Finset ℝ} {z : Fin 8 → ℝ}
    (hq : Function.Injective q) (hCard : H.card = 3)
    (hLines : LineAllEven (liftedFinset q M H z)) :
    RepeatedNonverticalSecants (liftedConfiguration q M H z) := by
  have hEven : Even (liftedFinset q M H z).card := by
    rw [card_liftedFinset hq, hCard]
    exact ⟨5, rfl⟩
  simpa only [coe_liftedFinset] using repeatedNonverticalSecants_of_lineAllEven hEven hLines

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

theorem isolatedMarkedTriple_affineMidpoint_of_lineAllEven
    {q : Fin 8 → QuotientPoint} {M A B : Fin 8} {H : Finset ℝ} {z : Fin 8 → ℝ}
    (hq : Function.Injective q) (hCard : H.card = 3)
    (hMA : M ≠ A) (hMB : M ≠ B) (hAB : A ≠ B)
    (hCollinear : ∃ m : ℝ, q M = q A + m • (q B - q A))
    (hIsolated : IsolatedTripleDirection q M A B)
    (hLines : LineAllEven (liftedFinset q M H z)) :
    q M = midpoint ℝ (q A) (q B) :=
  isolatedMarkedTriple_affineMidpoint hq hCard hMA hMB hAB hCollinear hIsolated
    (repeatedNonverticalSecants_liftedConfiguration hq hCard hLines)

theorem isolatedMarkedTriple_row_of_lineAllEven
    {q : Fin 8 → QuotientPoint} {M A B : Fin 8} {H : Finset ℝ} {z : Fin 8 → ℝ}
    (hq : Function.Injective q) (hCard : H.card = 3)
    (hMA : M ≠ A) (hMB : M ≠ B) (hAB : A ≠ B)
    (hCollinear : ∃ m : ℝ, q M = q A + m • (q B - q A))
    (hIsolated : IsolatedTripleDirection q M A B)
    (hLines : LineAllEven (liftedFinset q M H z)) (anchor probe : Fin 8) :
    rowValue q anchor (midpointRow anchor M A B probe) = 0 :=
  isolatedMarkedTriple_row hq hCard hMA hMB hAB hCollinear hIsolated
    (repeatedNonverticalSecants_liftedConfiguration hq hCard hLines) anchor probe

end LineAllEven42059

#print axioms LineAllEven42059.another_collision_of_even_card_image
#print axioms LineAllEven42059.directionProjection_eq_iff
#print axioms LineAllEven42059.another_secant_of_lineAllEven
#print axioms LineAllEven42059.repeatedNonverticalSecants_of_lineAllEven
#print axioms LineAllEven42059.tenPoint_direction_occupancy
#print axioms LineAllEven42059.coe_liftedFinset
#print axioms LineAllEven42059.card_liftedFinset
#print axioms LineAllEven42059.repeatedNonverticalSecants_liftedConfiguration
#print axioms LineAllEven42059.isolatedMarkedTriple_affineMidpoint_of_lineAllEven
#print axioms LineAllEven42059.isolatedMarkedTriple_row_of_lineAllEven
