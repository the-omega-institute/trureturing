/- GID: D5/S3/Geometry/LineAllEvenTenPoint/EightPointProjection
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Eight Point Projection). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantExclusion
import D5.S3.Geometry.LineAllEvenTenPoint.SpatialLiftDeficit
import Mathlib.Data.Finset.Powerset

/-!
The marked eight-point projection for the ten-point case of
Kalmanovich and Nivasch, arXiv:2612.11566v1, Problem 5.1.
-/

namespace LineAllEven42059

open scoped Classical BigOperators
open Sweep.RealSweep (QuotientPlane lineAllEven_quotient_card_ne_six)

noncomputable section

/-- The part of a finite configuration over a given image point. -/
def projectionFiber {α β : Type*} (S : Finset α) (f : α → β) (x : β) : Finset α :=
  S.filter fun a => f a = x

private theorem fiber_card_pos {α β : Type*} {S : Finset α} {f : α → β}
    {x : β} (hx : x ∈ S.image f) : 0 < (projectionFiber S f x).card := by
  obtain ⟨a, ha, hf⟩ := Finset.mem_image.mp hx
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hf⟩⟩

/-- The two possible fiber profiles at deficit two, with their exact pair counts. -/
theorem projectionFiber_profiles {α β : Type*} {S : Finset α} (f : α → β)
    (hDeficit : S.card = (S.image f).card + 2) :
    let I := S.image f
    let n := fun x => (projectionFiber S f x).card
    let pairs := ∑ x ∈ I, (n x).choose 2
    (∃ m ∈ I, n m = 3 ∧ (∀ x ∈ I, x ≠ m → n x = 1) ∧ pairs = 3) ∨
      ((I.filter fun x => n x = 2).card = 2 ∧
        (∀ x ∈ I, n x = 1 ∨ n x = 2) ∧ pairs = 2) := by
  let I := S.image f
  let n := fun x => (projectionFiber S f x).card
  let excess := fun x => n x - 1
  have hPos : ∀ x ∈ I, 0 < n x := fun _ hx => fiber_card_pos hx
  have hExcess : ∑ x ∈ I, excess x = 2 := by
    change ∑ x ∈ I, (n x - 1) = 2
    rw [Finset.sum_tsub_distrib I (fun x hx => hPos x hx),
      ← Finset.card_eq_sum_ones I]
    have hs : S.card = ∑ x ∈ I, n x := Finset.card_eq_sum_card_image f S
    change S.card = I.card + 2 at hDeficit
    rw [← hs, hDeficit, Nat.add_sub_cancel_left]
  have hBound (x : β) (hx : x ∈ I) : excess x ≤ 2 := by
    rw [← hExcess]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  change (∃ m ∈ I, n m = 3 ∧ (∀ x ∈ I, x ≠ m → n x = 1) ∧
    (∑ x ∈ I, (n x).choose 2) = 3) ∨
    ((I.filter fun x => n x = 2).card = 2 ∧ (∀ x ∈ I, n x = 1 ∨ n x = 2) ∧
      (∑ x ∈ I, (n x).choose 2) = 2)
  by_cases h : ∃ m ∈ I, n m = 3
  · obtain ⟨m, hm, hThree⟩ := h
    have hRest : ∀ x ∈ I, x ≠ m → n x = 1 := by
      intro x hx hxm
      have hmExcess : excess m = 2 := by simp [excess, hThree]
      have hSum := I.sum_erase_add excess hm
      rw [hExcess, hmExcess] at hSum
      have hLe : excess x ≤ ∑ y ∈ I.erase m, excess y :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hxm, hx⟩)
      have hPositive := hPos x hx
      have hZero : ∑ y ∈ I.erase m, excess y = 0 := by omega
      rw [hZero] at hLe
      change n x - 1 ≤ 0 at hLe
      omega
    left
    refine ⟨m, hm, hThree, hRest, ?_⟩
    rw [Finset.sum_eq_single_of_mem m hm (fun x hx hxm => by rw [hRest x hx hxm]; decide),
      hThree]
    decide
  · right
    have hSmall (x : β) (hx : x ∈ I) : n x = 1 ∨ n x = 2 := by
      have hn := hPos x hx
      have hb := hBound x hx
      change n x - 1 ≤ 2 at hb
      have hne : n x ≠ 3 := fun he => h ⟨x, hx, he⟩
      omega
    refine ⟨?_, hSmall, ?_⟩
    · have he : (∑ x ∈ I, excess x) = ∑ x ∈ I, if n x = 2 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rcases hSmall x hx with he | he <;> simp [excess, he]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at he
      exact he.symm.trans hExcess
    · calc
        (∑ x ∈ I, (n x).choose 2) = ∑ x ∈ I, excess x := by
          apply Finset.sum_congr rfl
          intro x hx
          rcases hSmall x hx with he | he <;> rw [show excess x = n x - 1 from rfl, he] <;> decide
        _ = 2 := hExcess

section Directions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem direction_of_pair [DecidableEq V] (p q : V) :
    vectorSpan ℝ (↑({p, q} : Finset V) : Set V) = Submodule.span ℝ {q - p} := by
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact vectorSpan_pair_rev ℝ p q

private theorem span_eq_iff_projection_eq {d p q : V} (hpq : p ≠ q) :
    Submodule.span ℝ {q - p} = Submodule.span ℝ {d} ↔
      directionProjection d p = directionProjection d q := by
  rw [directionProjection_eq_iff]
  constructor
  · intro h
    have hm : q - p ∈ Submodule.span ℝ {d} := h ▸ Submodule.subset_span (by simp)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨t, ht.symm⟩
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro he
      exact hpq (sub_eq_zero.mp (by simpa [he] using ht)).symm
    rw [ht]
    exact Submodule.span_singleton_group_smul_eq ℝ (Units.mk0 t ht0) d

/-- Every unordered pair in the given direction lies in one occupied
projection fiber, and pairs from distinct fibers are disjoint. -/
theorem card_direction_pairs (S : Finset V) (d : V) :
    ((S.powersetCard 2).filter fun A : Finset V =>
        vectorSpan ℝ (A : Set V) = Submodule.span ℝ {d}).card =
      ∑ x ∈ S.image (directionProjection d), (projectionFiber S (directionProjection d) x).card.choose 2 := by
  let f := directionProjection d
  let I := S.image f
  let pairs := fun x => (projectionFiber S f x).powersetCard 2
  have hUnion : (S.powersetCard 2).filter (fun A : Finset V =>
      vectorSpan ℝ (A : Set V) = Submodule.span ℝ {d}) = I.biUnion pairs := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, pairs]
    constructor
    · rintro ⟨⟨hSub, hCard⟩, hD⟩
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hCard
      have hp : p ∈ S := hSub (by simp)
      have hq : q ∈ S := hSub (by simp)
      have hTie := (span_eq_iff_projection_eq hpq).mp ((direction_of_pair p q).symm.trans hD)
      refine ⟨f p, Finset.mem_image_of_mem f hp, ?_, hCard⟩
      simpa [Finset.insert_subset_iff, projectionFiber, hp, hq] using hTie.symm
    · rintro ⟨x, _, hSub, hCard⟩
      refine ⟨⟨hSub.trans (Finset.filter_subset _ _), hCard⟩, ?_⟩
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hCard
      have hp := (Finset.mem_filter.mp (hSub (Finset.mem_insert_self p {q}))).2
      have hq := (Finset.mem_filter.mp (hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))).2
      rw [direction_of_pair]
      exact (span_eq_iff_projection_eq hpq).mpr (hp.trans hq.symm)
  rw [hUnion, Finset.card_biUnion]
  · simp [pairs, I, f, Finset.card_powersetCard]
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro A hAx hAy
    obtain ⟨hx, hc⟩ := Finset.mem_powersetCard.mp hAx
    have hy := (Finset.mem_powersetCard.mp hAy).1
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hc]; decide)
    exact hxy ((Finset.mem_filter.mp (hx ha)).2.symm.trans (Finset.mem_filter.mp (hy ha)).2)

end Directions

/-- Every actual secant direction has eight occupied projection fibers. -/
theorem tenPoint_secant_occupancy_eight {S : Finset LiftedPoint}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) {d p q : LiftedPoint} (hd : d ≠ 0)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hTie : directionProjection d p = directionProjection d q) :
    (S.image (directionProjection d)).card = 8 :=
  (tenPoint_direction_occupancy_six_or_eight hCard hSpan hLines hd hp hq hpq
    (directionProjection_eq_iff.mp hTie)).resolve_left
      (lineAllEven_quotient_card_ne_six hd hCard hSpan hLines)

/-- The 45 unordered pairs force a direction with one triple fiber and
seven singleton fibers. -/
theorem tenPoint_exists_triple_projection {S : Finset LiftedPoint}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) :
    ∃ (d : LiftedPoint) (m : QuotientPlane d), d ≠ 0 ∧
      (S.image (directionProjection d)).card = 8 ∧
      m ∈ S.image (directionProjection d) ∧
      (projectionFiber S (directionProjection d) m).card = 3 ∧
      ∀ x ∈ S.image (directionProjection d), x ≠ m →
        (projectionFiber S (directionProjection d) x).card = 1 := by
  by_contra hNoTriple
  let pairs := S.powersetCard 2
  let dir := fun A : Finset LiftedPoint => vectorSpan ℝ (A : Set LiftedPoint)
  have hTwo : ∀ D ∈ pairs.image dir, (pairs.filter fun A => dir A = D).card = 2 := by
    intro D hD
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hSub, hSize⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hSize
    let d := q - p
    have hd : d ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hTie : directionProjection d p = directionProjection d q :=
      directionProjection_eq_iff.mpr ⟨1, (one_smul ℝ d).symm⟩
    have hEight := tenPoint_secant_occupancy_eight hCard hSpan hLines hd
      (hSub (by simp)) (hSub (by simp)) hpq hTie
    have hDeficit : S.card = (S.image (directionProjection d)).card + 2 := by omega
    have hProfile := projectionFiber_profiles (directionProjection d) hDeficit
    have hDir : dir {p, q} = Submodule.span ℝ {d} := direction_of_pair p q
    simp only [hDir]
    change ((S.powersetCard 2).filter fun A : Finset LiftedPoint =>
      vectorSpan ℝ (A : Set LiftedPoint) = Submodule.span ℝ {d}).card = 2
    rw [card_direction_pairs S d]
    rcases hProfile with ⟨m, hm, hThree, hRest, _⟩ | ⟨_, _, hCount⟩
    · exact (hNoTriple ⟨d, m, hd, hEight, hm, hThree, hRest⟩).elim
    · exact hCount
  have hSum := Finset.card_eq_sum_card_image dir pairs
  have h45 : pairs.card = 45 := by
    change (S.powersetCard 2).card = 45
    rw [Finset.card_powersetCard, hCard]
    decide
  have hEven : pairs.card = (pairs.image dir).card * 2 := by
    exact hSum.trans (Finset.sum_const_nat hTwo)
  omega

end
end LineAllEven42059

#check LineAllEven42059.tenPoint_exists_triple_projection
#print axioms LineAllEven42059.projectionFiber_profiles
#print axioms LineAllEven42059.card_direction_pairs
#print axioms LineAllEven42059.tenPoint_secant_occupancy_eight
#print axioms LineAllEven42059.tenPoint_exists_triple_projection
