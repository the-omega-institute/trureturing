/- GID: D5/S3/Geometry/Gluing/WallParityMatching
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/WallParityMatching
   mirror-E: none(waiver:universal-finite-incidence-proof)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: none
   digest: Face parity and saturated face quotas identify shared-wall matchings. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Lean.Elab.Tactic.Omega

/-! # Matching saturation for triangular face incidence -/

set_option autoImplicit false

namespace D5.S3.Geometry.Gluing.WallParityMatching

open Finset
open scoped BigOperators

variable {Cell Wall : Type*} [Fintype Cell] [DecidableEq Cell]

/-- Walls are distinct faces. Each has one incident cell on the boundary or two when shared. -/
structure Incidence (Cell Wall : Type*) [DecidableEq Cell] [Fintype Wall] where
  cells : Wall → Finset Cell
  wall_degree : ∀ w, (cells w).card = 1 ∨ (cells w).card = 2
  cell_degree : ∀ c, (univ.filter fun w => c ∈ cells w).card ≤ 3

variable [Fintype Wall]

/-- A marking of the distinct faces, with one cap indexed by each cell. -/
abbrev Marking (Cell Wall : Type*) := Finset Wall × Finset Cell

/-- Number of marked walls incident to the cell. -/
def degree (I : Incidence Cell Wall) (walls : Finset Wall) (c : Cell) : ℕ :=
  (walls.filter fun w => c ∈ I.cells w).card

/-- The cap bit equals the parity of the number of marked incident walls. -/
def Even (I : Incidence Cell Wall) (m : Marking Cell Wall) : Prop :=
  ∀ c, c ∈ m.2 ↔ degree I m.1 c % 2 = 1

/-- Hit cells of a wall set, regardless of multiplicity. -/
def covered (I : Incidence Cell Wall) (walls : Finset Wall) : Finset Cell :=
  univ.filter fun c => 0 < degree I walls c

/-- A matching on the cell dual multigraph, using the wall identities as edge identities. -/
def SharedMatching (I : Incidence Cell Wall) (walls : Finset Wall) : Prop :=
  (∀ w ∈ walls, (I.cells w).card = 2) ∧ ∀ c, degree I walls c ≤ 1

omit [Fintype Cell] in
private theorem degree_le_three (I : Incidence Cell Wall) (walls : Finset Wall) (c : Cell) :
    degree I walls c ≤ 3 :=
  (card_le_card (filter_subset_filter _ (subset_univ walls))).trans (I.cell_degree c)

private theorem sum_degrees (I : Incidence Cell Wall) (walls : Finset Wall) :
    ∑ c, degree I walls c = ∑ w ∈ walls, (I.cells w).card := by
  calc
    _ = ∑ c : Cell, ∑ w ∈ walls, if c ∈ I.cells w then 1 else 0 := by
      apply sum_congr rfl
      intro c _
      rw [degree, card_eq_sum_ones, sum_filter]
    _ = ∑ w ∈ walls, ∑ c : Cell, if c ∈ I.cells w then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [← sum_filter]
      simp

/-- The deficit is the number of marked exposed walls plus twice the number of cells with
at least two marked walls. A shared wall is counted once in the face marking. -/
theorem parity_defect (I : Incidence Cell Wall) (m : Marking Cell Wall) (h : Even I m) :
    2 * m.1.card = m.2.card + (m.1.filter fun w => (I.cells w).card = 1).card +
      2 * (univ.filter fun c => 2 ≤ degree I m.1 c).card := by
  have hw : (∑ w ∈ m.1, (I.cells w).card) +
      (m.1.filter fun w => (I.cells w).card = 1).card = 2 * m.1.card := by
    calc
      _ = ∑ w ∈ m.1, ((I.cells w).card + if (I.cells w).card = 1 then 1 else 0) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ = ∑ _w ∈ m.1, 2 := by
        apply sum_congr rfl
        intro w _
        rcases I.wall_degree w with hw | hw <;> simp [hw]
      _ = _ := by simp [mul_comm]
  have hc : (∑ c, degree I m.1 c) =
      m.2.card + 2 * (univ.filter fun c => 2 ≤ degree I m.1 c).card := by
    calc
      _ = ∑ c : Cell, ((if c ∈ m.2 then 1 else 0) +
          2 * (if 2 ≤ degree I m.1 c then 1 else 0)) := by
        apply sum_congr rfl
        intro c _
        have hb := degree_le_three I m.1 c
        have hparity := h c
        split <;> split <;> simp_all <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter]
        simp
  rw [← sum_degrees, hc] at hw
  omega

private theorem even_covered (I : Incidence Cell Wall) (walls : Finset Wall)
    (hs : ∀ c, degree I walls c ≤ 1) : Even I (walls, covered I walls) := by
  intro c
  have hc := hs c
  simp only [covered, mem_filter, mem_univ, true_and]
  omega

/-- Saturation identifies exactly the shared-wall matchings and fixes every cap bit. -/
theorem even_saturated_iff (I : Incidence Cell Wall) (m : Marking Cell Wall) :
    (Even I m ∧ 2 * m.1.card = m.2.card) ↔
      SharedMatching I m.1 ∧ m.2 = covered I m.1 := by
  constructor
  · rintro ⟨he, hsat⟩
    have hd := parity_defect I m he
    have hwall : (m.1.filter fun w => (I.cells w).card = 1) = ∅ :=
      card_eq_zero.mp (by omega)
    have hcell : (univ.filter fun c => 2 ≤ degree I m.1 c) = ∅ :=
      card_eq_zero.mp (by omega)
    have hc (c : Cell) : degree I m.1 c ≤ 1 := by
      by_contra! hn
      have hm : c ∈ (univ.filter fun c => 2 ≤ degree I m.1 c) :=
        mem_filter.mpr ⟨mem_univ _, hn⟩
      simp [hcell] at hm
    refine ⟨⟨?_, hc⟩, ?_⟩
    · intro w hw
      rcases I.wall_degree w with h | h
      · have hm : w ∈ (m.1.filter fun w => (I.cells w).card = 1) :=
          mem_filter.mpr ⟨hw, h⟩
        simp [hwall] at hm
      · exact h
    · ext c
      exact (he c).trans ((even_covered I m.1 hc c).symm)
  · rintro ⟨⟨hw, hc⟩, hcap⟩
    have he : Even I m := by
      intro c
      rw [hcap]
      exact even_covered I m.1 hc c
    refine ⟨he, ?_⟩
    have hw0 : (m.1.filter fun w => (I.cells w).card = 1) = ∅ :=
      filter_eq_empty_iff.mpr (fun w hm => by simp [hw w hm])
    have hc0 : (univ.filter fun c => 2 ≤ degree I m.1 c) = ∅ :=
      filter_eq_empty_iff.mpr (fun c _ hbad => by have := hc c; omega)
    simpa [hw0, hc0] using parity_defect I m he

variable {WallType CapType : Type*} [DecidableEq WallType] [DecidableEq CapType]

/-- Equal wall and cap multiplicities by type. The reference marking need not be even. -/
def SameQuotas (wallType : Wall → WallType) (capType : Cell → CapType)
    (m reference : Marking Cell Wall) : Prop :=
  (∀ t, (m.1.filter fun w => wallType w = t).card =
    (reference.1.filter fun w => wallType w = t).card) ∧
  (∀ t, (m.2.filter fun c => capType c = t).card =
    (reference.2.filter fun c => capType c = t).card)

private theorem card_eq_of_same_fibers {A B : Type*} [DecidableEq B]
    (f : A → B) (s t : Finset A)
    (h : ∀ b, (s.filter fun a => f a = b).card = (t.filter fun a => f a = b).card) :
    s.card = t.card := by
  let targets := s.image f ∪ t.image f
  have partition (u : Finset A) (hu : u.image f ⊆ targets) :
      (∑ b ∈ targets, (u.filter fun a => f a = b).card) = u.card := by
    simp only [card_eq_sum_ones]
    exact sum_fiberwise_of_maps_to (fun a ha => hu (mem_image_of_mem f ha)) _
  rw [← partition s (subset_union_left), ← partition t (subset_union_right)]
  exact sum_congr rfl (fun b _ => h b)

/-- At the quotas of a saturated reference, a parity marking is exactly a matching with
the same quotas, with the caps recovered from its covered cells. -/
def quotaMatchingEquiv (I : Incidence Cell Wall) (wallType : Wall → WallType)
    (capType : Cell → CapType) (reference : Marking Cell Wall)
    (hsat : 2 * reference.1.card = reference.2.card) :
    {m : Marking Cell Wall // Even I m ∧ SameQuotas wallType capType m reference} ≃
    {walls : Finset Wall // SharedMatching I walls ∧
      SameQuotas wallType capType (walls, covered I walls) reference} where
  toFun m := by
    have he := m.property.1
    have hq := m.property.2
    have hw := card_eq_of_same_fibers wallType m.val.1 reference.1 hq.1
    have hc := card_eq_of_same_fibers capType m.val.2 reference.2 hq.2
    have hs := (even_saturated_iff I m.val).mp ⟨he, by omega⟩
    exact ⟨m.val.1, hs.1, by simpa only [Prod.mk.eta, ← hs.2] using hq⟩
  invFun walls :=
    ⟨(walls.val, covered I walls.val), even_covered I walls.val walls.property.1.2,
      walls.property.2⟩
  left_inv m := by
    apply Subtype.ext
    change (m.val.1, covered I m.val.1) = m.val
    refine Prod.ext rfl ?_
    have hw := card_eq_of_same_fibers wallType m.val.1 reference.1 m.property.2.1
    have hc := card_eq_of_same_fibers capType m.val.2 reference.2 m.property.2.2
    exact ((even_saturated_iff I m.val).mp ⟨m.property.1, by omega⟩).2.symm
  right_inv _ := rfl

section Area

variable [Fintype WallType] [Fintype CapType] {M : Type*} [AddCommMonoid M] [Module ℚ M]

/-- Add the area of each marked wall or cap once, according to its face type. -/
def markedArea (wallType : Wall → WallType) (capType : Cell → CapType)
    (area : WallType ⊕ CapType → M) (m : Marking Cell Wall) : M :=
  (∑ w ∈ m.1, area (.inl (wallType w))) + ∑ c ∈ m.2, area (.inr (capType c))

private def quotaCount (wallType : Wall → WallType) (capType : Cell → CapType)
    (m : Marking Cell Wall) : WallType ⊕ CapType → ℚ
  | .inl t => (m.1.filter fun w => wallType w = t).card
  | .inr t => (m.2.filter fun c => capType c = t).card

private theorem sum_by_type {A B : Type*} [Fintype B] [DecidableEq B]
    (f : A → B) (s : Finset A) (area : B → M) :
    (∑ x ∈ s, area (f x)) =
      ∑ t : B, ((s.filter fun x => f x = t).card : ℚ) • area t := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (fun a _ => mem_univ (f a))]
  apply sum_congr rfl
  intro t _
  rw [Nat.cast_smul_eq_nsmul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

omit [Fintype Cell] [DecidableEq Cell] [Fintype Wall] in
private theorem markedArea_eq_sum (wallType : Wall → WallType) (capType : Cell → CapType)
    (area : WallType ⊕ CapType → M) (m : Marking Cell Wall) :
    markedArea wallType capType area m = ∑ t, quotaCount wallType capType m t • area t := by
  rw [markedArea, Fintype.sum_sum_type,
    sum_by_type wallType m.1 (fun t => area (.inl t)),
    sum_by_type capType m.2 (fun t => area (.inr t))]
  rfl

/-- Under rational linear independence of the type areas, the area equality query is
equivalent to simultaneous equality of all wall and cap quotas. -/
theorem area_eq_iff_sameQuotas (wallType : Wall → WallType) (capType : Cell → CapType)
    (area : WallType ⊕ CapType → M) (hind : LinearIndependent ℚ area)
    (m reference : Marking Cell Wall) :
    markedArea wallType capType area m = markedArea wallType capType area reference ↔
      SameQuotas wallType capType m reference := by
  rw [markedArea_eq_sum, markedArea_eq_sum]
  constructor
  · intro h
    have hq := Fintype.linearIndependent_iffₛ.mp hind _ _ h
    constructor
    · intro t
      exact Nat.cast_injective (hq (.inl t))
    · intro t
      exact Nat.cast_injective (hq (.inr t))
  · intro h
    apply sum_congr rfl
    intro t _
    cases t with
    | inl t => simp [quotaCount, h.1 t]
    | inr t => simp [quotaCount, h.2 t]

/-- An exact-area parity query with a saturated reference has the same witnesses as the
shared-wall matching problem with the reference quotas. -/
def areaMatchingEquiv (I : Incidence Cell Wall) (wallType : Wall → WallType)
    (capType : Cell → CapType) (area : WallType ⊕ CapType → M)
    (hind : LinearIndependent ℚ area) (reference : Marking Cell Wall)
    (hsat : 2 * reference.1.card = reference.2.card) :
    {m : Marking Cell Wall // Even I m ∧
      markedArea wallType capType area m = markedArea wallType capType area reference} ≃
    {walls : Finset Wall // SharedMatching I walls ∧
      SameQuotas wallType capType (walls, covered I walls) reference} :=
  (Equiv.subtypeEquivRight (fun m =>
    and_congr_right (fun _ => area_eq_iff_sameQuotas wallType capType area hind m reference))).trans
    (quotaMatchingEquiv I wallType capType reference hsat)

end Area

end D5.S3.Geometry.Gluing.WallParityMatching
