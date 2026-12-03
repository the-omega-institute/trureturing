/- GID: D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Right cosets and intersection sizes in double cosets. -/

import D5.S3.FiniteGroups.GeneralizedCayley.RegularityReduction
import D5.S3.FiniteGroups.GeneralizedCayley.PairedBlock

namespace D5.S3.FiniteGroups.GeneralizedCayley

open Set Function
open D5.S3.FiniteGroups.GeneralizedCayley.Selection (Stable Cell reverseCell)

variable {G : Type*} [Group G] {α : G ≃* G} (ha : Involutive α)
variable {H : Subgroup G} (hH : AlphaInvariant α H)

abbrev CosetIndex (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)

def cosetIndex (H : Subgroup G) (x : G) : CosetIndex H := Quotient.mk _ x

def Rows (H : Subgroup G) (D : Set G) := cosetIndex H '' D

def rowIndex (H : Subgroup G) (D : Set G) (a : D) : Rows H D :=
  ⟨cosetIndex H a.1, a.1, a.2, rfl⟩

lemma rowIndex_surj (H : Subgroup G) (D : Set G) : Surjective (rowIndex H D) := by
  rintro ⟨r, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

lemma cosetIndex_eq_iff (x y : G) : cosetIndex H y = cosetIndex H x ↔ y ∈ rightCoset H x := by
  rw [eq_comm, cosetIndex, cosetIndex, Quotient.eq, QuotientGroup.rightRel_apply]
  constructor
  · intro h
    exact ⟨y * x⁻¹, h, by simp⟩
  · rintro ⟨k, hk, rfl⟩
    simpa [mul_assoc] using hk

lemma coset_in_double {x y : G} (hy : y ∈ D H x) : rightCoset H y ⊆ D H x := by
  obtain ⟨p, hp, q, hq, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  rintro a ⟨k, hk, rfl⟩
  exact DoubleCoset.mem_doubleCoset.mpr ⟨k * p, H.mul_mem hk hp, q, hq, by simp [mul_assoc]⟩

lemma double_outside {x : G} (hx : x ∉ H) : D H x ⊆ (H : Set G)ᶜ := by
  intro y hy hyH
  obtain ⟨p, hp, q, hq, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  have this := H.mul_mem (H.mul_mem (H.inv_mem hp) hyH) (H.inv_mem hq)
  exact hx (by simpa [mul_assoc] using this)

include ha hH in
lemma iota_in_double {x y : G} (hy : y ∈ D H x) : iota α y ∈ D H (iota α x) := by
  rw [← iota_doubleCoset ha hH x]
  exact mem_image_of_mem _ hy

include ha hH in
lemma no_forbidden_in_paired {x : G} (hne : D H (iota α x) ≠ D H x) :
    Disjoint (D H x) (omega α) := by
  apply Set.disjoint_left.mpr
  intro y hy hyW
  have hy' := iota_in_double ha hH hy
  rw [omega_fixed ha hyW] at hy'
  exact hne ((DoubleCoset.doubleCoset_eq_of_mem hy').symm.trans
    (DoubleCoset.doubleCoset_eq_of_mem hy))

include ha hH in
lemma offdiag_cell_card (x r s : G) (hr : r ∈ D H x) (hs : s ∈ D H (iota α x))
    (hne : cosetIndex H r ≠ cosetIndex H s) :
    ((rightCoset H r ∩ iota α '' rightCoset H s) \ omega α).ncard =
      (rightCoset H x ∩ leftCoset H x).ncard := by
  have he : rightCoset H r ∩ iota α '' rightCoset H s =
      (rightCoset H r ∩ iota α '' rightCoset H s) \ omega α := by
    ext a
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    intro hW
    obtain ⟨hc, t, ht, het⟩ := h
    have ht' : t = a := by
      have he := congrArg (iota α) het
      simpa only [iota_involutive ha t, omega_fixed ha hW] using he
    subst t
    exact hne (((cosetIndex_eq_iff r a).2 hc).symm.trans ((cosetIndex_eq_iff s a).2 ht))
  rw [← he, iota_rightCoset hH s ha]
  have hs' := iota_in_double ha hH hs
  rw [iota_involutive ha x] at hs'
  exact (doubleCoset_cells x r (iota α s) hr hs').2

end D5.S3.FiniteGroups.GeneralizedCayley
