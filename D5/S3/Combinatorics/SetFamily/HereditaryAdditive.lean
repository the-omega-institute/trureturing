/- GID: D5/S3/Combinatorics/SetFamily/HereditaryAdditive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/HereditaryAdditive
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Positive finite hereditary partition counts are closed under finite sums that divide the ground-set size. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Additive closure for hereditary equal partitions

Finite Hall matching constructs new uniform partitions from nonnegative sums of available counts.
-/

namespace D5.S3.Combinatorics.SetFamily.HereditaryAdditive

open Finset
open scoped BigOperators

/-- The rows of an equivalence to a rectangle give disjoint, exhaustive parts
of the indicated size. The predicate requires each row to belong to the family. -/
def UniformPartition {X : Type*} [Fintype X] (H : Set (Set X)) (k : ℕ) : Prop :=
  ∃ e : X ≃ Fin k × Fin (Fintype.card X / k),
    ∀ j, {x | (e x).1 = j} ∈ H

/-- On a nonempty finite ground set, feasible equal-part counts in a hereditary
family are closed under finite nonnegative sums whose value divides the ground-set size. -/
theorem uniformPartition_of_sum {X ι : Type*} [Fintype X] [Fintype ι]
    (hX : 0 < Fintype.card X) {H : Set (Set X)}
    (hH : ∀ ⦃A B : Set X⦄, A ⊆ B → B ∈ H → A ∈ H)
    (a u : ι → ℕ) (ha : ∀ i, UniformPartition H (a i))
    {k : ℕ} (hk : k ∣ Fintype.card X) (hsum : (∑ i, u i * a i) = k) :
    UniformPartition H k := by
  classical
  choose old hold using ha
  let n := Fintype.card X
  let t := n / k
  have hkt : k * t = n := Nat.mul_div_cancel' hk
  have hblock (i : ι) : a i * (n / a i) = n := by
    simpa [n, Fintype.card_prod] using (Fintype.card_congr (old i)).symm

  -- A part remembers its source partition, old block, and copy number.
  let Part := Σ i : ι, Fin (a i) × Fin (u i)
  let Slot := Part × Fin t
  let allowed (x : X) : Finset Slot :=
    univ.filter fun z => (old z.1.1 x).1 = z.1.2.1

  have hparts : Fintype.card Part = k := by
    simpa [Part, Fintype.card_sigma, Fintype.card_prod, Nat.mul_comm] using hsum
  have hslots : Fintype.card Slot = n := by
    simpa [Slot, Fintype.card_prod, hparts] using hkt

  have hallBound (S : Finset X) : S.card ≤ (S.biUnion allowed).card := by
    let seen (i : ι) : Finset (Fin (a i)) := S.image fun x => (old i x).1
    have hneighborhood :
        S.biUnion allowed =
          (univ.sigma fun i => seen i ×ˢ (univ : Finset (Fin (u i)))) ×ˢ
            (univ : Finset (Fin t)) := by
      ext z
      rcases z with ⟨⟨i, j, copy⟩, place⟩
      rw [mem_product, mem_sigma, mem_product]
      simp [allowed, seen]

    have hseen (i : ι) : S.card ≤ (seen i).card * (n / a i) := by
      let f : S → ↥(seen i) × Fin (n / a i) := fun x =>
        (⟨(old i x).1, mem_image_of_mem _ x.property⟩, (old i x).2)
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        apply (old i).injective
        exact congrArg (fun z => (z.1.val, z.2)) hxy
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

    let M := (∑ i, (seen i).card * u i)
    have hweight : S.card * k ≤ M * n := by
      calc
        S.card * k = ∑ i, S.card * (u i * a i) := by rw [← hsum, Finset.mul_sum]
        _ ≤ ∑ i, ((seen i).card * u i) * n := by
          apply Finset.sum_le_sum
          intro i _
          calc
            S.card * (u i * a i) ≤ ((seen i).card * (n / a i)) * (u i * a i) :=
              Nat.mul_le_mul_right _ (hseen i)
            _ = ((seen i).card * u i) * (a i * (n / a i)) := by ac_rfl
            _ = ((seen i).card * u i) * n := by rw [hblock i]
        _ = M * n := by rw [Finset.sum_mul]
    have hscaled : S.card * n ≤ (M * t) * n := by
      calc
        S.card * n = (S.card * k) * t := by rw [Nat.mul_assoc, hkt]
        _ ≤ (M * n) * t := Nat.mul_le_mul_right t hweight
        _ = (M * t) * n := by ac_rfl
    rw [hneighborhood, card_product, card_sigma]
    simp only [card_product, card_univ, Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_right hscaled hX

  obtain ⟨f, hf, hallowed⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hallBound
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hslots.symm⟩
  let labels := Fintype.equivFinOfCardEq hparts
  let e : X ≃ Fin k × Fin t :=
    (Equiv.ofBijective f hbij).trans (Equiv.prodCongr labels (Equiv.refl _))
  refine ⟨e, fun j => hH (B := {x | (old (labels.symm j).1 x).1 = (labels.symm j).2.1})
    ?_ (hold _ _)⟩
  intro x hx
  have hlabel : labels (f x).1 = j := hx
  have hpart : (f x).1 = labels.symm j := (Equiv.eq_symm_apply labels).mpr hlabel
  have hsource : (old (f x).1.1 x).1 = (f x).1.2.1 :=
    (Finset.mem_filter.mp (hallowed x)).2
  change (old (labels.symm j).1 x).1 = (labels.symm j).2.1
  exact (congrArg (fun part : Part => (old part.1 x).1 = part.2.1) hpart).mp hsource

end D5.S3.Combinatorics.SetFamily.HereditaryAdditive
