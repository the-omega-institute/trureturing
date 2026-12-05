/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone]
   utility: none
   digest: The Ehrhart numerator of a simplicial cone counts group elements by height. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.SimplexCone
import Mathlib.Data.Sym.NatCard
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Multiset.Bind

noncomputable section
open Finset PowerSeries
open scoped BigOperators PowerSeries
namespace D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

variable {d : ℕ}

private def WeakComposition (d m : ℕ) := {n : Vertices d → ℕ // ∑ i, n i = m}

private def multiplicitiesEquiv (d m : ℕ) : WeakComposition d m ≃ Sym (Vertices d) m where
  toFun n := ⟨univ.val.bind (fun i => Multiset.replicate (n.val i) i), by
    rw [Multiset.card_bind]
    change (∑ i, (Multiset.replicate (n.val i) i).card) = m
    simpa only [Multiset.card_replicate] using n.property⟩
  invFun s := ⟨fun i => s.val.count i, by
    rw [Multiset.sum_count_eq_card fun i _ => mem_univ i]
    exact s.property⟩
  left_inv n := by
    classical
    apply Subtype.ext
    funext i
    change (univ.val.bind fun j => Multiset.replicate (n.val j) j).count i = n.val i
    rw [Multiset.count_bind]
    change (∑ j, (Multiset.replicate (n.val j) j).count i) = n.val i
    simp [Multiset.count_replicate]
  right_inv s := by
    classical
    apply Subtype.ext
    apply Multiset.ext'
    intro i
    change (univ.val.bind fun j => Multiset.replicate (s.val.count j) j).count i = _
    rw [Multiset.count_bind]
    change (∑ j, (Multiset.replicate (s.val.count j) j).count i) = _
    simp [Multiset.count_replicate]

private theorem card_weakComposition (d m : ℕ) :
    Nat.card (WeakComposition d m) = (d + m).choose d := by
  rw [Nat.card_congr (multiplicitiesEquiv d m), Sym.natCard_sym_eq_multichoose,
    Nat.card_fin, Nat.multichoose_eq]
  have he : d + 1 + m - 1 = d + m := by omega
  rw [he, Nat.add_comm d m, Nat.choose_symm_add]

variable (A : Lift d) (hA : A.det ≠ 0)

def ConeSlice (m : ℕ) := {z : ConePoint A hA // z.val 0 = (m : ℤ)}

private def SliceFiber (m : ℕ) (g : Group A) :=
  {n : Vertices d → ℕ // height A g + ∑ i, n i = m}

private def sliceEquiv (hrow : ∀ i, A 0 i = 1) (m : ℕ) :
    ConeSlice A hA m ≃ Σ g : Group A, SliceFiber A m g := by
  let p : Group A × (Vertices d → ℕ) → Prop :=
    fun gn => height A gn.1 + ∑ i, gn.2 i = m
  have hp (z : ConePoint A hA) : z.val 0 = (m : ℤ) ↔ p (splitCone A hA z) := by
    change _ ↔ _ + ∑ i, (splitCone A hA z).2 i = m
    rw [splitCone_height A hA hrow, ← Int.natCast_add, Int.natCast_inj]
  let e : (Subtype p) ≃ Σ g : Group A, SliceFiber A m g :=
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
      invFun := fun z => ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := fun z => by cases z; rfl }
  exact ((splitCone A hA).subtypeEquiv hp).trans e

private def sliceFiberEquiv {m : ℕ} {g : Group A} (hg : height A g ≤ m) :
    SliceFiber A m g ≃ WeakComposition d (m - height A g) :=
  Equiv.subtypeEquivRight fun n => by omega

private theorem finite_sliceFiber (m : ℕ) (g : Group A) : Finite (SliceFiber A m g) := by
  by_cases h : height A g ≤ m
  · exact Finite.of_equiv _ ((sliceFiberEquiv A h).trans (multiplicitiesEquiv _ _)).symm
  · have : IsEmpty (SliceFiber A m g) := ⟨fun n => h (n.property ▸ Nat.le_add_right _ _)⟩
    infer_instance

private theorem card_sliceFiber (m : ℕ) (g : Group A) :
    Nat.card (SliceFiber A m g) =
      if height A g ≤ m then (d + (m - height A g)).choose d else 0 := by
  split_ifs with h
  · exact (Nat.card_congr (sliceFiberEquiv A h)).trans (card_weakComposition _ _)
  · have : IsEmpty (SliceFiber A m g) := ⟨fun n => h (n.property ▸ Nat.le_add_right _ _)⟩
    exact Nat.card_of_isEmpty

private theorem card_coneSlice (hrow : ∀ i, A 0 i = 1) (m : ℕ) [Fintype (Group A)] :
    Nat.card (ConeSlice A hA m) =
      ∑ g : Group A, if height A g ≤ m then (d + (m - height A g)).choose d else 0 := by
  let := fun g : Group A => finite_sliceFiber A m g
  rw [Nat.card_congr (sliceEquiv A hA hrow m), Nat.card_sigma]
  simp_rw [card_sliceFiber]

/-- The Ehrhart series numerator, defined from the counts of integer dilates. -/
def hStar (d : ℕ) (L : ℕ → ℕ) : ℤ⟦X⟧ :=
  (PowerSeries.mk (fun n => (L n : ℤ))) * (1 - X) ^ (d + 1)

private theorem hStar_cone (hrow : ∀ i, A 0 i = 1) [Fintype (Group A)] :
    hStar d (fun m => Nat.card (ConeSlice A hA m)) =
      ∑ g : Group A, (X : ℤ⟦X⟧) ^ height A g := by
  let D : ℤ⟦X⟧ := PowerSeries.mk (fun m => ((d + m).choose d : ℤ))
  have hD : D * (1 - X) ^ (d + 1) = 1 := mk_add_choose_mul_one_sub_pow_eq_one ℤ d
  have hs : PowerSeries.mk (fun m => (Nat.card (ConeSlice A hA m) : ℤ)) =
      ∑ g : Group A, (X : ℤ⟦X⟧) ^ height A g * D := by
    ext m
    rw [coeff_mk, map_sum, card_coneSlice A hA hrow, Nat.cast_sum]
    apply sum_congr rfl
    intro g _
    rw [coeff_X_pow_mul']
    split_ifs with h
    · simp [D]
    · simp
  rw [hStar, hs, sum_mul]
  simp only [mul_assoc, hD, mul_one]

/-- The cone-slice form of Batyrev–Hofscheier, Proposition 2.6.
    Nonsingularity gives finiteness of the torus kernel. -/
theorem hStar_cone_coeff (hrow : ∀ i, A 0 i = 1) (j : ℕ) :
    coeff j (hStar d (fun m => Nat.card (ConeSlice A hA m))) =
      (Nat.card {g : Group A // height A g = j} : ℤ) := by
  classical
  have := finite_group A hA
  let := Fintype.ofFinite (Group A)
  rw [hStar_cone A hA hrow, map_sum, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro g _
  rw [coeff_X_pow]
  by_cases h : height A g = j <;> simp [h, eq_comm (a := j)]

end D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
