/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A lattice polytope in Tsuchiya Question 4.6 has normalized volume one plus the two positive-degree coefficients, bounded by fourteen times one plus the upper coefficient. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.LatticeSimplexVolume
import D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality

noncomputable section
open Finset PowerSeries
open scoped BigOperators PowerSeries
namespace D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

open D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality

/-- Tsuchiya, Question 4.6. Coordinates are taken in the affine lattice of the polytope. -/
theorem tsuchiya_question_4_6 {d : ℕ} (P : LatticePolytope d)
    (a b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k ∨ a = 0)
    (h : hStar d (ehrhart P.carrier) =
      1 + C (a : ℤ) * X ^ k + C (b : ℤ) * X ^ (2 * k)) :
    normalizedVolume P.carrier = 1 + (a : ℝ) + (b : ℝ) ∧
      normalizedVolume P.carrier ≤ 14 * ((b : ℝ) + 1) := by
  classical
  have h1 : coeff 1 (hStar d (ehrhart P.carrier)) = 0 := by
    rw [h]
    rcases hk with hk | rfl
    · simp [coeff_one, show (1 : ℕ) ≠ k by omega, show (1 : ℕ) ≠ 2 * k by omega]
    · simp [coeff_one, show (1 : ℕ) ≠ 2 * k by omega]
  obtain ⟨v, hv, hP, _⟩ := (simplex_of_hStar_one_zero P).mp h1
  change P.carrier = simplexHull v at hP
  have hA := lift_det_ne_zero v hv
  let A := liftVertices v
  let ht := height A
  have : Finite (Group A) := finite_group A hA
  let := Fintype.ofFinite (Group A)
  have hrow : ∀ j, A 0 j = 1 := liftVertices_zero v
  have hz : ht 0 = 0 := height_zero A
  have hfiber (j : ℕ) : (↑(univ.filter fun g : Group A => ht g = j).card : ℤ) =
      coeff j (1 + C (a : ℤ) * X ^ k + C (b : ℤ) * X ^ (2 * k)) := by
    rw [← h, hP, hStar_simplex_coeff v hv]
    congr 1
    exact (Nat.subtype_card _ (fun x => by
      simp only [mem_filter, mem_univ, true_and]
      rfl)).symm
  have hzero_only (g : Group A) (hg : ht g = 0) : g = 0 := by
    have ht0 := cast_height A hrow g
    change height A g = 0 at hg
    rw [hg, Nat.cast_zero] at ht0
    apply Subtype.ext
    funext i
    have hr : representative A g i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => (rep_mem (g.val j)).1)).mp ht0.symm i (mem_univ _)
    calc
      g.val i = (representative A g i : Circle) := (circle_rep _).symm
      _ = 0 := hr ▸ AddCircle.coe_zero _
  have hk₀ : 0 < k := by
    by_contra! hnonpos
    have hkzero : k = 0 := by omega
    have hzeroFiber : (univ.filter fun g : Group A => ht g = 0) = {0} := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨hzero_only g, fun hg => hg.symm ▸ hz⟩
    have he := hfiber 0
    rw [hzeroFiber, card_singleton, hkzero] at he
    simp at he
    omega
  have htwo (g : Group A) (hg : g ≠ 0) : ht g = k ∨ ht g = 2 * k := by
    by_contra! hn
    have hpos : ht g ≠ 0 := fun he => hg (hzero_only g he)
    have hcard := hfiber (ht g)
    simp only [map_add, coeff_one, coeff_C_mul_X_pow, ite_eq_right hpos,
      ite_eq_right hn.1, ite_eq_right hn.2, add_zero] at hcard
    have hmem : g ∈ univ.filter (fun x : Group A => ht x = ht g) :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hpositive := card_pos.mpr ⟨g, hmem⟩
    exact hpositive.ne' (by exact_mod_cast hcard)
  have hB : (univ.filter fun g : Group A => ht g = 2 * k).card = b := by
    have he := hfiber (2 * k)
    simp [coeff_one, show 2 * k ≠ 0 by omega, show 2 * k ≠ k by omega] at he
    exact_mod_cast he
  have hLower : (univ.filter fun g : Group A => ht g = k).card = a := by
    have he := hfiber k
    simp [coeff_one, hk₀.ne', show k ≠ 2 * k by omega] at he
    exact_mod_cast he
  let L : Finset (Group A) := univ.filter fun g => ht g = k
  let U : Finset (Group A) := univ.filter fun g => ht g = 2 * k
  let Z : Finset (Group A) := {0}
  have hcover : Z ∪ (L ∪ U) = univ := by
    ext g
    simp only [Z, L, U, mem_union, mem_singleton, mem_filter, mem_univ, true_and, iff_true]
    exact or_iff_not_imp_left.mpr (htwo g)
  have hdis : Disjoint L U := by
    refine disjoint_left.mpr ?_
    intro g hL hU
    have hl : ht g = k := (mem_filter.mp hL).2
    have hu : ht g = 2 * k := (mem_filter.mp hU).2
    omega
  have hzdis : Disjoint Z (L ∪ U) := by
    refine disjoint_left.mpr ?_
    intro g hZ hLU
    have hZero : g = 0 := mem_singleton.mp hZ
    rcases mem_union.mp hLU with hL | hU
    · have hl : ht g = k := (mem_filter.mp hL).2
      rw [hZero, hz] at hl
      omega
    · have hu : ht g = 2 * k := (mem_filter.mp hU).2
      rw [hZero, hz] at hu
      omega
  have htotal : Fintype.card (Group A) = 1 + a + b := by
    rw [← card_univ, ← hcover, card_union_of_disjoint hzdis, card_union_of_disjoint hdis,
      show Z.card = 1 from card_singleton _, show L.card = a from hLower,
      show U.card = b from hB]
    omega
  have hvol : normalizedVolume P.carrier = (Fintype.card (Group A) : ℝ) := by
    rw [hP, normalizedVolume_simplex v, ← card_group A hA, Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · rw [hvol, htotal]
    push_cast
    rfl
  · have hG := card_le_fourteen_of_two_heights (coordinates A) ht k hk₀ hz htwo
      (height_add_neg A hrow) (hB.symm ▸ hb)
    rw [hB] at hG
    rw [hvol]
    exact_mod_cast hG

end D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
