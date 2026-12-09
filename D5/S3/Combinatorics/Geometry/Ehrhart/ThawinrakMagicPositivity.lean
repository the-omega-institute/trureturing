/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.claim; result=D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.result; claim=D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.claim
   digest: A six-dimensional trimmed coordinate-simplex sum has magic coefficient minus one sixth. -/

/-
proof_shape: content
escape_witness: the matching and slice cardinality equivalences for the lattice count.
admission_basis: open-problem-resolution (#42022, Refuted)
Source: Thawinrak, arXiv:2612.13314v1, Conjecture 6.1.
-/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false

namespace D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity

open Finset
open scoped BigOperators Pointwise

/-- A coordinate simplex with its zero vertex included. -/
def trimmed {n : ℕ} (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (insert 0 ((fun j => Pi.single j (1 : ℝ)) '' (I : Set (Fin n))))

/-- The actual Minkowski sum in the source. -/
noncomputable def polytope {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ) :
    Set (Fin n → ℝ) := ∑ i, (w i : ℝ) • trimmed (G i)

private def budget {n : ℕ} (I : Finset (Fin n)) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ (∀ j ∉ I, x j = 0) ∧ ∑ j, x j ≤ c}

private theorem budget_one {n : ℕ} (I : Finset (Fin n)) : trimmed I = budget I 1 := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro x hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · simp [budget]
      · change (∀ k, 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k) ∧
          (∀ k ∉ I, (Pi.single j (1 : ℝ) : Fin n → ℝ) k = 0) ∧
          ∑ k, (Pi.single j (1 : ℝ) : Fin n → ℝ) k ≤ 1
        refine ⟨fun k => ?_, fun k hk => ?_, by simp⟩
        · simp [Pi.single_apply]
          split <;> norm_num
        · have hne : k ≠ j := fun e => hk (e.symm ▸ hj)
          simp [hne]
    · apply convex_iff_add_mem.mpr
      intro x hx y hy a b ha hb hab
      obtain ⟨hx₀, hxI, hx₁⟩ := hx
      obtain ⟨hy₀, hyI, hy₁⟩ := hy
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · change 0 ≤ a * x j + b * y j
        exact add_nonneg (mul_nonneg ha (hx₀ j)) (mul_nonneg hb (hy₀ j))
      · change a * x j + b * y j = 0
        simp [hxI j hj, hyI j hj]
      · change ∑ j, (a * x j + b * y j) ≤ 1
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact (add_le_add (mul_le_of_le_one_right ha hx₁)
          (mul_le_of_le_one_right hb hy₁)).trans hab.le
  · intro x hx
    obtain ⟨hx₀, hxI, hx₁⟩ := hx
    let v : Option (Fin n) → Fin n → ℝ
      | none => 0
      | some j => if j ∈ I then Pi.single j 1 else 0
    let a : Option (Fin n) → ℝ
      | none => 1 - ∑ j, x j
      | some j => x j
    apply mem_convexHull_of_exists_fintype a v
    · intro j
      cases j with
      | none => exact sub_nonneg.mpr hx₁
      | some j => exact hx₀ j
    · rw [Fintype.sum_option]
      change 1 - (∑ j, x j) + (∑ j, x j) = 1
      ring
    · intro j
      cases j with
      | none => exact Set.mem_insert _ _
      | some j =>
        change (if j ∈ I then _ else _) ∈ _
        split
        · exact Set.mem_insert_of_mem _ ⟨j, ‹j ∈ I›, rfl⟩
        · exact Set.mem_insert _ _
    · ext k
      rw [Fintype.sum_option]
      simp only [a, v, smul_zero, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · by_cases h : k ∈ I <;> simp [h, hxI]
      · intro j _ hj
        by_cases h : j ∈ I <;> simp [h, Pi.single_eq_of_ne hj.symm]
      · simp

private theorem mem_scaled_trimmed {n : ℕ} (I : Finset (Fin n)) {c : ℝ} (hc : 0 ≤ c)
    (x : Fin n → ℝ) : x ∈ c • trimmed I ↔ x ∈ budget I c := by
  rw [budget_one]
  constructor
  · rintro ⟨v, ⟨hv₀, hvI, hv₁⟩, rfl⟩
    refine ⟨fun j => mul_nonneg hc (hv₀ j), fun j hj => ?_, ?_⟩
    · change c * v j = 0
      simp [hvI j hj]
    · change ∑ j, c * v j ≤ c
      rw [← mul_sum]
      exact mul_le_of_le_one_right hc hv₁
  · rintro ⟨hx₀, hxI, hx₁⟩
    rcases hc.eq_or_lt with rfl | hpos
    · have hz : x = 0 := by
        ext j
        change x j = 0
        exact le_antisymm ((single_le_sum (fun i _ => hx₀ i) (mem_univ j)).trans hx₁)
          (hx₀ j)
      subst x
      exact ⟨0, by simp [budget], by simp⟩
    · refine ⟨fun j => x j / c, ⟨fun j => div_nonneg (hx₀ j) hc, fun j hj => ?_, ?_⟩, ?_⟩
      · simp [hxI j hj]
      · simp only [← Finset.sum_div]
        exact (div_le_one hpos).mpr hx₁
      · ext j
        change c * (x j / c) = x j
        field_simp

private def incident {m n : ℕ} (G : Fin m → Finset (Fin n)) (J : Finset (Fin n)) :
    Finset (Fin m) := univ.filter (fun i => ∃ j ∈ J, j ∈ G i)

private def hall {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ)
    (x : Fin n → ℕ) : Prop :=
  ∀ J : Finset (Fin n), ∑ j ∈ J, x j ≤ ∑ i ∈ incident G J, w i

private theorem hall_of_rows {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ)
    (x : Fin n → ℕ) (v : Fin m → Fin n → ℝ)
    (hv : ∀ i, v i ∈ budget (G i) (w i))
    (hx : ∑ i, v i = fun j => (x j : ℝ)) : hall G w x := by
  intro J
  have hcoord (j : Fin n) : ∑ i, v i j = (x j : ℝ) := by
    simpa only [Finset.sum_apply] using congrFun hx j
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  simp_rw [← hcoord]
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j ∈ J, v i j) =
        ∑ i ∈ incident G J, ∑ j ∈ J, v i j := by
      rw [incident, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rfl
      · rename_i hn
        apply Finset.sum_eq_zero
        intro j hj
        exact (hv i).2.1 j (fun e => hn ⟨j, hj, e⟩)
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        (hv i).1 j).trans (hv i).2.2

private theorem rows_of_hall {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ)
    (x : Fin n → ℕ) (h : hall G w x) :
    ∃ v : Fin m → Fin n → ℝ,
      (∀ i, v i ∈ budget (G i) (w i)) ∧ ∑ i, v i = fun j => (x j : ℝ) := by
  classical
  let R := Σ j : Fin n, Fin (x j)
  let L := Σ i : Fin m, Fin (w i)
  let T (a : R) : Finset L := univ.filter (fun b => a.1 ∈ G b.1)
  have hh (s : Finset R) : s.card ≤ (s.biUnion T).card := by
    let J := s.image (fun a => a.1)
    have hs : s ⊆ J.sigma (fun _ => univ) := by
      intro a ha
      exact mem_sigma.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩
    have ht : s.biUnion T = (incident G J).sigma (fun _ => univ) := by
      ext a
      simp only [mem_biUnion, T, mem_filter, mem_univ, true_and,
        incident, J, mem_image]
      aesop
    rw [ht]
    apply (card_le_card hs).trans
    change (J.sigma (fun _ => univ)).card ≤ ((incident G J).sigma (fun _ => univ)).card
    simpa only [card_sigma, card_univ, Fintype.card_fin] using h J
  obtain ⟨f, hf, hfg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  let used (i : Fin m) : Finset R := univ.filter (fun a => (f a).1 = i)
  let A (i : Fin m) (j : Fin n) : ℕ := ((used i).filter (fun a => a.1 = j)).card
  refine ⟨fun i j => A i j, fun i => ⟨fun j => Nat.cast_nonneg _, ?_, ?_⟩, ?_⟩
  · intro j hj
    have hempty : (used i).filter (fun a => a.1 = j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      simp only [mem_filter, mem_univ, true_and, used] at ha
      have hga := (mem_filter.mp (hfg a)).2
      exact hj (ha.2 ▸ ha.1 ▸ hga)
    simp [A, hempty]
  · change (∑ j, (A i j : ℝ)) ≤ (w i : ℝ)
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ j, A i j ≤ w i from by
      simp only [A, sum_card_fiberwise_eq_card_filter, mem_univ]
      have hsub : (used i).image f ⊆ ({i} : Finset (Fin m)).sigma (fun _ => univ) := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
        exact mem_sigma.mpr ⟨mem_singleton.mpr ((mem_filter.mp hb).2), mem_univ _⟩
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ hf] at hcard
      change (used i).card ≤ (({i} : Finset (Fin m)).sigma (fun k => (univ : Finset (Fin (w k))))).card at hcard
      simpa [card_sigma] using hcard)
  · ext j
    simp only [Finset.sum_apply, ← Nat.cast_sum, Nat.cast_inj]
    have hm (i : Fin m) :
        (used i).filter (fun a => a.1 = j) =
          (univ.filter (fun a : R => a.1 = j)).filter (fun a => (f a).1 = i) := by
      ext a
      simp [used, and_comm]
    simp only [A, hm, sum_card_fiberwise_eq_card_filter, mem_univ]
    have he : (univ.filter (fun a : R => a.1 = j)) =
        ({j} : Finset (Fin n)).sigma (fun _ => univ) := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => mem_sigma.mpr ⟨mem_singleton.mpr h, mem_univ _⟩,
        fun h => mem_singleton.mp (mem_sigma.mp h).1⟩
    rw [he, Finset.filter_true]
    change (({j} : Finset (Fin n)).sigma (fun k => (univ : Finset (Fin (x k))))).card = x j
    simp [card_sigma]

private theorem mem_polytope_rows {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (x : Fin n → ℝ) :
    x ∈ polytope G w ↔ ∃ v : Fin m → Fin n → ℝ,
      (∀ i, v i ∈ budget (G i) (w i)) ∧ ∑ i, v i = x := by
  rw [polytope, Set.mem_fintype_sum]
  simp_rw [mem_scaled_trimmed _ (Nat.cast_nonneg _), exists_prop]

private theorem mem_polytope_iff_hall {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (x : Fin n → ℕ) :
    (fun j => (x j : ℝ)) ∈ polytope G w ↔ hall G w x := by
  rw [mem_polytope_rows]
  exact ⟨fun ⟨v, hv, hx⟩ => hall_of_rows G w x v hv hx, rows_of_hall G w x⟩

private theorem dilate_polytope {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (t : ℕ) :
    (t : ℝ) • polytope G w = polytope G (fun i => t * w i) := by
  let f : (Fin n → ℝ) →+ (Fin n → ℝ) :=
    { toFun := fun x => (t : ℝ) • x
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  change (f : (Fin n → ℝ) → (Fin n → ℝ)) '' (∑ i, (w i : ℝ) • trimmed (G i)) =
    polytope G (fun i => t * w i)
  rw [Set.image_finsetSum]
  simp only [polytope, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (t : ℝ) • ((w i : ℝ) • trimmed (G i)) = _
  rw [smul_smul]


/-- The integral points in the actual dilate, in the standard ambient lattice. -/
noncomputable def latticeCount {n : ℕ} (S : Set (Fin n → ℝ)) (t : ℕ) : ℕ :=
  Nat.card {z : Fin n → ℤ // (fun j => (z j : ℝ)) ∈ (t : ℝ) • S}

private theorem latticeCount_eq_card_hall {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (t : ℕ) :
    latticeCount (polytope G w) t =
      Nat.card {x : Fin n → ℕ // hall G (fun i => t * w i) x} := by
  unfold latticeCount
  rw [dilate_polytope]
  have hnonneg (z : Fin n → ℤ)
      (hz : (fun j => (z j : ℝ)) ∈ polytope G (fun i => t * w i)) (j : Fin n) : 0 ≤ z j := by
    obtain ⟨v, hv, he⟩ := (mem_polytope_rows _ _ _).mp hz
    have h := congrFun he j
    rw [Finset.sum_apply] at h
    exact_mod_cast (show 0 ≤ (z j : ℝ) from h ▸ Finset.sum_nonneg (fun i _ => (hv i).1 j))
  apply Nat.card_congr
  refine
    { toFun := fun z => ⟨fun j => (z.1 j).toNat, ?_⟩
      invFun := fun x => ⟨fun j => (x.1 j : ℤ), ?_⟩
      left_inv := fun z => Subtype.ext (funext fun j => Int.toNat_of_nonneg (hnonneg z.1 z.2 j))
      right_inv := fun x => Subtype.ext (funext fun j => Int.toNat_natCast (x.1 j)) }
  · apply (mem_polytope_iff_hall _ _ _).mp
    have he : (fun j => ((z.1 j).toNat : ℝ)) = fun j => (z.1 j : ℝ) := by
      funext j
      exact_mod_cast Int.toNat_of_nonneg (hnonneg z.1 z.2 j)
    rw [he]
    exact z.2
  · simpa only [Int.cast_natCast] using (mem_polytope_iff_hall _ _ _).mpr x.2

private def witness : Fin 6 → Finset (Fin 6) :=
  ![{0, 1, 3}, {0, 1}, {2, 3}, {1, 3}, {0, 4}, {2, 4, 5}]

private theorem witness_diagonal : ∀ i, i ∈ witness i := by decide +kernel

private theorem witness_one : (1 : Fin 6 → ℝ) ∈ polytope witness (fun _ => 1) := by
  apply (mem_polytope_rows _ _ _).mpr
  refine ⟨fun i => Pi.single i 1, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    change 0 ≤ (Pi.single i (1 : ℝ) : Fin 6 → ℝ) j
    simp [Pi.single_apply]
    split <;> norm_num
  · intro j hj
    have hne : j ≠ i := fun e => hj (e.symm ▸ witness_diagonal i)
    simp [hne]
  · simp
  · ext j
    simp [Finset.sum_apply, Pi.single_apply]

private theorem witness_dimension :
    Module.finrank ℝ (affineSpan ℝ (polytope witness (fun _ => 1))).direction = 6 := by
  classical
  let P := polytope witness (fun _ => 1)
  have zero_mem : (0 : Fin 6 → ℝ) ∈ P := (mem_polytope_rows _ _ _).mpr
    ⟨fun _ => 0, fun _ => by simp [budget], by simp⟩
  have vertex_mem (j : Fin 6) : (Pi.single j 1 : Fin 6 → ℝ) ∈ P := by
    apply (mem_polytope_rows _ _ _).mpr
    let v : Fin 6 → Fin 6 → ℝ := fun i => if i = j then Pi.single j 1 else 0
    refine ⟨v, fun i => ?_, by simp [v]⟩
    by_cases h : i = j
    · subst i
      simp only [v, ite_eq_left rfl]
      rw [← mem_scaled_trimmed _ (Nat.cast_nonneg _)]
      simp only [Nat.cast_one, one_smul]
      exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨j, witness_diagonal j, rfl⟩)
    · simp [budget, v, h]
  change Module.finrank ℝ (affineSpan ℝ P).direction = 6
  have hb (j : Fin 6) : (Pi.single j 1 : Fin 6 → ℝ) ∈ (affineSpan ℝ P).direction := by
    simpa using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ P (vertex_mem j)) (subset_affineSpan ℝ P zero_mem)
  have htop : (affineSpan ℝ P).direction = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin 6)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (Pi.basisFun ℝ (Fin 6)) j ∈ (affineSpan ℝ P).direction
    rw [Pi.basisFun_apply]
    exact hb j
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]


-- Each right-coordinate Hall inequality is dominated by at most two listed sets.
private def facets : List (Finset (Fin 6)) :=
  [∅, {0}, {1}, {3}, {5}, {0, 1}, {1, 3}, {2, 5}, {4, 5}, {0, 1, 3},
    {0, 4, 5}, {2, 3, 5}, {2, 4, 5}, {0, 1, 4, 5}, {0, 2, 4, 5},
    {1, 2, 3, 5}, {2, 3, 4, 5}, univ]

private def rank (J : Finset (Fin 6)) : ℕ := (incident witness J).card

set_option maxHeartbeats 3000000 in
private theorem facet_cover : ∀ J : Finset (Fin 6),
    ∃ A ∈ facets, ∃ B ∈ facets, J ⊆ A ∪ B ∧ rank A + rank B ≤ rank J := by
  decide +kernel

private theorem hall_iff_facets (t : ℕ) (x : Fin 6 → ℕ) :
    hall witness (fun _ => t) x ↔
      ∀ J ∈ facets, ∑ j ∈ J, x j ≤ t * rank J := by
  have hrank (J : Finset (Fin 6)) : (∑ _i ∈ incident witness J, t) = t * rank J := by
    simp [rank, Nat.mul_comm]
  unfold hall
  simp_rw [hrank]
  refine ⟨fun h J _ => h J, fun h J => ?_⟩
  obtain ⟨A, hA, B, hB, hs, hr⟩ := facet_cover J
  calc
    (∑ j ∈ J, x j) ≤ ∑ j ∈ A ∪ B, x j :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ ≤ (∑ j ∈ A, x j) + ∑ j ∈ B, x j := by
      have he := sum_union_inter (s₁ := A) (s₂ := B) (f := x)
      omega
    _ ≤ t * rank A + t * rank B := Nat.add_le_add (h A hA) (h B hB)
    _ ≤ t * rank J := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hr


private def bounds (t a b d s : ℕ) : Prop :=
  a ≤ 3*t ∧ b ≤ 3*t ∧ d ≤ 3*t ∧ s ≤ t ∧
  a+b ≤ 4*t ∧ b+d ≤ 4*t ∧ a+b+d ≤ 5*t

private def capU (t b d s : ℕ) := min (2*t) (min (4*t-d) (5*t-b-d)) - s
private def capV (t a b s : ℕ) := min (2*t) (min (4*t-a) (5*t-a-b)) - s
private def capW (t a b d s : ℕ) := min (3*t) (min (5*t-a) (min (5*t-d) (6*t-a-b-d))) - s

set_option maxHeartbeats 1000000 in
private theorem hall_iff_bounds (t : ℕ) (x : Fin 6 → ℕ) :
    hall witness (fun _ => t) x ↔
      let a := x 0; let b := x 1; let c := x 2
      let d := x 3; let e := x 4; let s := x 5
      bounds t a b d s ∧ c ≤ capU t b d s ∧ e ≤ capV t a b s ∧
        c+e ≤ capW t a b d s := by
  rw [hall_iff_facets]
  have h0 : rank (∅ : Finset (Fin 6)) = 0 := by decide +kernel
  have h1 : rank {0} = 3 := by decide +kernel
  have h2 : rank {1} = 3 := by decide +kernel
  have h3 : rank {3} = 3 := by decide +kernel
  have h4 : rank {5} = 1 := by decide +kernel
  have h5 : rank {0, 1} = 4 := by decide +kernel
  have h6 : rank {1, 3} = 4 := by decide +kernel
  have h7 : rank {2, 5} = 2 := by decide +kernel
  have h8 : rank {4, 5} = 2 := by decide +kernel
  have h9 : rank {0, 1, 3} = 5 := by decide +kernel
  have h10 : rank {0, 4, 5} = 4 := by decide +kernel
  have h11 : rank {2, 3, 5} = 4 := by decide +kernel
  have h12 : rank {2, 4, 5} = 3 := by decide +kernel
  have h13 : rank {0, 1, 4, 5} = 5 := by decide +kernel
  have h14 : rank {0, 2, 4, 5} = 5 := by decide +kernel
  have h15 : rank {1, 2, 3, 5} = 5 := by decide +kernel
  have h16 : rank {2, 3, 4, 5} = 5 := by decide +kernel
  have h17 : rank univ = 6 := by decide +kernel
  have hs3 : (2 : Fin 5).succ = (3 : Fin 6) := rfl
  have hs4 : (2 : Fin 4).succ.succ = (4 : Fin 6) := rfl
  have hs5 : (2 : Fin 3).succ.succ.succ = (5 : Fin 6) := rfl
  simp (disch := decide) only [facets, List.forall_mem_cons, List.not_mem_nil, false_implies,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert, Fin.sum_univ_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_zero,
    Nat.mul_zero, Nat.mul_one, Nat.zero_le, true_and, Nat.add_zero, bounds, capU, capV, capW,
    forall_const, and_true, hs3, hs4, hs5]
  constructor
  · rintro ⟨ha, hb, hd, hs, hab, hbd, hc, he, habd, hase, hcds, hces, habes, haces,
      hbcds, hcdes, hall⟩
    refine ⟨⟨?_, ?_, ?_, hs, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals omega
  · rintro ⟨⟨ha, hb, hd, hs, hab, hbd, habd⟩, hc, he, hce⟩
    refine ⟨?_, ?_, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals omega


private def triangle (w : ℕ) : Finset (ℕ × ℕ) :=
  ((range (w+1)) ×ˢ (range (w+1))).filter (fun p => p.1 + p.2 ≤ w)

private theorem mem_triangle (w : ℕ) (p : ℕ × ℕ) :
    p ∈ triangle w ↔ p.1 + p.2 ≤ w := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

private def triangular (w : ℕ) : ℕ := (w+1)*(w+2)/2

private theorem card_triangle (w : ℕ) : (triangle w).card = triangular w := by
  have hf (k : ℕ) (hk : k ∈ range (w+1)) :
      ((triangle w).filter fun p => p.1+p.2 = k) = Finset.antidiagonal k := by
    ext p
    simp only [mem_filter, mem_triangle, Finset.mem_antidiagonal]
    have hk' := mem_range.mp hk
    omega
  calc
    (triangle w).card = ∑ k ∈ range (w+1), (k+1) := by
      rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
        (t := range (w+1)) (fun p hp => mem_range.mpr (by
          have h := (mem_triangle w p).mp hp
          change p.1 + p.2 < w+1
          omega))]
      exact sum_congr rfl fun k hk => by rw [hf k hk, Finset.Nat.card_antidiagonal]
    _ = triangular w := by
      rw [← show (w+2).choose 2 = triangular w by
        rw [Nat.choose_two_right]
        unfold triangular
        rw [show w + 2 - 1 = w + 1 by omega, Nat.mul_comm]]
      simpa only [Nat.choose_one_right, Nat.reduceAdd, Nat.add_assoc] using
        (Nat.sum_range_add_choose w 1)

private def shiftedCard (w a b : ℕ) : ℕ :=
  if a+b ≤ w then triangular (w-a-b) else 0

private theorem card_triangle_shift (w a b : ℕ) :
    ((triangle w).filter fun p => a ≤ p.1 ∧ b ≤ p.2).card = shiftedCard w a b := by
  by_cases h : a+b ≤ w
  · rw [shiftedCard, ite_eq_left h, ← card_triangle]
    let f (p : ℕ × ℕ) : ℕ × ℕ := (p.1+a, p.2+b)
    have he : (triangle (w-a-b)).image f =
        (triangle w).filter (fun p => a ≤ p.1 ∧ b ≤ p.2) := by
      ext p
      simp only [mem_image, mem_filter, mem_triangle]
      constructor
      · rintro ⟨q, hq, rfl⟩
        dsimp [f]
        omega
      · rintro ⟨hp, ha, hb⟩
        refine ⟨(p.1-a, p.2-b), by dsimp; omega, ?_⟩
        apply Prod.ext <;> dsimp [f] <;> omega
    rw [← he, card_image_of_injective]
    intro p q hpq
    have h₁ := congrArg Prod.fst hpq
    have h₂ := congrArg Prod.snd hpq
    dsimp [f] at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  · rw [shiftedCard, ite_eq_right h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    simp only [mem_filter, mem_triangle] at hp
    omega

private def boundedTriangle (w u v : ℕ) : Finset (ℕ × ℕ) :=
  (triangle w).filter (fun p => p.1 ≤ u ∧ p.2 ≤ v)

private def boundedTriangleCount (w u v : ℕ) : ℕ :=
  triangular w + shiftedCard w (u+1) (v+1) - shiftedCard w (u+1) 0 - shiftedCard w 0 (v+1)

private theorem card_boundedTriangle (w u v : ℕ) :
    (boundedTriangle w u v).card = boundedTriangleCount w u v := by
  let A := (triangle w).filter (fun p => u+1 ≤ p.1 ∧ 0 ≤ p.2)
  let B := (triangle w).filter (fun p => 0 ≤ p.1 ∧ v+1 ≤ p.2)
  have hi : A ∩ B = (triangle w).filter (fun p => u+1 ≤ p.1 ∧ v+1 ≤ p.2) := by
    ext p
    simp only [A, B, mem_inter, mem_filter, Nat.zero_le, true_and, and_true]
    tauto
  have hu : A ∪ B = (triangle w).filter (fun p => ¬ (p.1 ≤ u ∧ p.2 ≤ v)) := by
    ext p
    simp only [A, B, mem_union, mem_filter, Nat.zero_le, true_and, and_true]
    constructor
    · rintro (⟨hp, ha⟩ | ⟨hp, hb⟩) <;> exact ⟨hp, by omega⟩
    · rintro ⟨hp, hbad⟩
      by_cases ha : p.1 ≤ u
      · exact Or.inr ⟨hp, by omega⟩
      · exact Or.inl ⟨hp, by omega⟩
  have hab := card_union_add_card_inter A B
  have hs := card_filter_add_card_filter_not (s := triangle w) (p := fun p => p.1 ≤ u ∧ p.2 ≤ v)
  rw [← hu, card_triangle] at hs
  change (boundedTriangle w u v).card + (A ∪ B).card = triangular w at hs
  rw [hi, card_triangle_shift] at hab
  have hA : A.card = shiftedCard w (u+1) 0 := card_triangle_shift w (u+1) 0
  have hB : B.card = shiftedCard w 0 (v+1) := card_triangle_shift w 0 (v+1)
  rw [hA, hB] at hab
  unfold boundedTriangleCount
  omega


private instance (t a b d s : ℕ) : Decidable (bounds t a b d s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private def slice (t a b d s : ℕ) : Finset (ℕ × ℕ) :=
  if bounds t a b d s then
    boundedTriangle (capW t a b d s) (capU t b d s) (capV t a b s)
  else ∅

private theorem mem_slice (t a b d s : ℕ) (p : ℕ × ℕ) :
    p ∈ slice t a b d s ↔ bounds t a b d s ∧
      p.1 ≤ capU t b d s ∧ p.2 ≤ capV t a b s ∧ p.1+p.2 ≤ capW t a b d s := by
  unfold slice
  split <;> simp_all [boundedTriangle, mem_triangle, and_comm, and_assoc]

private abbrev Slices (t : ℕ) :=
  Σ a : Fin (3*t+1), Σ b : Fin (3*t+1), Σ d : Fin (3*t+1), Σ s : Fin (t+1),
    ↥(slice t a b d s)

private def hall_equiv_slices (t : ℕ) :
    {x : Fin 6 → ℕ // hall witness (fun _ => t) x} ≃ Slices t := by
  refine
    { toFun := fun x => ?_
      invFun := fun y => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have h := (hall_iff_bounds t x.1).mp x.2
    refine ⟨⟨x.1 0, Nat.lt_succ_of_le h.1.1⟩, ⟨x.1 1, Nat.lt_succ_of_le h.1.2.1⟩,
      ⟨x.1 3, Nat.lt_succ_of_le h.1.2.2.1⟩, ⟨x.1 5, Nat.lt_succ_of_le h.1.2.2.2.1⟩,
      ⟨(x.1 2, x.1 4), (mem_slice ..).mpr h⟩⟩
  · obtain ⟨a, b, d, s, ⟨p, hp⟩⟩ := y
    exact ⟨![a.val, b.val, p.1, d.val, p.2, s.val],
      (hall_iff_bounds _ _).mpr ((mem_slice ..).mp hp)⟩
  · intro x
    apply Subtype.ext
    funext j
    fin_cases j <;> rfl
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩, ⟨s, hs⟩, ⟨p, hp⟩⟩
    rfl

private def sliceCount (t a b d s : ℕ) : ℕ :=
  if bounds t a b d s then
    boundedTriangleCount (capW t a b d s) (capU t b d s) (capV t a b s)
  else 0

private theorem card_slice (t a b d s : ℕ) : (slice t a b d s).card = sliceCount t a b d s := by
  simp only [slice, sliceCount]
  split <;> simp_all [card_boundedTriangle]

private def sumRange (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

private theorem sumRange_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ i : Fin n, f i := by
  rw [Finset.sum_fin_eq_sum_range, sumRange]
  have h :
      (∑ i ∈ range n, if h : i < n then f (⟨i, h⟩ : Fin n) else 0) = ∑ i ∈ range n, f i :=
    sum_congr rfl fun i hi => dite_eq_left (mem_range.mp hi)
  rw [h]
  have aux (k : ℕ) : ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, sum_range_succ, ih]
  exact aux n

private def rowCount (t a : ℕ) : ℕ :=
  sumRange (3*t+1) fun b => sumRange (3*t+1) fun d =>
    sumRange (t+1) fun s => sliceCount t a b d s

private def totalCount (t : ℕ) : ℕ :=
  sumRange (3*t+1) (rowCount t)

private theorem latticeCount_witness (t : ℕ) :
    latticeCount (polytope witness (fun _ => 1)) t = totalCount t := by
  rw [latticeCount_eq_card_hall]
  simp only [Nat.mul_one]
  rw [Nat.card_congr (hall_equiv_slices t), Nat.card_eq_fintype_card]
  simp only [Slices, Fintype.card_sigma, Fintype.card_coe, card_slice, totalCount, rowCount,
    sumRange_eq_sum]

private def counts : Fin 7 → ℕ := ![1, 354, 6585, 46546, 202805, 660416, 1770069]

-- Split the arithmetic certificate by the first coordinate.
private def rowTotals : Fin 7 → List ℕ :=
  ![[1],
    [136, 116, 73, 29],
    [1542, 1443, 1269, 983, 715, 423, 210],
    [7844, 7540, 7040, 6344, 5316, 4328, 3402, 2356, 1516, 860],
    [26705, 25980, 24850, 23315, 21375, 18670, 16040, 13520, 11145, 8400, 6080, 4150, 2575],
    [71376, 69900, 67698, 64770, 61116, 56736, 50845, 45080, 39492, 34132, 29051, 23085, 17880, 13385, 9549, 6321],
    [162246, 159551, 155673, 150612, 144368, 136941, 128331, 117033, 105931, 95095, 84595, 74501, 64883, 53459, 43274, 34258, 26341, 19453, 13524]]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem row_totals_correct (k : Fin 7) (a : Fin (3*k.val+1)) :
    rowCount k a = (rowTotals k)[a.val]?.getD 0 := by
  fin_cases k <;> fin_cases a <;> decide +kernel

private theorem row_totals_length (k : Fin 7) : (rowTotals k).length = 3*k.val+1 := by
  fin_cases k <;> decide +kernel

private theorem counts_correct (k : Fin 7) : totalCount k = counts k := by
  have he : ((List.range (3*k.val+1)).map (rowCount k)) = rowTotals k := by
    apply List.ext_getElem
    · simp [row_totals_length k]
    · intro a ha hb
      have ht : a < 3*k.val+1 := by simpa using ha
      have h := row_totals_correct k ⟨a, ht⟩
      rw [List.getElem?_eq_getElem hb] at h
      simpa using h
  rw [totalCount, sumRange, he]
  fin_cases k <;> decide +kernel

private noncomputable def dimension {n : ℕ} (P : Set (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

private def magic {d : ℕ} (c : Fin (d+1) → ℚ) (t : ℚ) : ℚ :=
  ∑ i : Fin (d+1), c i * (t^i.val * (1+t)^(d-i.val))

/-- Thawinrak's Conjecture 6.1 on magic positivity, with the polynomial expressed
directly by its coefficients in the magic basis and evaluated on all lattice dilates. -/
def claim : Prop :=
  ∀ (m n : ℕ) (G : Fin m → Finset (Fin n)),
    (1 : Fin n → ℝ) ∈ polytope G (fun _ => 1) →
    ∀ (w : Fin m → ℕ), (∀ i, 1 ≤ w i) →
      ∃ c : Fin (dimension (polytope G w) + 1) → ℚ,
        (∀ i, 0 ≤ c i) ∧ ∀ t : ℕ, magic c t = latticeCount (polytope G w) t

-- These weights evaluate to 60 on the fifth basis element and zero on the others.
private def dual : Fin 7 → ℚ := ![-1851, 4923, -7855, 7680, -4545, 1501, -213]

private theorem dual_basis (i : Fin 7) :
    (∑ k : Fin 7, dual k * ((k.val : ℚ)^i.val * (1+k.val)^(6-i.val))) =
      if i = 5 then 60 else 0 := by
  fin_cases i <;> decide +kernel

private theorem magic_coefficient_five (c : Fin 7 → ℚ)
    (hc : ∀ t : ℕ, magic c t = latticeCount (polytope witness (fun _ => 1)) t) :
    c 5 = -1/6 := by
  have he (k : Fin 7) : magic c k.val = (counts k : ℚ) := by
    rw [hc, latticeCount_witness, counts_correct k]
  have hdual :
      (∑ k : Fin 7, dual k * magic c k.val) = 60 * c 5 := by
    simp only [magic, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [mul_comm (dual _) (c _), mul_assoc, ← mul_sum, dual_basis, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, ite_true, mul_comm (c 5)]
  have hn : (∑ k : Fin 7, dual k * (counts k : ℚ)) = -10 := by decide +kernel
  simp_rw [he] at hdual
  rw [hn] at hdual
  linarith

/-- The six-row unit-weight polytope has negative magic coefficient of index five. -/
theorem result : ¬ claim := by
  intro h
  specialize h 6 6 witness witness_one (fun _ => 1) (fun _ => le_rfl)
  have hd : dimension (polytope witness (fun _ => 1)) = 6 := witness_dimension
  change (∃ c : Fin (dimension (polytope witness (fun _ => 1)) + 1) → ℚ,
    (∀ i, 0 ≤ c i) ∧ ∀ t : ℕ, magic c t = latticeCount (polytope witness (fun _ => 1)) t) at h
  rw [hd] at h
  obtain ⟨c, hnonneg, hcount⟩ := h
  have hc := magic_coefficient_five c hcount
  have hn := hnonneg 5
  linarith

end D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity
