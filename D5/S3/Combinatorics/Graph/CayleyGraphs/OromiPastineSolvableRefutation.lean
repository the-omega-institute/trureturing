/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Cayley]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.claim; result=D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.result; claim=D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.claim
   digest: A 96-vertex solvable Cayley graph is 1-CDDR and fails CDDR. -/

import D5.S3.Combinatorics.Graph.Distances.GraphDistance
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The solvable Cayley graph conjecture in §9 of arXiv:2606.14538v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.OromiPastineSolvableRefutation

open SimpleGraph
open scoped BigOperators

/-- The paper uses left multiplication by generators. Inversion identifies this graph
with Mathlib's right-multiplication Cayley graph. -/
def cayley {G : Type*} [Group G] (S : Set G) : SimpleGraph G :=
  (mulCayley S).comap fun x => x⁻¹

/-- The integer zero-one matrix of pairs at exactly distance `i`. -/
noncomputable def distanceMatrix {V : Type*} (H : SimpleGraph V) (i : ℕ) : Matrix V V ℤ :=
  fun x y => if H.dist x y = i then 1 else 0

/-- The §9 implication on finite solvable groups and inverse-closed generating sets. -/
def claim : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (S : Set G),
    Group.IsSolvable G → 1 ∉ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure S = ⊤ →
    (∀ i, distanceMatrix (cayley S) 1 * distanceMatrix (cayley S) i =
      distanceMatrix (cayley S) i * distanceMatrix (cayley S) 1) →
    ∀ i j, distanceMatrix (cayley S) i * distanceMatrix (cayley S) j =
      distanceMatrix (cayley S) j * distanceMatrix (cayley S) i

private theorem cayley_adj_iff {G : Type*} [Group G] {S : Set G}
    (h₁ : 1 ∉ S) (hS : ∀ s ∈ S, s⁻¹ ∈ S) (x y : G) :
    (cayley S).Adj x y ↔ x * y⁻¹ ∈ S := by
  simp only [cayley, comap_adj, mulCayley_adj, inv_inv]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa only [mul_inv_rev, inv_inv] using hS _ h
  · intro h
    exact ⟨fun he => h₁ (by simpa [inv_inj.mp he] using h), Or.inl h⟩

private theorem closure_eq_top_of_connected {G : Type*} [Group G] {S : Set G}
    (h₁ : 1 ∉ S) (hS : ∀ s ∈ S, s⁻¹ ∈ S) (h : (cayley S).Connected) :
    Subgroup.closure S = ⊤ := by
  have walk_product : ∀ {u v : G}, (cayley S).Walk u v → u * v⁻¹ ∈ Subgroup.closure S := by
    intro u v w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have hx := Subgroup.subset_closure ((cayley_adj_iff h₁ hS x y).mp hxy)
      simpa [mul_assoc] using (Subgroup.closure S).mul_mem hx ih
  apply top_unique
  intro g _
  obtain ⟨w⟩ := h g 1
  simpa using walk_product w

private def shellEntry (r i : ℕ) : ℤ := if r = i then 1 else 0

private def shellProduct {G : Type*} [Group G] [Fintype G]
    (radius : G → ℕ) (i j : ℕ) (g : G) : ℤ :=
  ∑ t : G, shellEntry (radius t) i * shellEntry (radius (t⁻¹ * g)) j

/-- With one basepoint fixed, `t` is the first factor of the endpoint difference. -/
private theorem matrix_mul_apply {G : Type*} [Group G] [Fintype G]
    {H : SimpleGraph G} {radius : G → ℕ} (hd : ∀ x y, H.dist x y = radius (x * y⁻¹))
    (i j : ℕ) (x z : G) :
    (distanceMatrix H i * distanceMatrix H j) x z = shellProduct radius i j (x * z⁻¹) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight x))]
  simp [distanceMatrix, hd, shellProduct, shellEntry, mul_assoc]

private abbrev Host := Equiv.Perm (Fin 4) × Multiplicative (ZMod 4)

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

private def permutation (images inverse : Fin 4 → Fin 4)
    (left : ∀ i, inverse (images i) = i) (right : ∀ i, images (inverse i) = i) :
    Equiv.Perm (Fin 4) :=
  ⟨images, inverse, left, right⟩

private def generators : Finset Host :=
  [ (permutation ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide), Multiplicative.ofAdd 2),
    (permutation ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide), Multiplicative.ofAdd 2),
    (permutation ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide), Multiplicative.ofAdd 2),
    (permutation ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide), Multiplicative.ofAdd 2),
    (permutation ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide), Multiplicative.ofAdd 2),
    (permutation ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide), Multiplicative.ofAdd 2),
    (permutation ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide), Multiplicative.ofAdd 1),
    (permutation ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide), Multiplicative.ofAdd 3),
    (permutation ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide), Multiplicative.ofAdd 0),
    (permutation ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide), Multiplicative.ofAdd 1),
    (permutation ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide), Multiplicative.ofAdd 3) ].toFinset

private def witnessGraph : SimpleGraph Host := cayley (generators : Set Host)

private def witnessElement : Host :=
  (permutation ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide),
    Multiplicative.ofAdd 2)

-- Rank in lexicographic order, successively deleting the earlier images.
private def permutationRank (p : Equiv.Perm (Fin 4)) : ℕ :=
  let a := (p 0).val
  let b := (p 1).val
  let c := (p 2).val
  6 * a + 2 * (b - (if a < b then 1 else 0)) +
    (c - (if a < c then 1 else 0) - (if b < c then 1 else 0))

/-- Candidate distances from the identity, with one row per permutation and columns
in cyclic order `0, 1, 2, 3`. The graph-distance proof verifies the whole table. -/
private def radii : Array ℕ :=
  #[0, 2, 2, 2, -- 0123
    3, 2, 2, 2, -- 0132
    3, 2, 1, 2, -- 0213
    2, 3, 4, 3, -- 0231
    2, 3, 4, 3, -- 0312
    4, 2, 2, 2, -- 0321
    3, 2, 2, 2, -- 1023
    2, 1, 3, 1, -- 1032
    2, 3, 4, 3, -- 1203
    3, 3, 1, 3, -- 1230
    3, 2, 3, 2, -- 1302
    2, 3, 4, 3, -- 1320
    2, 3, 4, 3, -- 2013
    3, 2, 3, 2, -- 2031
    4, 2, 2, 2, -- 2103
    2, 3, 4, 3, -- 2130
    2, 2, 2, 2, -- 2301
    3, 2, 1, 2, -- 2310
    3, 3, 1, 3, -- 3012
    2, 3, 4, 3, -- 3021
    2, 3, 4, 3, -- 3102
    3, 2, 1, 2, -- 3120
    3, 2, 1, 2, -- 3201
    1, 1, 3, 1]  -- 3210

private def radius (g : Host) : ℕ :=
  radii.getD (4 * permutationRank g.1 + (Multiplicative.toAdd g.2).val) 0

private theorem generators_ne_one : (1 : Host) ∉ generators := by decide +kernel

private theorem generators_inv : ∀ s ∈ generators, s⁻¹ ∈ generators := by decide +kernel

private theorem radius_zero : ∀ g : Host, radius g = 0 ↔ g = 1 := by decide +kernel

private theorem radius_one : ∀ g : Host, radius g = 1 ↔ g ∈ generators := by decide +kernel

set_option maxHeartbeats 0 in
-- Kernel reduction checks the edge bound for each generator and endpoint difference.
set_option maxRecDepth 4096 in
private theorem radius_step :
    ∀ s ∈ generators, ∀ g : Host, radius (s * g) ≤ radius g + 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Kernel reduction looks for a descending generator at each nonidentity element.
set_option maxRecDepth 4096 in
private theorem radius_descent :
    ∀ g : Host, radius g ≠ 0 → ∃ s ∈ generators, radius (s⁻¹ * g) + 1 = radius g := by
  decide +kernel

private theorem distance_certificate :
    witnessGraph.Connected ∧ ∀ x y, witnessGraph.dist x y = radius (x * y⁻¹) := by
  have adj := cayley_adj_iff (S := (generators : Set Host)) generators_ne_one generators_inv
  apply OmegaMath.Combinatorics.Graph.GraphDistance.distance_certificate
    witnessGraph (fun x y => radius (x * y⁻¹))
  · intro x y
    rw [radius_zero, mul_inv_eq_one]
  · intro x y z hxy
    have h := radius_step (x * y⁻¹) ((adj x y).mp hxy) (y * z⁻¹)
    simpa [mul_assoc] using h
  · intro x y hxy
    obtain ⟨s, hs, h⟩ := radius_descent (x * y⁻¹) hxy
    refine ⟨s⁻¹ * x, (adj x _).mpr ?_, ?_⟩
    · simpa [mul_assoc] using hs
    · simpa [mul_assoc] using h

private theorem sphere_card_eq_identity (i : ℕ) (x : Host) :
    (Finset.univ.filter fun y => witnessGraph.dist x y = i).card =
      (Finset.univ.filter fun y => radius y = i).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp ((Equiv.inv Host).trans (Equiv.mulRight x))]
  simp [distance_certificate.2]

private theorem radius_le_four : ∀ g : Host, radius g ≤ 4 := by decide +kernel

private def sphereSize (i : ℕ) : ℕ := #[1, 11, 40, 34, 10].getD i 0

private theorem identity_sphere_sizes_small : ∀ j : Fin 5,
    (Finset.univ.filter fun g : Host => radius g = j.val).card = sphereSize j.val := by
  decide +kernel

/-- Every vertex has the same exact-distance sphere sizes. -/
private theorem sphere_sizes (i : ℕ) (x : Host) :
    (Finset.univ.filter fun y => witnessGraph.dist x y = i).card = sphereSize i := by
  rw [sphere_card_eq_identity]
  by_cases hi : i < 5
  · exact identity_sphere_sizes_small ⟨i, hi⟩
  · have hz : sphereSize i = 0 := by
      simp [sphereSize, Array.getD, hi]
    rw [hz, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro g hg
    have he := (Finset.mem_filter.mp hg).2
    have hb := radius_le_four g
    omega

private theorem adjacency_product_left (i : ℕ) (g : Host) :
    shellProduct radius 1 i g = ∑ s ∈ generators, shellEntry (radius (s⁻¹ * g)) i := by
  rw [shellProduct]
  have hg : Finset.univ.filter (fun s : Host => radius s = 1) = generators := by
    ext s
    simp [radius_one]
  rw [← hg, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : radius s = 1 <;> simp [shellEntry, hs]

private theorem adjacency_product_right (i : ℕ) (g : Host) :
    shellProduct radius i 1 g = ∑ s ∈ generators, shellEntry (radius (g * s⁻¹)) i := by
  rw [shellProduct, ← Equiv.sum_comp ((Equiv.inv Host).trans (Equiv.mulLeft g))]
  have hg : Finset.univ.filter (fun s : Host => radius s = 1) = generators := by
    ext s
    simp [radius_one]
  rw [← hg, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : radius s = 1 <;> simp [shellEntry, mul_assoc, hs]

set_option maxHeartbeats 0 in
-- The check covers five indices and every endpoint difference, summing over generators.
set_option maxRecDepth 4096 in
private theorem adjacency_counts :
    ∀ (i : Fin 5) (g : Host),
      (∑ s ∈ generators, shellEntry (radius (s⁻¹ * g)) i.val) =
        ∑ s ∈ generators, shellEntry (radius (g * s⁻¹)) i.val := by
  decide +kernel

private theorem one_cddr (i : ℕ) :
    distanceMatrix witnessGraph 1 * distanceMatrix witnessGraph i =
      distanceMatrix witnessGraph i * distanceMatrix witnessGraph 1 := by
  by_cases hi : i < 5
  · ext x z
    rw [matrix_mul_apply distance_certificate.2, matrix_mul_apply distance_certificate.2,
      adjacency_product_left, adjacency_product_right]
    exact adjacency_counts ⟨i, hi⟩ (x * z⁻¹)
  · have hz : distanceMatrix witnessGraph i = 0 := by
      ext x y
      have hc := sphere_sizes i x
      have hsize : sphereSize i = 0 := by simp [sphereSize, Array.getD, hi]
      rw [hsize, Finset.card_eq_zero] at hc
      have hne : witnessGraph.dist x y ≠ i := by
        intro h
        have hy : y ∈ Finset.univ.filter fun z => witnessGraph.dist x z = i := by simp [h]
        simpa [hc] using hy
      simp [distanceMatrix, hne]
    rw [hz, mul_zero, zero_mul]

set_option maxHeartbeats 0 in
-- Each product sums over the full group at the specified endpoint difference.
set_option maxRecDepth 4096 in
private theorem failure_counts :
    shellProduct radius 2 3 witnessElement = 13 ∧
      shellProduct radius 3 2 witnessElement = 14 := by
  decide +kernel

/-- The 96-vertex Cayley graph over `S₄ × C₄` refutes the §9 implication. -/
theorem result : ¬ claim := by
  intro h
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
    Equiv.Perm.isSolvable (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
  have generated : Subgroup.closure (generators : Set Host) = ⊤ :=
    closure_eq_top_of_connected generators_ne_one generators_inv distance_certificate.1
  have hc : distanceMatrix witnessGraph 2 * distanceMatrix witnessGraph 3 =
      distanceMatrix witnessGraph 3 * distanceMatrix witnessGraph 2 :=
    h Host (generators : Set Host) inferInstance generators_ne_one generators_inv
      generated one_cddr 2 3
  have he := congrArg (fun M : Matrix Host Host ℤ => M 1 witnessElement⁻¹) hc
  rw [matrix_mul_apply distance_certificate.2, matrix_mul_apply distance_certificate.2,
    inv_inv, one_mul, failure_counts.1, failure_counts.2] at he
  exact (by decide : (13 : ℤ) ≠ 14) he

end D5.S3.Combinatorics.Graph.CayleyGraphs.OromiPastineSolvableRefutation
