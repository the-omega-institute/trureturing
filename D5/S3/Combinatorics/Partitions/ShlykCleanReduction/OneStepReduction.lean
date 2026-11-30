/- GID: D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim; result=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.result; claim=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim
   digest: An exact-index-five integer partition refutes clean one-step replacement for type t21. -/

import D5.S3.Combinatorics.Partitions.ShlykCleanReduction.PartitionFiber
import D5.S3.Combinatorics.Partitions.ShlykCleanReduction.BarycentricReplacement
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Algebra.BigOperators.Fin

/-! # One-step clean reduction for Shlyk's type t21

An integer partition is written in multiplicity coordinates, with coordinate `i`
giving the number of parts of size `i + 1`. The relative interior of an
affinely independent simplex is specified by strictly positive barycentric
weights. Every lattice point of a simplex of partitions is itself a partition
of the same total, since its coordinates are nonnegative and its weighted sum
is the common total.
-/

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Partitions.ShlykCleanReduction.OneStepReduction

/-- Multiplicities at part sizes from `1` through `n`. -/
abbrev Multiplicities (n : ℕ) := Fin n → ℕ

def IsPartition {n : ℕ} (p : Multiplicities n) : Prop :=
  ∑ s : Fin n, (s.val + 1) * p s = n

def realVector {n : ℕ} (p : Multiplicities n) : Fin n → ℝ :=
  fun s => (p s : ℝ)

/-- Coordinate equations with real barycentric weights. -/
structure Combines {n r : ℕ} (p : Multiplicities n) (v : Fin r → Multiplicities n)
    (w : Fin r → ℝ) : Prop where
  normalized : ∑ i, w i = 1
  coordinate : ∀ s, (p s : ℝ) = ∑ i, w i * (v i s : ℝ)

structure Representation {n r : ℕ} (p : Multiplicities n) (v : Fin r → Multiplicities n)
    (w : Fin r → ℝ) : Prop where
  distinct : Function.Injective v
  partition : ∀ i, IsPartition (v i)
  other : ∀ i, v i ≠ p
  positive : ∀ i, 0 < w i
  combines : Combines p v w

/-- The least number of distinct other same-total partitions in a positive representation. -/
def ExactIndex {n : ℕ} (p : Multiplicities n) (r : ℕ) : Prop :=
  (∃ v : Fin r → Multiplicities n, ∃ w, Representation p v w) ∧
    ∀ (k : ℕ) (v : Fin k → Multiplicities n) (w : Fin k → ℝ),
      Representation p v w → r ≤ k

def InSimplex {n : ℕ} (v : Fin 5 → Multiplicities n) (p : Multiplicities n) : Prop :=
  ∃ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i) ∧ Combines p v w

def InSimplexInterior {n : ℕ} (v : Fin 5 → Multiplicities n) (p : Multiplicities n) : Prop :=
  ∃ w : Fin 5 → ℝ, (∀ i, 0 < w i) ∧ Combines p v w

def ExtraBoundaryPoint {n : ℕ} (v : Fin 5 → Multiplicities n)
    (q : Multiplicities n) : Prop :=
  IsPartition q ∧ InSimplex v q ∧ ¬ InSimplexInterior v q ∧ q ∉ Set.range v

/-- A clean simplex has the center in its relative interior and its center and
vertices exhaust its lattice points. -/
def Clean {n : ℕ} (v : Fin 5 → Multiplicities n) (p : Multiplicities n) : Prop :=
  AffineIndependent ℝ (realVector ∘ v) ∧ InSimplexInterior v p ∧
    ∀ q : Multiplicities n, IsPartition q → InSimplex v q → q = p ∨ q ∈ Set.range v

private noncomputable def t21Weights : Fin 5 → ℝ :=
  ![7/21, 5/21, 4/21, 4/21, 1/21]

/-- The universal coefficient-type assertion, with the vertices allowed in any order. -/
def claim : Prop :=
  ∀ (n : ℕ) (p : Multiplicities n) (v : Fin 5 → Multiplicities n),
    0 < n → IsPartition p → ExactIndex p 5 →
    AffineIndependent ℝ (realVector ∘ v) →
    (∃ σ : Equiv.Perm (Fin 5), Representation p v (t21Weights ∘ σ)) →
    (∀ q : Multiplicities n, IsPartition q → InSimplexInterior v q → q = p) →
    ∃ (q : Multiplicities n) (j : Fin 5),
      ExtraBoundaryPoint v q ∧ Clean (Function.update v j q) p


open PartitionFiber (total partEmbedding fiber extendByZero extendByZero_apply
  extendByZero_off_range supported_partition_iff support_of_positive_combination)
open BarycentricReplacement

private theorem fiber_length : fiber.length = 11 := by decide

private def fiberVector (label : Fin 11) : Fin 8 → ℕ :=
  fiber.get (Fin.cast fiber_length.symm label)

private noncomputable def liftPoint (label : Fin 11) : Multiplicities total :=
  extendByZero partEmbedding (fiberVector label)

private theorem liftPoint_partition (label : Fin 11) : IsPartition (liftPoint label) := by
  apply (supported_partition_iff _ (extendByZero_off_range _ _)).2
  change (fun c => liftPoint label (partEmbedding c)) ∈ fiber
  have hrestrict : (fun c => liftPoint label (partEmbedding c)) = fiberVector label :=
    funext fun c => extendByZero_apply _ _ c
  rw [hrestrict]
  exact List.get_mem fiber (Fin.cast fiber_length.symm label)

private theorem supported_has_label (p : Multiplicities total) (hp : IsPartition p)
    (hs : ∀ s, s ∉ Set.range partEmbedding → p s = 0) :
    ∃ label, p = liftPoint label := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((supported_partition_iff p hs).1 hp)
  refine ⟨Fin.cast fiber_length i, funext fun s => ?_⟩
  by_cases h : s ∈ Set.range partEmbedding
  · obtain ⟨c, rfl⟩ := h
    rw [liftPoint, extendByZero_apply]
    exact congrFun hi.symm c
  · rw [hs s h, liftPoint, extendByZero_off_range _ _ _ h]

private def projectedColumn (i : Fin 5) : Fin 8 := Fin.castLE (by decide) i

private def projectedScale (i : Fin 5) : ℕ := if i = 4 then 3 else 1

/-- The projection reads the first five multiplicities and triples the fifth. -/
private noncomputable def project : (Fin total → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun v i := (projectedScale i : ℝ) * v (partEmbedding (projectedColumn i))
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem project_liftPoint (label : Fin 11) (i : Fin 5) :
    project (realVector (liftPoint label)) i = (point label i : ℝ) := by
  have h : ∀ (label : Fin 11) (i : Fin 5),
      projectedScale i * fiberVector label (projectedColumn i) = point label i := by decide
  change (projectedScale i : ℝ) *
    (extendByZero partEmbedding (fiberVector label) (partEmbedding (projectedColumn i)) : ℝ)
    = (point label i : ℝ)
  rw [extendByZero_apply]
  exact_mod_cast h label i

private theorem liftPoint_injective : Function.Injective liftPoint := by
  intro a b hab
  apply point_injective
  funext i
  have hb := project_liftPoint b i
  rw [← hab] at hb
  exact_mod_cast (project_liftPoint a i).symm.trans hb

private theorem project_combination {r : ℕ} {label : Fin 11} {v : Fin r → Fin 11}
    {w : Fin r → ℝ} (h : Combines (liftPoint label) (liftPoint ∘ v) w) (k : Fin 5) :
    ∑ i, w i * (point (v i) k : ℝ) = (point label k : ℝ) := by
  simp_rw [← project_liftPoint]
  change (∑ i, w i * ((projectedScale k : ℝ) *
      (liftPoint (v i) (partEmbedding (projectedColumn k)) : ℝ))) =
    (projectedScale k : ℝ) * (liftPoint label (partEmbedding (projectedColumn k)) : ℝ)
  rw [h.coordinate (partEmbedding (projectedColumn k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (projectedScale k : ℝ) *
    (w i * (liftPoint (v i) (partEmbedding (projectedColumn k)) : ℝ))
  ring

/-- The eight multiplicities are recovered from the numerator coordinates by
the same linear formula for every listed point. -/
private theorem liftPoint_coordinates (label : Fin 11) (s : Fin total) :
    (63 : ℝ) * (liftPoint label s : ℝ) =
      ∑ i, (point label i : ℝ) * (liftPoint (vertexId i) s : ℝ) := by
  by_cases h : s ∈ Set.range partEmbedding
  · obtain ⟨c, rfl⟩ := h
    have htable : ∀ (label : Fin 11) (c : Fin 8),
        63 * fiberVector label c =
          ∑ i, point label i * fiberVector (vertexId i) c := by decide
    simp only [liftPoint, extendByZero_apply]
    exact_mod_cast htable label c
  · simp only [liftPoint, extendByZero_off_range _ _ _ h, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero]

private theorem lift_combination {r : ℕ} {label : Fin 11} {v : Fin r → Fin 11}
    {w : Fin r → ℝ} (hsum : ∑ i, w i = 1)
    (h : ∀ k : Fin 5, ∑ i, w i * (point (v i) k : ℝ) = (point label k : ℝ)) :
    Combines (liftPoint label) (liftPoint ∘ v) w := by
  refine ⟨hsum, fun s => ?_⟩
  apply mul_left_cancel₀ (show (63 : ℝ) ≠ 0 by norm_num)
  change _ = (63 : ℝ) * ∑ i, w i * (liftPoint (v i) s : ℝ)
  calc
    (63 : ℝ) * (liftPoint label s : ℝ) =
        ∑ k, (∑ i, w i * (point (v i) k : ℝ)) * (liftPoint (vertexId k) s : ℝ) := by
      simp only [h, liftPoint_coordinates]
    _ = ∑ i, w i * ∑ k, (point (v i) k : ℝ) * (liftPoint (vertexId k) s : ℝ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = (63 : ℝ) * ∑ i, w i * (liftPoint (v i) s : ℝ) := by
      simp_rw [← liftPoint_coordinates, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem label_of_combination {r : ℕ} {p : Multiplicities total}
    {v : Fin r → Fin 11} {w : Fin r → ℝ} (hp : IsPartition p)
    (h : Combines p (liftPoint ∘ v) w) : ∃ label, p = liftPoint label := by
  apply supported_has_label p hp
  intro s hs
  exact_mod_cast (show (p s : ℝ) = 0 by
    simpa only [Function.comp_apply, liftPoint, extendByZero_off_range _ _ _ hs, Nat.cast_zero,
      mul_zero, Finset.sum_const_zero] using h.coordinate s)

private theorem center_representation :
    Representation (liftPoint 10) (liftPoint ∘ vertexId) t21Weights := by
  have hweights := center_weights
  refine ⟨liftPoint_injective.comp ?_, fun i => liftPoint_partition (vertexId i),
    fun i h => ?_, hweights.1, lift_combination hweights.2.1 hweights.2.2⟩
  · intro a b h
    exact Fin.ext (by simpa only [vertexId_val] using congrArg Fin.val h)
  · have hi := congrArg Fin.val (liftPoint_injective h)
    rw [vertexId_val] at hi
    exact (show i.val ≠ (10 : Fin 11).val by omega) hi

private theorem center_exactIndex : ExactIndex (liftPoint 10) 5 := by
  refine ⟨⟨liftPoint ∘ vertexId, t21Weights, center_representation⟩, ?_⟩
  intro k v w h
  have supported (j : Fin k) : ∀ s, s ∉ Set.range partEmbedding → v j s = 0 := by
    intro s hs
    exact support_of_positive_combination w v (liftPoint 10) h.positive h.combines.coordinate s
      (extendByZero_off_range _ _ _ hs) j
  choose label hlabel using fun j => supported_has_label (v j) (h.partition j) (supported j)
  have hlift : v = liftPoint ∘ label := funext hlabel
  have hinj : Function.Injective label := by
    intro a b he
    apply h.distinct
    rw [hlabel a, hlabel b, he]
  let e : Fin k ↪ Fin 11 := ⟨label, hinj⟩
  let labels := Finset.univ.map e
  let weights := Function.extend label w (fun _ => 0)
  have hbound : 5 ≤ labels.card := by
    apply index_five_lower_bound labels weights
    · intro hx
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx
      exact h.other j ((hlabel j).trans (congrArg liftPoint hj))
    · intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
      change 0 ≤ weights (label j)
      rw [show weights (label j) = w j from hinj.extend_apply _ _ _]
      exact (h.positive j).le
    · intro i
      rw [Finset.sum_map]
      simp only [e, Function.Embedding.coeFn_mk, weights, hinj.extend_apply]
      exact project_combination (hlift ▸ h.combines) i
  simpa only [labels, Finset.card_map, Finset.card_univ, Fintype.card_fin] using hbound

private theorem original_affineIndependent :
    AffineIndependent ℝ (realVector ∘ (liftPoint ∘ vertexId)) := by
  apply AffineIndependent.of_comp project.toAffineMap
  have he : project.toAffineMap ∘ (realVector ∘ (liftPoint ∘ vertexId)) =
      (fun i : Fin 5 => fun j : Fin 5 => (point (vertexId i) j : ℝ)) :=
    funext fun i => funext fun j => project_liftPoint (vertexId i) j
  rw [he]
  exact vertices_affineIndependent

private theorem unique_original_interior (q : Multiplicities total) (hq : IsPartition q)
    (h : InSimplexInterior (liftPoint ∘ vertexId) q) : q = liftPoint 10 := by
  obtain ⟨w, hw, hcomb⟩ := h
  obtain ⟨label, rfl⟩ := label_of_combination hq hcomb
  have hpos (k : Fin 5) : 0 < point label k := by
    have he := project_combination hcomb k
    simp only [vertex_point, Nat.cast_ite, Nat.cast_zero, Nat.cast_ofNat, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    exact_mod_cast (show (0 : ℝ) < (point label k : ℝ) from
      he ▸ mul_pos (hw k) (by norm_num))
  rw [(interior_iff_center label).1 hpos]

/-- An exact-index-five partition with type-t21 weights for which every
one-vertex replacement containing the center still has another lattice point. -/
theorem result : ¬ claim := by
  intro universal
  obtain ⟨q, j, hboundary, hclean⟩ :=
    universal total (liftPoint 10) (liftPoint ∘ vertexId) (by decide)
      (liftPoint_partition 10) center_exactIndex original_affineIndependent
      ⟨Equiv.refl _, center_representation⟩ unique_original_interior
  obtain ⟨w, _, hcomb⟩ := hboundary.2.1
  obtain ⟨z, rfl⟩ := label_of_combination hboundary.1 hcomb
  have hz : 5 ≤ z.val := by
    by_contra! h
    let i : Fin 5 := ⟨z.val, h⟩
    have hi : vertexId i = z := Fin.ext (vertexId_val i)
    exact hboundary.2.2.2 ⟨i, congrArg liftPoint hi⟩
  have hzx : z ≠ 10 := by
    intro he
    subst z
    exact hboundary.2.2.1 ⟨t21Weights, center_representation.positive,
      center_representation.combines⟩
  have hreplace : Function.update (liftPoint ∘ vertexId) j (liftPoint z) =
      liftPoint ∘ replaceVertex z j := by
    funext i
    by_cases hi : i = j <;> simp [replaceVertex, hi]
  rw [hreplace] at hclean
  obtain ⟨u, hu, hcenter⟩ := hclean.2.1
  obtain ⟨p, hp, hnotVertex, a, ha, hasum, hcoord⟩ :=
    replacement_obstruction z j hz hzx u (fun i => (hu i).le) hcenter.normalized
      (project_combination hcenter)
  rcases hclean.2.2 (liftPoint p) (liftPoint_partition p)
    ⟨a, ha, lift_combination hasum hcoord⟩ with he | ⟨i, hi⟩
  · exact hp (liftPoint_injective he)
  · exact hnotVertex i (liftPoint_injective hi.symm)

end D5.S3.Combinatorics.Partitions.ShlykCleanReduction.OneStepReduction
