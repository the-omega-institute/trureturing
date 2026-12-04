/- GID: D5/S3/Combinatorics/Graph/Incidence/ResidualCycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Incidence/ResidualCycle
   mirror-E: none(waiver:symbolic-incidence-field-residual)
   anchors: []
   utility: none
   digest: Arbitrary edge-block projection is the literal contraction of multigraph incidence with equal fibres. -/

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.Graph.Incidence.ResidualCycle

section Graph
variable {K V C E : Type*} [Field K] [Fintype V] [DecidableEq V] [DecidableEq C]

def vertexDiff (u v : V) : V → K := Pi.single u 1 - Pi.single v 1

def edgeSpan (u v : E → V) : Submodule K (V → K) :=
  Submodule.span K (Set.range (fun e => vertexDiff (K := K) (u e) (v e)))

def componentSum (c : V → C) (b : V → K) (k : C) : K :=
  ∑ x ∈ Finset.univ.filter (fun x => c x = k), b x

theorem componentSum_diff_total (c : V → C) (u v : V) (k : C) :
    componentSum c (vertexDiff (K := K) u v) k = vertexDiff (K := K) (c u) (c v) k := by
  unfold componentSum vertexDiff
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  simp [Pi.single_apply, eq_comm]

theorem componentSum_diff (c : V → C) (u v : V) (h : c u = c v) (k : C) :
    componentSum c (vertexDiff (K := K) u v) k = 0 := by
  unfold componentSum vertexDiff
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  simp [Pi.single_apply, h, eq_comm]

inductive EdgeRoute (u v : E → V) : V → V → Prop
  | refl (x) : EdgeRoute u v x x
  | step (e) : EdgeRoute u v (u e) (v e)
  | back (e) : EdgeRoute u v (v e) (u e)
  | trans {x y z} : EdgeRoute u v x y → EdgeRoute u v y z → EdgeRoute u v x z

omit [Fintype V] in
theorem difference_mem_of_route {u v : E → V} {x y : V} (h : EdgeRoute u v x y) :
    vertexDiff (K := K) x y ∈ edgeSpan (K := K) u v := by
  induction h with
  | refl x => simp [vertexDiff]
  | step e => exact Submodule.subset_span ⟨e, rfl⟩
  | back e =>
    have hh : vertexDiff (K := K) (u e) (v e) ∈ edgeSpan (K := K) u v :=
      Submodule.subset_span ⟨e, rfl⟩
    convert (edgeSpan (K := K) u v).neg_mem hh using 1
    ext w
    simp [vertexDiff, sub_eq_add_neg, add_comm]
  | @trans x y z _ _ hx hy =>
    convert (edgeSpan (K := K) u v).add_mem hx hy using 1
    ext w
    simp only [vertexDiff, Pi.sub_apply, Pi.add_apply]
    ring

/-- The total-divergence constraint at contracted vertices is sufficient,
    not merely necessary: sum an explicit root-to-vertex correction inside
    each connected component of discarded edges. -/
theorem componentBalance_iff_edgeSpan (u v : E → V) (c : V → C) (root : C → V)
    (hroot : ∀ k, c (root k) = k) (he : ∀ e, c (u e) = c (v e))
    (hr : ∀ x, EdgeRoute u v x (root (c x))) (b : V → K) :
    b ∈ edgeSpan (K := K) u v ↔ ∀ k, componentSum c b k = 0 := by
  classical
  constructor
  · intro hb k
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e,rfl⟩ := hx
      exact componentSum_diff c (u e) (v e) (he e) k
    | zero => simp [componentSum]
    | add x y _ _ hx hy =>
      simp [componentSum, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx,hy,add_zero]
    | smul a x _ hx =>
      simp [componentSum] at hx ⊢
      rw [← Finset.mul_sum, hx, mul_zero]
  · intro hb
    have hh : (∑ x : V, b x • vertexDiff (K := K) x (root (c x))) ∈
        edgeSpan (K := K) u v := by
      exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _ (difference_mem_of_route (hr x)))
    have eq : (∑ x : V, b x • vertexDiff (K := K) x (root (c x))) = b := by
      ext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertexDiff, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hleft : (∑ x : V, b x * (Pi.single x 1 : V → K) w) = b w := by
        simp [Pi.single_apply]
      rw [hleft, sub_eq_self]
      by_cases hw : root (c w) = w
      · have hh (x : V) : w = root (c x) ↔ c x = c w := by
          constructor
          · intro e
            exact (hroot (c x)).symm.trans (congrArg c e.symm)
          · intro e
            rw [e,hw]
        simpa [componentSum, Finset.sum_filter, Pi.single_apply, hh] using hb (c w)
      · have hh (x : V) : w ≠ root (c x) := by
          intro e
          apply hw
          rw [e, hroot]
        simp [hh]
    rwa [eq] at hh
end Graph

section Linear
variable {K U X W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X] [AddCommGroup W] [Module K W]

/-- The restriction of a zero boundary to retained coordinates forgets exactly
    the subgroup of boundary vectors carried by the dropped coordinates. -/
theorem residualOfBoundary (A : U →ₗ[K] W) (B : X →ₗ[K] W) (u : U) :
    (∃ x, A u + B x = 0) ↔ A u ∈ LinearMap.range B := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨-x, ?_⟩
    rw [map_neg, ← neg_eq_of_add_eq_zero_right h, neg_neg]
  · rintro ⟨x,h⟩
    exact ⟨-x, by rw [map_neg,h,add_neg_cancel]⟩

/-- Every allowed projected flow has literally the same number of lifts:
    its fibre is a translate of the cycle space supported on discarded coordinates. -/
def compensateFibre (A : U →ₗ[K] W) (B : X →ₗ[K] W) (u : U)
    (x₀ : X) (hx : A u + B x₀ = 0) :
    LinearMap.ker B ≃ {x : X // A u + B x = 0} where
  toFun y := ⟨x₀ + y.val, by rw [map_add, ← add_assoc, hx, LinearMap.mem_ker.mp y.property, zero_add]⟩
  invFun x := ⟨x.val - x₀, by
    rw [LinearMap.mem_ker, map_sub]
    have h1 := x.property
    exact sub_eq_zero.mpr (add_left_cancel (h1.trans hx.symm))⟩
  left_inv y := Subtype.ext (add_sub_cancel_left x₀ y.val)
  right_inv y := by
    apply Subtype.ext
    change x₀ + (y.val - x₀) = y.val
    rw [add_comm, sub_add_cancel]

theorem compensateFibre_count (A : U →ₗ[K] W) (B : X →ₗ[K] W) (u : U)
    (x₀ : X) (hx : A u + B x₀ = 0) :
    Nat.card {x : X // A u + B x = 0} = Nat.card (LinearMap.ker B) :=
  (Nat.card_congr (compensateFibre A B u x₀ hx)).symm
end Linear

section Incidence
variable {K V C E F : Type*} [Field K] [DecidableEq V] [Fintype V] [DecidableEq C]
  [Fintype E] [DecidableEq E] [Fintype F]

/-- Multigraph boundary from actual indexed endpoints; loops and parallel
    edges are preserved, not identified by a simple-graph quotient. -/
def boundary {A : Type*} [Fintype A] (u v : A → V) : (A → K) →ₗ[K] (V → K) :=
  ∑ e : A, (LinearMap.proj e).smulRight (vertexDiff (K := K) (u e) (v e))

omit [Fintype V] in
theorem boundary_apply {A : Type*} [Fintype A] (u v : A → V) (x : A → K) :
    boundary u v x = ∑ e : A, x e • vertexDiff (K := K) (u e) (v e) := by
  simp [boundary]

omit [Fintype V] in
theorem range_boundary (u v : E → V) :
    LinearMap.range (boundary (K := K) u v) = edgeSpan (K := K) u v := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [boundary_apply]
    exact Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    refine ⟨Pi.single e 1, ?_⟩
    simp [boundary_apply, Pi.single_apply]

theorem componentSum_boundary (a b : F → V) (c : V → C) (z : F → K) (k : C) :
    componentSum c (boundary a b z) k = boundary (c ∘ a) (c ∘ b) z k := by
  rw [boundary_apply (c ∘ a) (c ∘ b)]
  simp only [boundary_apply, componentSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  exact congrArg (z e * ·) (componentSum_diff_total c (a e) (b e) k)

/-- On retained edges the graph's zero-divergence vectors project exactly to
    the zero-divergence equations at the contracted vertices, with equal
    numbers of lifts at every projected vector (even when dropped edges
    contain cycles or surviving edges become loops). -/
theorem contraction_residual_law (u v : E → V) (a b : F → V)
    (c : V → C) (root : C → V) (hroot : ∀ k, c (root k) = k)
    (he : ∀ e, c (u e) = c (v e)) (hr : ∀ x, EdgeRoute u v x (root (c x)))
    (z : F → K) :
    ((∃ x, boundary a b z + boundary u v x = 0) ↔
      boundary (c ∘ a) (c ∘ b) z = 0) ∧
    ((∃ x, boundary a b z + boundary u v x = 0) →
      Nat.card {x // boundary a b z + boundary u v x = 0} =
        Nat.card (LinearMap.ker (boundary (K := K) u v))) := by
  constructor
  · rw [residualOfBoundary, range_boundary]
    rw [componentBalance_iff_edgeSpan u v c root hroot he hr _]
    simp only [componentSum_boundary, funext_iff, Pi.zero_apply]
  · rintro ⟨x,hx⟩
    exact compensateFibre_count (boundary a b) (boundary u v) z x hx
end Incidence
end D5.S3.Combinatorics.Graph.Incidence.ResidualCycle
