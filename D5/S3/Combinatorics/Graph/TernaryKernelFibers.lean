/- GID: D5/S3/Combinatorics/Graph/TernaryKernelFibers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TernaryKernelFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.AdjMatrix]
   utility: none
   digest: Equal neighborhood counts characterize ternary bases of real adjacency kernels. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-! Equal-image subset exchanges for rectangular real matrices and finite simple graphs. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.TernaryKernelFibers

variable {R C : Type*} [Fintype C]

/-- Every coordinate belongs to the alphabet of a ternary basis. -/
def IsTernary (z : C → ℝ) : Prop :=
  ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1

/-- The real kernel has a basis whose vectors are ternary. -/
def HasTernaryBasis (L : (C → ℝ) →ₗ[ℝ] (R → ℝ)) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ (LinearMap.ker L)), ∀ i, IsTernary (b i).1

/-- The submodule of the kernel spanned by its ternary vectors. -/
def ternarySpan (L : (C → ℝ) →ₗ[ℝ] (R → ℝ)) : Submodule ℝ (LinearMap.ker L) :=
  Submodule.span ℝ {z | IsTernary z.1}

/-- The number of kernel dimensions missing from the span of ternary directions. -/
noncomputable def defect (L : (C → ℝ) →ₗ[ℝ] (R → ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.ker L) - Module.finrank ℝ (ternarySpan L)

/-- The ternary vectors contain a basis exactly when their span fills the kernel. -/
theorem hasTernaryBasis_iff_span_eq_top (L : (C → ℝ) →ₗ[ℝ] (R → ℝ)) :
    HasTernaryBasis L ↔ ternarySpan L = ⊤ := by
  classical
  constructor
  · rintro ⟨n, b, hb⟩
    rw [eq_top_iff, ← b.span_eq]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hb i)
  · intro h
    obtain ⟨s, hs, hspan, hind⟩ :=
      exists_linearIndependent ℝ {z : LinearMap.ker L | IsTernary z.1}
    have hb : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → LinearMap.ker L)) := by
      rw [Subtype.range_coe, hspan]
      exact h.ge
    let b := Module.Basis.mk hind hb
    have : Finite s := hind.finite_of_isNoetherian
    let : Fintype s := Fintype.ofFinite s
    let e := Fintype.equivFin s
    refine ⟨Fintype.card s, b.reindex e, fun i => ?_⟩
    simpa [b] using hs (e.symm i).property

/-- The real indicator of a finite subset. -/
def indicator [DecidableEq C] (S : Finset C) : C → ℝ :=
  fun i => if i ∈ S then 1 else 0

section

variable [DecidableEq C]

/-- Kernel vectors that are differences between indicators of equal-image subsets. -/
def fiberDirections (L : (C → ℝ) →ₗ[ℝ] (R → ℝ)) : Set (LinearMap.ker L) :=
  {z | ∃ S T : Finset C, L (indicator S) = L (indicator T) ∧
    z.1 = indicator S - indicator T}

/-- The two sign supports of a ternary kernel vector lie in the same image fiber.
Conversely, every equal-image difference is a ternary kernel vector. -/
private theorem fiberDirections_eq (L : (C → ℝ) →ₗ[ℝ] (R → ℝ)) :
    fiberDirections L = {z | IsTernary z.1} := by
  classical
  ext z
  constructor
  · rintro ⟨S, T, _, hz⟩ i
    rw [hz]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      norm_num [indicator, hS, hT]
  · intro hz
    let S := Finset.univ.filter fun i => z.1 i = 1
    let T := Finset.univ.filter fun i => z.1 i = -1
    have hd : z.1 = indicator S - indicator T := by
      funext i
      change z.1 i = indicator S i - indicator T i
      rcases hz i with hi | hi | hi <;> norm_num [indicator, S, T, hi]
    refine ⟨S, T, ?_, hd⟩
    have hk := LinearMap.mem_ker.mp z.2
    rwa [hd, map_sub, sub_eq_zero] at hk

/-- The rectangular criterion holds for every real matrix with finite row and column types. -/
theorem hasTernaryBasis_iff_fiberDirections {R : Type*} [Fintype R] (A : Matrix R C ℝ) :
    HasTernaryBasis A.mulVecLin ↔
      Submodule.span ℝ (fiberDirections A.mulVecLin) = ⊤ := by
  rw [hasTernaryBasis_iff_span_eq_top, fiberDirections_eq, ternarySpan]

variable (G : SimpleGraph C) [DecidableRel G.Adj]

/-- The indicator image is the vector of neighborhood counts. -/
private theorem adjMatrix_indicator (S : Finset C) (v : C) :
    (G.adjMatrix ℝ).mulVecLin (indicator S) v = ((G.neighborFinset v ∩ S).card : ℝ) := by
  rw [Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply]
  simp [indicator]

/-- The adjacency kernel has a ternary basis exactly when the differences of subsets
with identical neighborhood counts at every vertex span the kernel. -/
theorem hasTernaryBasis_iff_neighborCounts :
    HasTernaryBasis (G.adjMatrix ℝ).mulVecLin ↔
      Submodule.span ℝ {z : LinearMap.ker (G.adjMatrix ℝ).mulVecLin |
        ∃ S T : Finset C,
          (∀ v, (G.neighborFinset v ∩ S).card = (G.neighborFinset v ∩ T).card) ∧
          z.1 = indicator S - indicator T} = ⊤ := by
  rw [hasTernaryBasis_iff_fiberDirections]
  have h (S T : Finset C) :
      (G.adjMatrix ℝ).mulVecLin (indicator S) = (G.adjMatrix ℝ).mulVecLin (indicator T) ↔
        ∀ v, (G.neighborFinset v ∩ S).card = (G.neighborFinset v ∩ T).card := by
    simp only [funext_iff, adjMatrix_indicator, Nat.cast_inj]
  simp only [fiberDirections, h]

end

end D5.S3.Combinatorics.Graph.TernaryKernelFibers
