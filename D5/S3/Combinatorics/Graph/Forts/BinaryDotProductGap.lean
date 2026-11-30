/- GID: D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/BinaryDotProductGap
   mirror-E: none(waiver:finite-graph-construction)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Rank]
   utility: none
   digest: Binary kernel supports and a real rank obstruction for a seventeen-vertex graph. -/

import D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The binary dot-product graph and its fort transversal bound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap

open CompatibleCollections (forts IsCompatible)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)
open scoped BigOperators Matrix

/-- Seven points, seven original lines and three additional coordinate lines. -/
abbrev Vertex := Fin 7 ⊕ Fin 10

private def unitIndex (i : Fin 3) : Fin 7 := ![0, 1, 3] i

private def original (i : Fin 7) : Fin 10 := i.castLE (by decide)

private def copyIndex (i : Fin 3) : Fin 10 := i.natAdd 7

private def lineLabel (j : Fin 10) : ℕ :=
  if j.val < 7 then j.val + 1 else 2 ^ (j.val - 7)

private def bit (n : ℕ) (i : Fin 3) : ZMod 2 := if n.testBit i.val then 1 else 0

private def incidence (p : Fin 7) (l : Fin 10) : ZMod 2 :=
  ∑ i : Fin 3, bit (p.val + 1) i * bit (lineLabel l) i

/-- The adjacency matrix over the binary field. -/
def binaryAdjacency : Matrix Vertex Vertex (ZMod 2)
  | .inl _, .inl _ => 0
  | .inl p, .inr l => incidence p l
  | .inr l, .inl p => incidence p l
  | .inr _, .inr _ => 0

/-- The bipartite graph of binary dot products, with three additional line vertices. -/
def graph : SimpleGraph Vertex where
  Adj v w := binaryAdjacency v w = 1
  symm := ⟨by
    intro v w
    cases v <;> cases w <;> exact id⟩
  loopless := ⟨by
    intro v
    cases v <;> exact zero_ne_one⟩

private def labelMatrix : Matrix Vertex (Fin 3 ⊕ Fin 3) (ZMod 2)
  | .inl p, .inl i => bit (p.val + 1) i
  | .inr l, .inr i => bit (lineLabel l) i
  | .inl _, .inr _ | .inr _, .inl _ => 0

private def coordVertex : Fin 3 ⊕ Fin 3 → Vertex
  | .inl i => .inl (unitIndex i)
  | .inr i => .inr (original (unitIndex i))

private theorem binary_factorization :
    binaryAdjacency = labelMatrix * (labelMatrix.submatrix id Sum.swap)ᵀ := by
  ext v w
  cases v <;> cases w <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, binaryAdjacency, labelMatrix, incidence, mul_comm]

private theorem binary_coordinate_minor :
    binaryAdjacency.submatrix coordVertex (coordVertex ∘ Sum.swap) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> decide

private theorem binary_rank : binaryAdjacency.rank = 6 := by
  apply le_antisymm
  · rw [binary_factorization]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using labelMatrix.rank_le_card_width)
  · simpa [binary_coordinate_minor, Matrix.rank_one] using
      (Matrix.rank_submatrix_le binaryAdjacency coordVertex (coordVertex ∘ Sum.swap))

/-- The binary adjacency operator has an eleven-dimensional kernel. -/
theorem binary_nullity :
    Module.finrank (ZMod 2) (LinearMap.ker binaryAdjacency.mulVecLin) = 11 := by
  have h := binaryAdjacency.mulVecLin.finrank_range_add_finrank_ker
  change binaryAdjacency.rank + Module.finrank (ZMod 2)
    (LinearMap.ker binaryAdjacency.mulVecLin) = _ at h
  rw [binary_rank, Module.finrank_pi_fintype] at h
  simp at h
  omega

private abbrev BinaryKernel := LinearMap.ker binaryAdjacency.mulVecLin

private def support (x : Vertex → ZMod 2) : Finset Vertex :=
  Finset.univ.filter fun v => x v ≠ 0

private theorem mem_support (x : Vertex → ZMod 2) (v : Vertex) :
    v ∈ support x ↔ x v ≠ 0 := by simp [support]

private theorem bit_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert x
  change ∀ x : Fin 2, x ≠ (0 : ZMod 2) → x = (1 : ZMod 2)
  decide

/-- All nonzero supports of vectors in the binary adjacency kernel. -/
noncomputable def kernelForts : Finset (Finset Vertex) := by
  classical
  letI := Fintype.ofFinite BinaryKernel
  exact (Finset.univ.filter fun x : BinaryKernel => x ≠ 0).image fun x => support x.val

private theorem mem_kernelForts (F : Finset Vertex) :
    F ∈ kernelForts ↔ ∃ x : BinaryKernel, x ≠ 0 ∧ support x.val = F := by
  classical
  simp [kernelForts]

private theorem support_nonempty (x : BinaryKernel) (hx : x ≠ 0) :
    (support x.val).Nonempty := by
  by_contra! h
  apply hx
  ext v
  by_contra hv
  have hm := (mem_support x.val v).mpr hv
  simp [h] at hm

private theorem support_is_fort (x : BinaryKernel) (hx : x ≠ 0) :
    @IsFort Vertex _ (Classical.decEq Vertex) graph
      (fun _ _ => Classical.propDecidable _) (support x.val) := by
  let := Classical.decEq Vertex
  let : DecidableRel graph.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨support_nonempty x hx, fun v _ hcard => ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hz : ∑ j : Vertex, binaryAdjacency v j * x.val j = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property) v
  have hmem (j : Vertex) :
      j ∈ finiteNeighbors graph v ∩ support x.val ↔
        binaryAdjacency v j = 1 ∧ x.val j ≠ 0 := by
    simp only [Finset.mem_inter, mem_support, finiteNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  have ht (j : Vertex) (hj : j ≠ w) : binaryAdjacency v j * x.val j = 0 := by
    by_contra h
    have hm := (hmem j).mpr
      ⟨bit_eq_one (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩
    exact hj (Finset.mem_singleton.mp (hw ▸ hm))
  have hw' := (hmem w).mp (hw ▸ Finset.mem_singleton_self w)
  rw [Finset.sum_eq_single w (fun j _ hj => ht j hj) (by simp), hw'.1, bit_eq_one hw'.2] at hz
  simp at hz

private theorem support_sub_mem (x y : BinaryKernel) (v w : Vertex)
    (hvx : v ∈ support x.val) (hvy : v ∈ support y.val) (hw : w ∈ support (x - y).val) :
    w ≠ v ∧ (w ∈ support x.val ∨ w ∈ support y.val) := by
  have hd : x.val w - y.val w ≠ 0 := (mem_support _ _).mp hw
  refine ⟨fun h => ?_, ?_⟩
  · subst w
    exact hd (sub_eq_zero.mpr ((bit_eq_one ((mem_support _ _).mp hvx)).trans
      (bit_eq_one ((mem_support _ _).mp hvy)).symm))
  · rw [mem_support, mem_support]
    by_contra! h
    exact hd (by simp [h.1, h.2])

/-- The nonzero binary kernel supports form a compatible collection of forts. -/
theorem kernel_forts_compatible :
    kernelForts ⊆ forts graph ∧ IsCompatible kernelForts := by
  classical
  let := Classical.decEq Vertex
  let : DecidableRel graph.Adj := fun _ _ => Classical.propDecidable _
  use fun F hF => by
    obtain ⟨x, hx, rfl⟩ := (mem_kernelForts F).mp hF
    have h := support_is_fort x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  constructor
  · have h : 0 < Module.finrank (ZMod 2) BinaryKernel := by rw [binary_nullity]; decide
    let := Module.nontrivial_of_finrank_pos h
    obtain ⟨x, hx⟩ := exists_ne (0 : BinaryKernel)
    exact ⟨support x.val, (mem_kernelForts _).mpr ⟨x, hx, rfl⟩⟩
  · intro A hA B hB hAB v hv
    obtain ⟨x, _, rfl⟩ := (mem_kernelForts A).mp hA
    obtain ⟨y, _, rfl⟩ := (mem_kernelForts B).mp hB
    have hxy : x ≠ y := fun h => hAB (congrArg (support ∘ Subtype.val) h)
    obtain ⟨hvx, hvy⟩ := Finset.mem_inter.mp hv
    refine ⟨support (x - y).val, (mem_kernelForts _).mpr ⟨x - y, sub_ne_zero.mpr hxy, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨hne, hmem⟩ := support_sub_mem x y v w hvx hvy hw
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union.mpr hmem⟩

/-- Every vertex set meeting all of the nonzero kernel supports has size at least eleven. -/
theorem kernel_forts_hitting_lower_bound (H : Finset Vertex)
    (hits : ∀ F ∈ kernelForts, (H ∩ F).Nonempty) : 11 ≤ H.card := by
  classical
  let restrict : BinaryKernel →ₗ[ZMod 2] (H → ZMod 2) :=
    LinearMap.pi fun v => (LinearMap.proj (R := ZMod 2) (v : Vertex)).comp BinaryKernel.subtype
  have hi : Function.Injective restrict := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply le_antisymm ?_ bot_le
    intro x hx
    by_contra hn
    obtain ⟨v, hv⟩ := hits (support x.val) ((mem_kernelForts _).mpr ⟨x, hn, rfl⟩)
    obtain ⟨hvH, hvx⟩ := Finset.mem_inter.mp hv
    exact (mem_support _ _).mp hvx (congrFun (LinearMap.mem_ker.mp hx) ⟨v, hvH⟩)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa [binary_nullity, Module.finrank_pi_fintype] using h

end D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
