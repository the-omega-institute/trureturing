/- GID: D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/BinaryDotProductGap
   mirror-E: none(waiver:finite-graph-construction)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Rank]
   utility: none
   digest: Binary kernel supports and a real rank obstruction for a seventeen-vertex graph. -/

import D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
import D5.S3.Combinatorics.Graph.FullSpark.PatternRealization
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
    let K := LinearMap.ker binaryAdjacency.mulVecLin
    Module.finrank (ZMod 2) K = 11 := by
  change Module.finrank (ZMod 2) (LinearMap.ker binaryAdjacency.mulVecLin) = 11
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

private theorem unit_incidence (i j : Fin 3) :
    incidence (unitIndex i) (original (unitIndex j)) = 1 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem copy_incidence (i j : Fin 3) :
    incidence (unitIndex i) (copyIndex j) = 1 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem pair_transfer {a b c d x y u v : ℝ}
    (ha : a ≠ 0) (hy : y ≠ 0)
    (h₁ : a * x + b * y = 0) (h₂ : a * u + b * v = 0) (h₃ : c * x + d * y = 0) :
    c * u + d * v = 0 := by
  have h : (a * y) * (c * u + d * v) = 0 := by
    linear_combination c * y * h₂ - c * v * h₁ + a * v * h₃
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha hy)

private theorem fano_rank (B : Matrix (Fin 7) (Fin 7) ℝ)
    (hB : ∀ i j, B i j ≠ 0 ↔ incidence j (original i) = 1) : 4 ≤ B.rank := by
  by_contra! hlow
  let R := LinearMap.range B.mulVecLin
  let project : R →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun k => (LinearMap.proj (R := ℝ) (unitIndex k)).comp R.subtype
  have column_mem (j : Fin 7) : B.col j ∈ R := by
    change B.col j ∈ LinearMap.range B.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  let pivot (k : Fin 3) : R := ⟨B.col (unitIndex k), column_mem _⟩
  let d (k : Fin 3) := B (unitIndex k) (unitIndex k)
  have hd (k : Fin 3) : d k ≠ 0 :=
    (hB _ _).mpr ((unit_incidence k k).mpr rfl)
  have hdiag (i j : Fin 3) (h : i ≠ j) : B (unitIndex i) (unitIndex j) = 0 := by
    by_contra hn
    exact h ((unit_incidence j i).mp ((hB _ _).mp hn)).symm
  let interpolate (v : Fin 3 → ℝ) : R := ∑ k, (v k / d k) • pivot k
  have hproject (v : Fin 3 → ℝ) : project (interpolate v) = v := by
    funext i
    simp only [interpolate, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ k, (v k / d k) * B (unitIndex i) (unitIndex k) = v i
    rw [Finset.sum_eq_single i, ← show d i = B (unitIndex i) (unitIndex i) from rfl]
    · exact div_mul_cancel₀ _ (hd i)
    · intro k _ hk
      rw [hdiag i k (Ne.symm hk), mul_zero]
    · simp
  have hs : Function.Surjective project := fun v => ⟨interpolate v, hproject v⟩
  have htarget : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hdim : Module.finrank ℝ R = Module.finrank ℝ (Fin 3 → ℝ) := by
    have hle := LinearMap.finrank_le_finrank_of_surjective hs
    change Module.finrank ℝ (Fin 3 → ℝ) ≤ B.rank at hle
    change B.rank = Module.finrank ℝ (Fin 3 → ℝ)
    omega
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  let a (k : Fin 3) (j : Fin 7) := B (unitIndex k) j / d k
  have a_nonzero (k : Fin 3) (j : Fin 7)
      (h : incidence j (original (unitIndex k)) = 1) : a k j ≠ 0 :=
    div_ne_zero ((hB _ _).mpr h) (hd k)
  have factor (i j : Fin 7) : B i j = ∑ k, B i (unitIndex k) * a k j := by
    let b : R := ⟨B.col j, column_mem j⟩
    have heq := hi (hproject (project b))
    have hvalue := congrArg (fun x : R => x.val i) heq
    simpa [a, b, interpolate, project, pivot, Matrix.col, mul_comm] using hvalue.symm
  have zero_entry (i j : Fin 7) (h : incidence j (original i) ≠ 1) : B i j = 0 := by
    by_contra hn
    exact h ((hB i j).mp hn)
  have za : a 2 2 = 0 := by
    change B 3 2 / d 2 = 0
    rw [zero_entry 3 2 (by decide), zero_div]
  have zb : a 1 4 = 0 := by
    change B 1 4 / d 1 = 0
    rw [zero_entry 1 4 (by decide), zero_div]
  have zc : a 0 5 = 0 := by
    change B 0 5 / d 0 = 0
    rw [zero_entry 0 5 (by decide), zero_div]
  -- A two-coordinate column and the corresponding part of column seven
  -- satisfy the same zero equation on each of the three pair rows.
  have h₁₂ : B 6 0 * a 0 6 + B 6 1 * a 1 6 = 0 := by
    apply pair_transfer ((hB 2 0).mpr (by decide))
      (a_nonzero 1 2 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, za, zero_entry 2 3 (by decide)] using
        (factor 2 2).symm.trans (zero_entry 2 2 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, zero_entry 2 3 (by decide)] using
        (factor 2 6).symm.trans (zero_entry 2 6 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, za] using
        (factor 6 2).symm.trans (zero_entry 6 2 (by decide))
  have h₁₃ : B 6 0 * a 0 6 + B 6 3 * a 2 6 = 0 := by
    apply pair_transfer ((hB 4 0).mpr (by decide))
      (a_nonzero 2 4 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, zb, zero_entry 4 1 (by decide)] using
        (factor 4 4).symm.trans (zero_entry 4 4 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, zero_entry 4 1 (by decide)] using
        (factor 4 6).symm.trans (zero_entry 4 6 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, zb] using
        (factor 6 4).symm.trans (zero_entry 6 4 (by decide))
  have h₂₃ : B 6 1 * a 1 6 + B 6 3 * a 2 6 = 0 := by
    apply pair_transfer ((hB 5 1).mpr (by decide))
      (a_nonzero 2 5 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, zc, zero_entry 5 0 (by decide)] using
        (factor 5 5).symm.trans (zero_entry 5 5 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, zero_entry 5 0 (by decide)] using
        (factor 5 6).symm.trans (zero_entry 5 6 (by decide))
    · simpa [Fin.sum_univ_three, unitIndex, zc] using
        (factor 6 5).symm.trans (zero_entry 6 5 (by decide))
  have hbad : B 6 0 * a 0 6 = 0 := by
    linear_combination (h₁₂ + h₁₃ - h₂₃) / 2
  exact mul_ne_zero ((hB 6 0).mpr (by decide))
    (a_nonzero 0 6 (by decide)) hbad

private theorem rank_block_lower (B : Matrix (Fin 7) (Fin 7) ℝ)
    (C : Matrix (Fin 3) (Fin 7) ℝ) (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) :
    B.rank + 3 ≤ (Matrix.fromBlocks B 0 C (Matrix.diagonal d)).rank := by
  let M := Matrix.fromBlocks B 0 C (Matrix.diagonal d)
  let K := LinearMap.ker M.mulVecLin
  have blocks (x : K) :
      Sum.elim (B *ᵥ (x.val ∘ Sum.inl))
        (C *ᵥ (x.val ∘ Sum.inl) + Matrix.diagonal d *ᵥ (x.val ∘ Sum.inr)) = 0 := by
    have hx : M *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    simpa [M, Matrix.fromBlocks_mulVec] using hx
  let restrict : K →ₗ[ℝ] (Fin 7 → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj (R := ℝ) (Sum.inl i)).comp K.subtype
  let project : K →ₗ[ℝ] LinearMap.ker B.mulVecLin :=
    restrict.codRestrict _ (fun x => LinearMap.mem_ker.mpr (funext fun i =>
      congrFun (blocks x) (Sum.inl i)))
  have hi : Function.Injective project := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hleft : x.val ∘ Sum.inl = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun hleft i
    | inr i =>
        have h := congrFun (blocks x) (Sum.inr i)
        have hr : d i * x.val (Sum.inr i) = 0 := by
          simpa [hleft, Matrix.mulVec_diagonal] using h
        exact (mul_eq_zero.mp hr).resolve_left (hd i)
  have hker := LinearMap.finrank_le_finrank_of_injective hi
  have hM := M.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℝ K = _ at hM
  change B.rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) = _ at hB
  simp at hM hB
  change B.rank + 3 ≤ M.rank
  omega

/-- Every real matrix with the graph's off-diagonal support has rank at least seven. -/
theorem graph_pattern_rank_lower_bound (A : Matrix Vertex Vertex ℝ)
    (hA : D5.FullSpark.HasGraphPattern graph ℝ A) : 7 ≤ A.rank := by
  let row (i : Fin 7) : Vertex := .inr (original i)
  let point (i : Fin 7) : Vertex := .inl i
  let unitPoint (i : Fin 3) : Vertex := point (unitIndex i)
  let copy (i : Fin 3) : Vertex := .inr (copyIndex i)
  let B := A.submatrix row point
  let C := A.submatrix unitPoint point
  let d (i : Fin 3) := A (unitPoint i) (copy i)
  have hB : 4 ≤ B.rank := fano_rank B (fun i j => hA _ _ (by simp [row, point]))
  have hd (i : Fin 3) : d i ≠ 0 :=
    (hA _ _ (by simp [unitPoint, point, copy])).mpr ((copy_incidence i i).mpr rfl)
  have hsep (i : Fin 7) (j : Fin 3) : row i ≠ copy j := by
    intro h
    have hv := congrArg Fin.val (Sum.inr.inj h)
    change i.val = 7 + j.val at hv
    omega
  have hsub : A.submatrix (Sum.elim row unitPoint) (Sum.elim point copy) =
      Matrix.fromBlocks B 0 C (Matrix.diagonal d) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · change A (row i) (copy j) = 0
      by_contra h
      exact zero_ne_one ((hA _ _ (hsep i j)).mp h)
    · rfl
    · change A (unitPoint i) (copy j) = Matrix.diagonal d i j
      by_cases hij : i = j
      · subst j
        exact (Matrix.diagonal_apply_eq d i).symm
      · rw [Matrix.diagonal_apply_ne d hij]
        by_contra h
        exact hij ((copy_incidence i j).mp ((hA _ _ (by simp [unitPoint, point, copy])).mp h))
  have h := Matrix.rank_submatrix_le A (Sum.elim row unitPoint) (Sum.elim point copy)
  rw [hsub] at h
  have hm := (rank_block_lower B C d hd).trans h
  omega

/-- A compatible fort collection whose every hitting set is larger than every pattern nullity. -/
theorem strict_gap :
    ∃ (G : SimpleGraph Vertex) (C : Finset (Finset Vertex)),
      C ⊆ forts G ∧ IsCompatible C ∧
        ∀ (A : Matrix Vertex Vertex ℝ) (H : Finset Vertex),
          D5.FullSpark.HasGraphPattern G ℝ A → (∀ F ∈ C, (H ∩ F).Nonempty) →
            Module.finrank ℝ (LinearMap.ker A.mulVecLin) < H.card := by
  refine ⟨graph, kernelForts, kernel_forts_compatible.1, kernel_forts_compatible.2, ?_⟩
  intro A H hA hH
  have hr := graph_pattern_rank_lower_bound A hA
  have ht := kernel_forts_hitting_lower_bound H hH
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = _ at hd
  simp at hd
  omega

end D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
