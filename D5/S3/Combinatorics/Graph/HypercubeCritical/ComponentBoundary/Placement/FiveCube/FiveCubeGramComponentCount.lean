/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeGramComponentCount
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Matrix.Block]
   utility: none
   digest: Coordinate evaluation in the contributing blocks bounds Gram multiplicity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubePositiveGram
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite

namespace FiveCubeGramComponentCount

open scoped BigOperators Matrix

variable {R T : Type*} [Fintype R] [DecidableEq T]
variable {K : Matrix R R ℝ} {f : R → T} {μ : ℝ}

/-- A label contributes if its principal block has a nonzero eigenvector at `μ`. -/
def Contributes (K : Matrix R R ℝ) (f : R → T) (μ : ℝ) (t : T) : Prop :=
  ∃ x : {i // f i = t} → ℝ, x ≠ 0 ∧ K.toSquareBlock f t *ᵥ x = μ • x

private theorem restrict_eigenvector
    (hblock : ∀ i j, f i ≠ f j → K i j = 0)
    {x : R → ℝ} (hx : K *ᵥ x = μ • x) (t : T) :
    K.toSquareBlock f t *ᵥ (fun i => x i.val) = μ • (fun i => x i.val) := by
  funext i
  change (∑ j : {j // f j = t}, K i.val j.val * x j.val) = μ • x i.val
  calc
    (∑ j : {j // f j = t}, K i.val j.val * x j.val) =
        ∑ j ∈ Finset.univ.filter (fun j => f j = t), K i.val j * x j :=
      (Finset.sum_subtype (p := fun j => f j = t) _ (by simp)
        (fun j => K i.val j * x j)).symm
    _ = ∑ j, K i.val j * x j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hjout
      have hne : f i.val ≠ f j := by
        intro h
        exact hjout (Finset.mem_filter.mpr ⟨hj, h.symm.trans i.property⟩)
      rw [hblock i.val j hne, zero_mul]
    _ = μ • x i.val := by
      simpa only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply] using congrFun hx i.val

variable [DecidableEq R]

theorem posSemidef_block
    (hPSD : (μ • (1 : Matrix R R ℝ) - K).PosSemidef) (t : T) :
    (μ • (1 : Matrix {i // f i = t} {i // f i = t} ℝ) - K.toSquareBlock f t).PosSemidef := by
  let W := {i // f i = t}
  have h := hPSD.submatrix (Subtype.val : W → R)
  have hEq : (μ • (1 : Matrix R R ℝ) - K).submatrix
      (Subtype.val : W → R) (Subtype.val : W → R) =
        μ • (1 : Matrix W W ℝ) - K.toSquareBlock f t := by
    ext i j
    change μ * (1 : Matrix R R ℝ) i.val j.val - K i.val j.val =
      μ * (1 : Matrix W W ℝ) i j - K i.val j.val
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  rwa [hEq] at h

/-- One coordinate evaluation per contributing block detects the global eigenspace. -/
theorem finrank_eigenspace_le_card_contributing [Fintype T]
    (hK : ∀ i j, 0 ≤ K i j) (hPSD : (μ • (1 : Matrix R R ℝ) - K).PosSemidef)
    (hblock : ∀ i j, f i ≠ f j → K i j = 0)
    (hreach : ∀ t (i j : {i // f i = t}),
      Relation.ReflTransGen (fun a b => 0 < K a.val b.val) i j) :
    Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) ≤
      Nat.card {t // Contributes K f μ t} := by
  classical
  have hnonempty (t : {t // Contributes K f μ t}) : Nonempty {i // f i = t.val} := by
    obtain ⟨x, hx, _⟩ := t.property
    by_contra h
    apply hx
    funext i
    exact (h ⟨i⟩).elim
  let coordinate (t : {t // Contributes K f μ t}) : {i // f i = t.val} :=
    Classical.choice (hnonempty t)
  let evaluate : Module.End.eigenspace K.mulVecLin μ →ₗ[ℝ]
      ({t // Contributes K f μ t} → ℝ) :=
    LinearMap.pi fun t => (LinearMap.proj (coordinate t).val : (R → ℝ) →ₗ[ℝ] ℝ).domRestrict _
  have hinjective : Function.Injective evaluate := by
    apply (injective_iff_map_eq_zero evaluate).mpr
    intro x hxzero
    have hx : K *ᵥ (x : R → ℝ) = μ • (x : R → ℝ) := by
      simpa only [Matrix.mulVecLin_apply] using Module.End.mem_eigenspace_iff.mp x.property
    apply Subtype.ext
    change (x : R → ℝ) = (0 : R → ℝ)
    funext i
    let y : {j // f j = f i} → ℝ := fun j => (x : R → ℝ) j.val
    have hy : K.toSquareBlock f (f i) *ᵥ y = μ • y := restrict_eigenvector hblock hx (f i)
    by_cases hi : Contributes K f μ (f i)
    · let t : {t // Contributes K f μ t} := ⟨f i, hi⟩
      have hzero : y (coordinate t) = 0 := congrFun hxzero t
      exact FiveCubePositiveGram.eq_zero_of_pos_path
        (K := K.toSquareBlock f (f i)) (x := y)
        (i := coordinate t) (j := ⟨i, rfl⟩)
        (fun a b => hK a.val b.val) (posSemidef_block (f := f) hPSD (f i)) hy
        (hreach (f i) (coordinate t) ⟨i, rfl⟩) hzero
    · have hyzero : y = 0 := by
        by_contra h
        exact hi ⟨y, h, hy⟩
      exact congrFun hyzero ⟨i, rfl⟩
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective hinjective

private theorem sum_card_label_fibers_le_card {U : Type*} [Fintype U]
    (label : U → T) (s : Finset T) :
    (∑ t ∈ s, Fintype.card {i // label i = t}) ≤ Fintype.card U := by
  simp_rw [Fintype.card_subtype]
  rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ s label]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- A left label map `g` partitions the left shore. Counting both labelled shores
over the contributing blocks gives the dimension budget for the five-cube cap. -/
theorem ten_mul_finrank_eigenspace_le_card_add [Fintype T] {L : Type*} [Fintype L] (g : L → T)
    (hK : ∀ i j, 0 ≤ K i j) (hPSD : (μ • (1 : Matrix R R ℝ) - K).PosSemidef)
    (hblock : ∀ i j, f i ≠ f j → K i j = 0)
    (hreach : ∀ t (i j : {i // f i = t}),
      Relation.ReflTransGen (fun a b => 0 < K a.val b.val) i j)
    (hten : ∀ t, Contributes K f μ t →
      10 ≤ Fintype.card {i // g i = t} + Fintype.card {i // f i = t}) :
    10 * Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) ≤
      Fintype.card L + Fintype.card R := by
  classical
  let s := Finset.univ.filter (Contributes K f μ)
  have hcard : Nat.card {t // Contributes K f μ t} = s.card := by
    simpa only [s, Nat.card_eq_fintype_card] using Fintype.card_subtype (Contributes K f μ)
  calc
    10 * Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) ≤
        10 * Nat.card {t // Contributes K f μ t} :=
      Nat.mul_le_mul_left 10 (finrank_eigenspace_le_card_contributing hK hPSD hblock hreach)
    _ = ∑ _t ∈ s, (10 : ℕ) := by
      rw [hcard, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm 10]
    _ ≤ ∑ t ∈ s, (Fintype.card {i // g i = t} + Fintype.card {i // f i = t}) := by
      exact Finset.sum_le_sum fun t ht => hten t (Finset.mem_filter.mp ht).2
    _ ≤ Fintype.card L + Fintype.card R := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (sum_card_label_fibers_le_card g s) (sum_card_label_fibers_le_card f s)

end FiveCubeGramComponentCount
