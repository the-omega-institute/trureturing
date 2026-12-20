/- GID: D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-preserving Hermitian Choi matrices form an affine fiber of known real dimension. -/

import D5.S3.Quantum.Entanglement.BipartiteSectorDecomposition
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.Matrix

/-! The affine dimension of the trace constraint on Hermitian Choi matrices. -/

set_option autoImplicit false

noncomputable section

namespace ChoiTracePreservingAffineDimension

open D5.S3.Quantum.Entanglement.BipartiteSectorDecomposition (hermitian_space_finrank)
open D5.S3.Quantum.Measurement.BasisMeasurementProjection (HermitianSpace)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

private theorem selfAdjoint_reindex_finrank (n : Type*) [Fintype n] :
    Module.finrank ℝ (selfAdjoint (Matrix n n ℂ)) = (Fintype.card n) ^ 2 := by
  let e := Fintype.equivFin n
  let r := Matrix.reindexLinearEquiv ℝ ℂ e e
  have maps : (selfAdjoint.submodule ℝ (Matrix n n ℂ)).map r.toLinearMap =
      HermitianSpace (Fintype.card n) := by
    ext X
    rw [Submodule.mem_map_equiv]
    change (r.symm X).IsHermitian ↔ X.IsHermitian
    rw [Matrix.symm_reindexLinearEquiv, Matrix.coe_reindexLinearEquiv]
    exact Matrix.isHermitian_reindex_iff _
  exact (r.ofSubmodules _ _ maps).finrank_eq.trans (hermitian_space_finrank _)

/-- Partial trace over the output factor in the output-first Choi convention. -/
def hermitianOutputTrace (a b : Type*) [Fintype b] :
    selfAdjoint (Matrix (b × a) (b × a) ℂ) →ₗ[ℝ] selfAdjoint (Matrix a a ℂ) where
  toFun X := ⟨X.val.traceLeft, (show X.val.IsHermitian from X.property).traceLeft⟩
  map_add' X Y := Subtype.ext (Matrix.traceLeft_add (A := X.val) (B := Y.val))
  map_smul' r X := Subtype.ext (Matrix.traceLeft_smul (A := X.val) r)

private theorem hermitianOutputTrace_surjective (a b : Type*) [Fintype b] [Nonempty b] :
    Function.Surjective (hermitianOutputTrace a b) := by
  classical
  intro Y
  let k : b := Classical.choice inferInstance
  let d : b → ℂ := fun i => if i = k then 1 else 0
  let X : Matrix (b × a) (b × a) ℂ := Matrix.kronecker (Matrix.diagonal d) Y.val
  have hd : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr (fun i => by by_cases h : i = k <;> simp [d, h])
  have hy : Y.val.IsHermitian := Y.property
  have hx : X.IsHermitian := by
    change (Matrix.kronecker (Matrix.diagonal d) Y.val).conjTranspose = _
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, hd.eq, hy.eq, X]
  refine ⟨⟨X, hx⟩, Subtype.ext ?_⟩
  ext i j
  change (∑ u : b, (Matrix.diagonal d) u u * Y.val i j) = Y.val i j
  simp [d]

/-- Every fixed output partial trace has a translation space of the indicated real dimension. -/
theorem partial_trace_fiber {a b : Type*} [Fintype a] [Fintype b] [Nonempty b]
    (target : selfAdjoint (Matrix a a ℂ)) :
    let T := hermitianOutputTrace a b
    Module.finrank ℝ (LinearMap.ker T) =
      (Fintype.card b * Fintype.card a) ^ 2 - (Fintype.card a) ^ 2 ∧
    ∃ origin : selfAdjoint (Matrix (b × a) (b × a) ℂ), T origin = target ∧
      {X | T X = target} = Set.range (fun h : LinearMap.ker T => origin + h.val) := by
  intro T
  have surjective := hermitianOutputTrace_surjective a b
  let : Module.Finite ℝ (selfAdjoint (Matrix (b × a) (b × a) ℂ)) :=
    Module.Finite.of_injective (selfAdjoint.submodule ℝ (Matrix (b × a) (b × a) ℂ)).subtype
      Subtype.val_injective
  refine ⟨?_, ?_⟩
  · have hrank := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surjective, finrank_top, selfAdjoint_reindex_finrank,
      selfAdjoint_reindex_finrank, Fintype.card_prod] at hrank
    omega
  · obtain ⟨origin, hOrigin⟩ := surjective target
    refine ⟨origin, hOrigin, ?_⟩
    ext X
    constructor
    · intro hX
      change T X = target at hX
      refine ⟨⟨X - origin, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
      · rw [map_sub, hX, hOrigin, sub_self]
      · change origin + (X - origin) = X
        abel
    · rintro ⟨h, rfl⟩
      change T (origin + h.val) = target
      rw [map_add, hOrigin, LinearMap.mem_ker.mp h.property, add_zero]

/-- The identity marginal is equivalent to preservation of the trace by a complex matrix map. -/
theorem choi_partial_trace_eq_one_iff {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] (F : MatrixMap a b ℂ) :
    F.choi_matrix.traceLeft = 1 ↔ ∀ X : Matrix a a ℂ, (F X).trace = X.trace := by
  have entry (i j : a) : F.choi_matrix.traceLeft i j =
      (F (Matrix.single i j 1)).trace := rfl
  have traceSingle (i j : a) : (Matrix.single i j (1 : ℂ)).trace = (1 : Matrix a a ℂ) i j := by
    by_cases h : i = j
    · subst j
      simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne i j (1 : ℂ) h, h]
  constructor
  · intro h X
    have eq : (Matrix.traceLinearMap b ℂ ℂ).comp F = Matrix.traceLinearMap a ℂ ℂ := by
      apply Matrix.ext_linearMap
      intro i j
      apply LinearMap.ext
      intro z
      change (F (Matrix.single i j z)).trace = (Matrix.single i j z).trace
      have scale : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
        simp [Matrix.smul_single]
      rw [scale, map_smul, Matrix.trace_smul, Matrix.trace_smul, traceSingle, ← entry, h]
    exact LinearMap.congr_fun eq X
  · intro h
    ext i j
    rw [entry, h, traceSingle]

/-- The trace-preserving maps with Hermitian Choi matrices occupy an affine fiber. -/
theorem trace_preserving_choi_fiber {a b : Type*} [Fintype a] [Fintype b] [Nonempty b]
    [DecidableEq a] :
    let T := hermitianOutputTrace a b
    Module.finrank ℝ (LinearMap.ker T) =
      (Fintype.card b * Fintype.card a) ^ 2 - (Fintype.card a) ^ 2 ∧
    ∃ origin : selfAdjoint (Matrix (b × a) (b × a) ℂ),
      {J | ∃ F : MatrixMap a b ℂ, F.choi_matrix = J.val ∧
        ∀ X : Matrix a a ℂ, (F X).trace = X.trace} =
      Set.range (fun h : LinearMap.ker T => origin + h.val) := by
  intro T
  let identity : selfAdjoint (Matrix a a ℂ) := ⟨1, star_one _⟩
  obtain ⟨dimension, origin, _, fiber⟩ := partial_trace_fiber (b := b) identity
  refine ⟨dimension, origin, ?_⟩
  rw [← fiber]
  ext J
  constructor
  · rintro ⟨F, eq, preserves⟩
    apply Subtype.ext
    change J.val.traceLeft = 1
    exact eq ▸ (choi_partial_trace_eq_one_iff F).mpr preserves
  · intro hJ
    let F : MatrixMap a b ℂ := MatrixMap.of_choi_matrix J.val
    have eq : F.choi_matrix = J.val := by
      ext ⟨i, j⟩ ⟨k, l⟩
      change (∑ u : a, ∑ v : a, (Matrix.single j l (1 : ℂ)) u v * J.val (i, u) (k, v)) = _
      simp only [Matrix.single, Matrix.of_apply, ite_and, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
        · simp
        · intro v _ hvl
          simp [Ne.symm hvl]
      · intro u _ huj
        simp [Ne.symm huj]
    refine ⟨F, eq, (choi_partial_trace_eq_one_iff F).mp ?_⟩
    rw [eq]
    exact congrArg Subtype.val hJ

end ChoiTracePreservingAffineDimension
