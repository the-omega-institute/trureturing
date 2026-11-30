/- GID: D5/S3/Quantum/Divergence/Markov/UmegakiProductSandwich
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/Markov/UmegakiProductSandwich
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Physical partial-trace defects under a common product sandwich. -/

import D5.S3.Quantum.Divergence.UmegakiConditionalBKM

/-! Comparing arithmetic inverse forms gives a dimension-free bound for joint erasure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix MeasureTheory HilbertSchmidtOperatorSpace
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Divergence.UmegakiArithmeticBKM
open D5.S3.Quantum.Divergence.UmegakiConditionalBKM
open D5.S3.Quantum.Divergence.UmegakiConditionalKernel
open D5.S3.Quantum.Divergence.UmegakiReferenceTransport
open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction
  (partialTraceRight_smul state_nonempty trace_reindex)
open D5.S3.Divergence.LogDerivTrace
open D5.S3.Quantum.Divergence.UmegakiBKMPath
  (reindexStar reindex_logDeriv relativeEntropy_eq_integral_bkm weighted_bkm_integrable)

namespace D5.S3.Quantum.Divergence.WeightedProjectionTensorization

private theorem energy_add_of_orthogonal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : LinearMap.IsSymm B) (y w : E) (h : B y w = 0) :
    B (y + w) (y + w) = B y y + B w w := by
  have hw : B w y = 0 := (hB.eq w y).trans h
  simp only [map_add, LinearMap.add_apply, h, hw, add_zero, zero_add]

/-- The two residual energies control the joint residual energy under a comparison of forms. -/
private theorem weighted_projection_tensorization
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : LinearMap.BilinForm ℝ E) (ha : LinearMap.IsSymm a) (hb : LinearMap.IsSymm b)
    (ha0 : ∀ x, 0 ≤ a x x) (hb0 : ∀ x, 0 ≤ b x x)
    (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M)
    (hlo : ∀ x, m * a x x ≤ b x x)
    (hhi : ∀ x, b x x ≤ M * a x x)
    (U V W : Submodule ℝ E) (hWU : W ≤ U) (hWV : W ≤ V)
    (P₀ : E → E) (hP₀ : ∀ x, P₀ x ∈ W)
    (hP₀orth : ∀ x w, w ∈ W → a (x - P₀ x) w = 0)
    (hbase : ∀ u v, u ∈ U → v ∈ V → a (u - P₀ u) (v - P₀ v) = 0)
    (x p q r : E) (hp : p ∈ U) (hq : q ∈ V) (hr : r ∈ W)
    (hU : ∀ u, u ∈ U → b (x - p) u = 0)
    (hV : ∀ v, v ∈ V → b (x - q) v = 0)
    (hW : ∀ w, w ∈ W → b (x - r) w = 0) :
    2 * m * b (x - r) (x - r) ≤
      (M + m) * (b (x - p) (x - p) + b (x - q) (x - q)) := by
  let z := x - r
  let u := p - r
  let v := q - r
  let u₀ := u - P₀ u
  let v₀ := v - P₀ v
  have hu : u ∈ U := U.sub_mem hp (hWU hr)
  have hv : v ∈ V := V.sub_mem hq (hWV hr)
  have hM : 0 ≤ M := hm.le.trans hmM
  have hzpu : (x - p) + u = z := by
    dsimp only [u, z]
    abel
  have hzqv : (x - q) + v = z := by
    dsimp only [v, z]
    abel
  have hbu (w : E) (hw : w ∈ W) : b u w = 0 := by
    have hz : b z w = 0 := hW w hw
    rwa [← hzpu, LinearMap.map_add₂, hU w (hWU hw), zero_add] at hz
  have hbv (w : E) (hw : w ∈ W) : b v w = 0 := by
    have hz : b z w = 0 := hW w hw
    rwa [← hzqv, LinearMap.map_add₂, hV w (hWV hw), zero_add] at hz

  have hb_center : b (u + v) (u + v) ≤ b (u₀ + v₀) (u₀ + v₀) := by
    have hw : -(P₀ u + P₀ v) ∈ W := W.neg_mem (W.add_mem (hP₀ u) (hP₀ v))
    have horth : b (u + v) (-(P₀ u + P₀ v)) = 0 := by
      simp only [LinearMap.map_add₂, hbu _ hw, hbv _ hw, add_zero]
    have hsum : u₀ + v₀ = (u + v) + -(P₀ u + P₀ v) := by
      dsimp [u₀, v₀]
      abel
    rw [hsum, energy_add_of_orthogonal b hb _ _ horth]
    exact le_add_of_nonneg_right (hb0 _)
  have ha_center : a (u₀ - v₀) (u₀ - v₀) ≤ a (u - v) (u - v) := by
    have hw : P₀ u - P₀ v ∈ W := W.sub_mem (hP₀ u) (hP₀ v)
    have huorth : a u₀ (P₀ u - P₀ v) = 0 := hP₀orth u _ hw
    have hvorth : a v₀ (P₀ u - P₀ v) = 0 := hP₀orth v _ hw
    have horth : a (u₀ - v₀) (P₀ u - P₀ v) = 0 := by
      simp only [LinearMap.map_sub₂, huorth, hvorth, sub_self]
    have hdiff : u - v = (u₀ - v₀) + (P₀ u - P₀ v) := by
      dsimp [u₀, v₀]
      abel
    rw [hdiff, energy_add_of_orthogonal a ha _ _ horth]
    exact le_add_of_nonneg_right (ha0 _)
  have ha_sum : a (u₀ + v₀) (u₀ + v₀) = a (u₀ - v₀) (u₀ - v₀) := by
    have huv : a u₀ v₀ = 0 := hbase u v hu hv
    have hvu : a v₀ u₀ = 0 := (ha.eq v₀ u₀).trans huv
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      huv, hvu, add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  have hcompare : m * b (u + v) (u + v) ≤ M * b (u - v) (u - v) := calc
    _ ≤ m * b (u₀ + v₀) (u₀ + v₀) := mul_le_mul_of_nonneg_left hb_center hm.le
    _ ≤ m * (M * a (u₀ + v₀) (u₀ + v₀)) := mul_le_mul_of_nonneg_left (hhi _) hm.le
    _ = M * (m * a (u₀ - v₀) (u₀ - v₀)) := by rw [ha_sum, mul_left_comm m M]
    _ ≤ M * b (u - v) (u - v) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha_center hm.le).trans (hlo _)) hM

  let e := b u u + b v v
  let f := b z z
  let s := b (u + v) (u + v)
  have hpar : s + b (u - v) (u - v) = 2 * e := by
    simp only [s, e, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  have hs : (M + m) * s ≤ 2 * M * e := by
    have hcmp : m * s ≤ M * b (u - v) (u - v) := hcompare
    calc
      (M + m) * s = M * s + m * s := add_mul M m s
      _ ≤ M * s + M * b (u - v) (u - v) := add_le_add (le_refl _) hcmp
      _ = M * (s + b (u - v) (u - v)) := by rw [mul_add]
      _ = 2 * M * e := by
        rw [hpar]
        ring
  have hpu : b (x - p) u = 0 := hU u hu
  have hqv : b (x - q) v = 0 := hV v hv
  have hzu : b z u = b u u := by rw [← hzpu, LinearMap.map_add₂, hpu, zero_add]
  have hzv : b z v = b v v := by rw [← hzqv, LinearMap.map_add₂, hqv, zero_add]
  have hinner : b z (u + v) = e := by rw [map_add, hzu, hzv]
  have hcs : e ^ 2 ≤ f * s := by
    simpa only [hinner] using b.apply_sq_le_of_symm hb0 hb z (u + v)
  have he0 : 0 ≤ e := add_nonneg (hb0 u) (hb0 v)
  have he : (M + m) * e ≤ 2 * M * f := by
    rcases eq_or_lt_of_le he0 with he | he
    · rw [← he, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hM) (hb0 z)
    · apply le_of_mul_le_mul_right _ he
      calc
        ((M + m) * e) * e = (M + m) * e ^ 2 := by ring
        _ ≤ (M + m) * (f * s) := mul_le_mul_of_nonneg_left hcs (add_nonneg hM hm.le)
        _ = f * ((M + m) * s) := by ring
        _ ≤ f * (2 * M * e) := mul_le_mul_of_nonneg_left hs (hb0 z)
        _ = (2 * M * f) * e := by ring

  have hp_energy : f = b (x - p) (x - p) + b u u := by
    simpa only [hzpu] using energy_add_of_orthogonal b hb (x - p) u hpu
  have hq_energy : f = b (x - q) (x - q) + b v v := by
    simpa only [hzqv] using energy_add_of_orthogonal b hb (x - q) v hqv
  have hres : b (x - p) (x - p) + b (x - q) (x - q) = 2 * f - e := by
    dsimp only [e]
    linarith only [hp_energy, hq_energy]
  change 2 * m * f ≤ (M + m) * (b (x - p) (x - p) + b (x - q) (x - q))
  rw [hres]
  nlinarith only [he]

end D5.S3.Quantum.Divergence.WeightedProjectionTensorization

namespace D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich

universe v

section PhysicalTraces

variable {R B C : Type v} [Fintype R] [Fintype B] [Fintype C]

private def swapBC : ((R × B) × C) ≃ ((R × C) × B) where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv := by
    rintro ⟨⟨r, b⟩, c⟩
    rfl
  right_inv := by
    rintro ⟨⟨r, c⟩, b⟩
    rfl

/-- Trace out the last factor of the joint matrix. -/
abbrev forgetC (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) :
    Matrix (R × B) (R × B) ℂ :=
  partialTraceRight X

/-- Move the middle factor to the right and take its physical partial trace. -/
abbrev forgetB (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) :
    Matrix (R × C) (R × C) ℂ :=
  partialTraceRight (X.reindex swapBC swapBC)

/-- Trace out both factors adjacent to the reference. -/
abbrev forgetBC (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) :
    Matrix R R ℂ :=
  partialTraceRight (forgetC X)

section MatrixForms

variable {I J : Type v} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev coordinates (e : I ≃ J) := Matrix.reindexAlgEquiv ℝ ℂ e

private def form (Z : Matrix I I ℂ) (u : ℝ) : LinearMap.BilinForm ℝ (Matrix I I ℂ) :=
  letI := InnerProductSpace.rclikeToReal ℂ (HSOp (EuclideanSpace ℂ I))
  let T := (matrixHS (ι := I)).toLinearMap.restrictScalars ℝ
  let A := (hsArithmeticMap Z u).toLinearMap.restrictScalars ℝ
  (innerₗ (HSOp (EuclideanSpace ℂ I))).compl₁₂ T (A.comp T)

private lemma form_apply (Z X Y : Matrix I I ℂ) (u : ℝ) :
    form Z u X Y = (Xᴴ * arithmetic Z Y u).trace.re := by
  letI := InnerProductSpace.rclikeToReal ℂ (HSOp (EuclideanSpace ℂ I))
  change inner ℝ (matrixHS X) (hsArithmeticMap Z u (matrixHS Y)) = _
  rw [real_inner_eq_re_inner ℂ, arithmetic_apply]
  exact congrArg Complex.re (hsInner_matrix X (arithmetic Z Y u))

private lemma form_symm (Z : Matrix I I ℂ) (u : ℝ)
    (hZ : Z.PosSemidef) (hu : u ∈ Set.Icc (0 : ℝ) 1) : LinearMap.IsSymm (form Z u) := by
  constructor
  intro X Y
  letI := InnerProductSpace.rclikeToReal ℂ (HSOp (EuclideanSpace ℂ I))
  let A := hsArithmeticMap Z u
  change inner ℝ (matrixHS X) (A (matrixHS Y)) =
    inner ℝ (matrixHS Y) (A (matrixHS X))
  calc
    _ = inner ℝ (A (matrixHS X)) (matrixHS Y) :=
      ((arithmetic_positive Z u hZ hu).toLinearMap.isSymmetric.restrictScalars
        (matrixHS X) (matrixHS Y)).symm
    _ = _ := real_inner_comm _ _

private lemma form_diagonal (Z X : Matrix I I ℂ) (u : ℝ) :
    form Z u X X = energy Z X u := by
  rw [form_apply, energy]

private lemma arithmetic_sub (Z X Y : Matrix I I ℂ) (u : ℝ) :
    arithmetic Z (X - Y) u = arithmetic Z X u - arithmetic Z Y u := by
  simp only [arithmetic, Matrix.mul_sub, Matrix.sub_mul, smul_sub] <;> abel

private lemma energy_sub (Z S X : Matrix I I ℂ) (u : ℝ) :
    energy (Z - S) X u = energy Z X u - energy S X u := by
  simp only [energy, arithmetic, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Complex.add_re,
    Complex.sub_re] <;> abel

private lemma energy_smul (Z X : Matrix I I ℂ) (u a : ℝ) :
    energy (a • Z) X u = a * energy Z X u := by
  have h : arithmetic (a • Z) X u = a • arithmetic Z X u := by
    simp only [arithmetic, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    rw [smul_comm (1 - u) a, smul_comm u a]
  simp only [energy, h, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

private lemma arithmetic_coordinates (e : I ≃ J) (Z X : Matrix I I ℂ) (u : ℝ) :
    coordinates e (arithmetic Z X u) =
      arithmetic (coordinates e Z) (coordinates e X) u := by
  simp only [arithmetic, map_add, map_smul, map_mul]

private lemma trace_pair_coordinates (e : I ≃ J) (X Y : Matrix I I ℂ) :
    ((coordinates e X)ᴴ * coordinates e Y).trace = (Xᴴ * Y).trace := by
  have h : (coordinates e X)ᴴ = coordinates e Xᴴ := Matrix.conjTranspose_reindex e e X
  rw [h, ← map_mul]
  exact trace_reindex e _

private lemma energy_coordinates (e : I ≃ J) (Z X : Matrix I I ℂ) (u : ℝ) :
    energy (coordinates e Z) (coordinates e X) u = energy Z X u := by
  simp only [energy, ← arithmetic_coordinates, trace_pair_coordinates]

private lemma q_coordinates (e : I ≃ J) (Z H : Matrix I I ℂ) (u : ℝ)
    (hZ : Z.PosDef) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    q (coordinates e Z) (coordinates e H) u = q Z H u := by
  have h : arithmetic (coordinates e Z) (coordinates e (inverseMatrix Z H u)) u =
      coordinates e H := by
    rw [← arithmetic_coordinates, arithmetic_inverseMatrix Z H u hZ hu]
  have hi := inverseMatrix_arithmetic (coordinates e Z)
    (coordinates e (inverseMatrix Z H u)) u (hZ.reindex e) hu
  rw [h] at hi
  rw [q_eq_trace, q_eq_trace, hi, trace_pair_coordinates]

end MatrixForms

section Erasure

variable {I K D : Type v} [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]

private abbrev marginal (e : I ≃ K × D) (X : Matrix I I ℂ) : Matrix K K ℂ :=
  partialTraceRight (coordinates e X)

private lemma traceRight_zero : partialTraceRight (0 : Matrix (K × D) (K × D) ℂ) = 0 := by
  ext i j
  simp [partialTraceRight]

private def liftAlong (e : I ≃ K × D) : Matrix K K ℂ →ₗ[ℝ] Matrix I I ℂ :=
  (coordinates e).symm.toLinearMap.comp
    ((Matrix.kroneckerBilinear (R := ℝ)).flip (1 : Matrix D D ℂ))

private lemma lift_coordinates (e : I ≃ K × D) (X : Matrix K K ℂ) :
    coordinates e (liftAlong e X) = X ⊗ₖ (1 : Matrix D D ℂ) := by
  change coordinates e ((coordinates e).symm (X ⊗ₖ (1 : Matrix D D ℂ))) = _
  exact (coordinates e).apply_symm_apply _

private def project (e : I ≃ K × D) (Z H : Matrix I I ℂ) (u : ℝ) :
    Matrix I I ℂ :=
  liftAlong e (inverseMatrix (marginal e Z) (marginal e H) u)

private lemma project_mem (e : I ≃ K × D) (Z H : Matrix I I ℂ) (u : ℝ) :
    project e Z H u ∈ (liftAlong e).range :=
  ⟨_, rfl⟩

private lemma project_residual (e : I ≃ K × D) (Z H : Matrix I I ℂ) (u : ℝ)
    (hZ : Z.PosDef) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    coordinates e (arithmetic Z (inverseMatrix Z H u - project e Z H u) u) =
      UmegakiConditionalBKM.residual (coordinates e Z) (coordinates e H) u := by
  rw [arithmetic_sub, arithmetic_inverseMatrix Z H u hZ hu, map_sub, arithmetic_coordinates]
  unfold project UmegakiConditionalBKM.residual marginal
  rw [lift_coordinates]

private lemma project_zero [Nonempty D] (e : I ≃ K × D) (Z H : Matrix I I ℂ) (u : ℝ)
    (hZ : Z.PosDef) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    marginal e (arithmetic Z (inverseMatrix Z H u - project e Z H u) u) = 0 := by
  change partialTraceRight (coordinates e (arithmetic Z (inverseMatrix Z H u -
    project e Z H u) u)) = 0
  rw [project_residual e Z H u hZ hu]
  exact residual_partialTrace _ _ u (hZ.reindex e) hu

private lemma form_eq_zero_of_marginal (e : I ≃ K × D) (Z X Y : Matrix I I ℂ) (u : ℝ)
    (hX : X ∈ (liftAlong e).range) (hY : marginal e (arithmetic Z Y u) = 0) :
    form Z u X Y = 0 := by
  obtain ⟨T, rfl⟩ := hX
  rw [form_apply, ← trace_pair_coordinates e, lift_coordinates, trace_embed_pair]
  change (Tᴴ * marginal e (arithmetic Z Y u)).trace.re = 0
  rw [hY, mul_zero, Matrix.trace_zero, Complex.zero_re]

private lemma project_orthogonal [Nonempty D] (e : I ≃ K × D) (Z H : Matrix I I ℂ) (u : ℝ)
    (hZ : Z.PosDef) (hu : u ∈ Set.Icc (0 : ℝ) 1) (X : Matrix I I ℂ)
    (hX : X ∈ (liftAlong e).range) :
    form Z u (inverseMatrix Z H u - project e Z H u) X = 0 := by
  have hs := form_symm Z u hZ.posSemidef hu
  trans form Z u X (inverseMatrix Z H u - project e Z H u)
  · exact hs.eq _ _
  exact form_eq_zero_of_marginal e Z X _ u hX (project_zero e Z H u hZ hu)

private lemma project_difference [Nonempty D] (e : I ≃ K × D) (Z H : Matrix I I ℂ) (u : ℝ)
    (hZ : Z.PosDef) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    form Z u (inverseMatrix Z H u - project e Z H u)
      (inverseMatrix Z H u - project e Z H u) =
      q Z H u - q (marginal e Z) (marginal e H) u := by
  have hZ' : (coordinates e Z).PosDef := hZ.reindex e
  have h := quadratic_difference_eq_residual (coordinates e Z) (coordinates e H) u hZ' hu
  change q (coordinates e Z) (coordinates e H) u - q (marginal e Z) (marginal e H) u =
    q (coordinates e Z) (residual (coordinates e Z) (coordinates e H) u) u at h
  rw [q_coordinates e Z H u hZ hu, ← project_residual e Z H u hZ hu,
    arithmetic_coordinates, q_eq_energy_inverse _ _ u hZ' hu,
    inverseMatrix_arithmetic _ _ u hZ' hu, energy_coordinates] at h
  exact (form_diagonal Z _ u).trans h.symm

end Erasure

section Product

variable [DecidableEq R] [DecidableEq B] [DecidableEq C]

private abbrev eraseC : ((R × B) × C) ≃ ((R × B) × C) := Equiv.refl _
private abbrev eraseB : ((R × B) × C) ≃ ((R × C) × B) := swapBC
private abbrev eraseBC : ((R × B) × C) ≃ (R × (B × C)) := Equiv.prodAssoc R B C

private lemma marginal_eraseBC (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) :
    marginal eraseBC X = forgetBC X := by
  ext r s
  change (∑ p : B × C, X ((r, p.1), p.2) ((s, p.1), p.2)) =
    ∑ b : B, ∑ c : C, X ((r, b), c) ((s, b), c)
  rw [Fintype.sum_prod_type]

private lemma swap_product (T : Matrix R R ℂ) (U : Matrix B B ℂ) (V : Matrix C C ℂ) :
    coordinates eraseB ((T ⊗ₖ U) ⊗ₖ V) = (T ⊗ₖ V) ⊗ₖ U := by
  ext ⟨⟨r, c⟩, b⟩ ⟨⟨s, d⟩, f⟩
  change (T r s * U b f) * V c d = (T r s * V c d) * U b f
  exact mul_right_comm _ _ _

private lemma lift_eraseBC (T : Matrix R R ℂ) :
    liftAlong (eraseBC (B := B) (C := C)) T =
      (T ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix C C ℂ) := by
  apply (coordinates eraseBC).injective
  rw [lift_coordinates]
  change T ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ) =
    Matrix.reindex eraseBC eraseBC ((T ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix C C ℂ))
  rw [Matrix.kronecker_assoc, Matrix.one_kronecker_one]

private lemma range_eraseBC_le_eraseC :
    (liftAlong (eraseBC (R := R) (B := B) (C := C))).range ≤
      (liftAlong (eraseC (R := R) (B := B) (C := C))).range := by
  rintro _ ⟨T, rfl⟩
  exact ⟨T ⊗ₖ (1 : Matrix B B ℂ), (lift_eraseBC T).symm⟩

private lemma range_eraseBC_le_eraseB :
    (liftAlong (eraseBC (R := R) (B := B) (C := C))).range ≤
      (liftAlong (eraseB (R := R) (B := B) (C := C))).range := by
  rintro _ ⟨T, rfl⟩
  refine ⟨T ⊗ₖ (1 : Matrix C C ℂ), ?_⟩
  apply (coordinates eraseB).injective
  rw [lift_coordinates, lift_eraseBC, swap_product]

private lemma forgetC_swap_product (T : Matrix (R × C) (R × C) ℂ) (U : Matrix B B ℂ) :
    forgetC ((coordinates eraseB).symm (T ⊗ₖ U)) = partialTraceRight T ⊗ₖ U := by
  ext ⟨r, b⟩ ⟨s, f⟩
  change (∑ c : C, T (r, c) (s, c) * U b f) = (∑ c : C, T (r, c) (s, c)) * U b f
  rw [Finset.sum_mul]

/-- On a lift from RC, the C trace of the product arithmetic action retains
the B factor of the reference. -/
private lemma product_arithmetic_marginal (sR : Matrix R R ℂ) (sB : Matrix B B ℂ)
    (sC : Matrix C C ℂ) (T : Matrix (R × C) (R × C) ℂ) (u : ℝ) :
    forgetC (arithmetic ((sR ⊗ₖ sB) ⊗ₖ sC) (liftAlong eraseB T) u) =
      partialTraceRight (arithmetic (sR ⊗ₖ sC) T u) ⊗ₖ sB := by
  have h : coordinates eraseB
      (arithmetic ((sR ⊗ₖ sB) ⊗ₖ sC) (liftAlong eraseB T) u) =
        arithmetic (sR ⊗ₖ sC) T u ⊗ₖ sB := by
    rw [arithmetic_coordinates, swap_product, lift_coordinates]
    simp only [arithmetic, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
      ← Matrix.smul_kronecker, ← Matrix.add_kronecker]
  have he := congrArg (fun X => forgetC ((coordinates eraseB).symm X)) h
  rw [(coordinates eraseB).symm_apply_apply, forgetC_swap_product] at he
  exact he

/-- A vector lifted from RC that is orthogonal to the R lift is also
orthogonal to the RB lift for the product form. -/
private lemma product_residual_zero [Nonempty B] (sR : Matrix R R ℂ) (sB : Matrix B B ℂ)
    (sC : Matrix C C ℂ) (hB : sB.PosDef) (u : ℝ)
    (Y : Matrix ((R × B) × C) ((R × B) × C) ℂ)
    (hY : Y ∈ (liftAlong eraseB).range)
    (hzero : forgetBC (arithmetic ((sR ⊗ₖ sB) ⊗ₖ sC) Y u) = 0) :
    forgetC (arithmetic ((sR ⊗ₖ sB) ⊗ₖ sC) Y u) = 0 := by
  obtain ⟨T, rfl⟩ := hY
  let K := partialTraceRight (arithmetic (sR ⊗ₖ sC) T u)
  have he : forgetC (arithmetic ((sR ⊗ₖ sB) ⊗ₖ sC) (liftAlong eraseB T) u) =
      K ⊗ₖ sB := product_arithmetic_marginal sR sB sC T u
  change partialTraceRight (forgetC (arithmetic ((sR ⊗ₖ sB) ⊗ₖ sC) (liftAlong eraseB T) u)) =
    0 at hzero
  rw [he] at hzero
  have htrace : sB.trace • K = 0 := (partialTraceRight_kronecker K sB).symm.trans hzero
  have hK : K = 0 := (smul_eq_zero.mp htrace).resolve_left (ne_of_gt hB.trace_pos)
  rw [he, hK, Matrix.zero_kronecker]

/-- Pointwise tensorization of the native inverse quadratic form under a
common positive product sandwich. The tangent matrix is arbitrary. -/
private theorem kernel_tensorization
    (sR : Matrix R R ℂ) (sB : Matrix B B ℂ) (sC : Matrix C C ℂ)
    (hsR : sR.PosDef) (hsB : sB.PosDef) (hsC : sC.PosDef)
    (Z H : Matrix ((R × B) × C) ((R × B) × C) ℂ) (hZ : Z.PosDef)
    (m M u : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hlo : (Z - m • ((sR ⊗ₖ sB) ⊗ₖ sC)).PosSemidef)
    (hhi : (M • ((sR ⊗ₖ sB) ⊗ₖ sC) - Z).PosSemidef) :
    2 * m * (q Z H u - q (forgetBC Z) (forgetBC H) u) ≤
      (M + m) * ((q Z H u - q (forgetB Z) (forgetB H) u) +
        (q Z H u - q (forgetC Z) (forgetC H) u)) := by
  classical
  by_cases hH : H = 0
  · have hC : forgetC (0 : Matrix ((R × B) × C) ((R × B) × C) ℂ) = 0 :=
      traceRight_zero
    have hB : forgetB (0 : Matrix ((R × B) × C) ((R × B) × C) ℂ) = 0 := by
      change partialTraceRight (coordinates eraseB 0) = 0
      rw [map_zero]
      exact traceRight_zero
    have hBC : forgetBC (0 : Matrix ((R × B) × C) ((R × B) × C) ℂ) = 0 := by
      change partialTraceRight (forgetC (0 : Matrix ((R × B) × C) ((R × B) × C) ℂ)) = 0
      rw [hC]
      exact traceRight_zero
    simp [hH, hC, hB, hBC, q_eq_trace]
  haveI : Nonempty B := by
    rcases isEmpty_or_nonempty B with h | h
    · letI := h
      exact False.elim (hH (Matrix.ext fun i _ => isEmptyElim i.1.2))
    · exact h
  haveI : Nonempty C := by
    rcases isEmpty_or_nonempty C with h | h
    · letI := h
      exact False.elim (hH (Matrix.ext fun i _ => isEmptyElim i.2))
    · exact h
  let S := (sR ⊗ₖ sB) ⊗ₖ sC
  have hS : S.PosDef := (hsR.kron hsB).kron hsC
  let U := (liftAlong (eraseB (R := R) (B := B) (C := C))).range
  let V := (liftAlong (eraseC (R := R) (B := B) (C := C))).range
  let W := (liftAlong (eraseBC (R := R) (B := B) (C := C))).range
  have hWU : W ≤ U := range_eraseBC_le_eraseB
  have hWV : W ≤ V := range_eraseBC_le_eraseC
  let P₀ := fun X => project eraseBC S (arithmetic S X u) u
  have hP₀ (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) : P₀ X ∈ W :=
    project_mem eraseBC S (arithmetic S X u) u
  have hzero (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) :
      marginal eraseBC (arithmetic S (X - P₀ X) u) = 0 := by
    have h := project_zero eraseBC S (arithmetic S X u) u hS hu
    rw [inverseMatrix_arithmetic S X u hS hu] at h
    exact h
  have hP₀orth : ∀ X w, w ∈ W → form S u (X - P₀ X) w = 0 := by
    intro X w hw
    trans form S u w (X - P₀ X)
    · exact (form_symm S u hS.posSemidef hu).eq _ _
    exact form_eq_zero_of_marginal eraseBC S w _ u hw (hzero X)
  have hbase : ∀ x y, x ∈ U → y ∈ V → form S u (x - P₀ x) (y - P₀ y) = 0 := by
    intro x y hx hy
    have hx' : x - P₀ x ∈ U := U.sub_mem hx (hWU (hP₀ x))
    have hy' : y - P₀ y ∈ V := V.sub_mem hy (hWV (hP₀ y))
    have hxzero := hzero x
    rw [marginal_eraseBC] at hxzero
    have hxC : forgetC (arithmetic S (x - P₀ x) u) = 0 :=
      product_residual_zero sR sB sC hsB u _ hx' hxzero
    trans form S u (y - P₀ y) (x - P₀ x)
    · exact (form_symm S u hS.posSemidef hu).eq _ _
    exact form_eq_zero_of_marginal eraseC S _ _ u hy' hxC
  have hlo' (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) :
      m * form S u X X ≤ form Z u X X := by
    have h := energy_nonneg (Z - m • S) X u hlo hu
    rw [energy_sub, energy_smul] at h
    simpa only [form_diagonal] using sub_nonneg.mp h
  have hhi' (X : Matrix ((R × B) × C) ((R × B) × C) ℂ) :
      form Z u X X ≤ M * form S u X X := by
    have h := energy_nonneg (M • S - Z) X u hhi hu
    rw [energy_sub, energy_smul] at h
    simpa only [form_diagonal] using sub_nonneg.mp h
  have h := WeightedProjectionTensorization.weighted_projection_tensorization
    (form S u) (form Z u) (form_symm S u hS.posSemidef hu) (form_symm Z u hZ.posSemidef hu)
    (fun X => (form_diagonal S X u).symm ▸ energy_nonneg S X u hS.posSemidef hu)
    (fun X => (form_diagonal Z X u).symm ▸ energy_nonneg Z X u hZ.posSemidef hu)
    m M hm hmM hlo' hhi' U V W hWU hWV P₀ hP₀ hP₀orth hbase (inverseMatrix Z H u)
    (project eraseB Z H u) (project eraseC Z H u) (project eraseBC Z H u)
    (project_mem eraseB Z H u) (project_mem eraseC Z H u) (project_mem eraseBC Z H u)
    (project_orthogonal eraseB Z H u hZ hu) (project_orthogonal eraseC Z H u hZ hu)
    (project_orthogonal eraseBC Z H u hZ hu)
  rw [project_difference eraseBC Z H u hZ hu, project_difference eraseB Z H u hZ hu,
    project_difference eraseC Z H u hZ hu, marginal_eraseBC, marginal_eraseBC] at h
  exact h

end Product
end PhysicalTraces

local notation "D(" A "," B ")" => Complex.re (Matrix.trace (A * (CFC.log A - CFC.log B)))

section Path
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def bkmPair (Z H : Matrix ι ι ℂ) : ℝ :=
  (Hᴴ * logDeriv Z H).trace.re

private def weightedBKM (A B : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  (1 - t) * bkmPair (B + t • (A - B)) (A - B)

-- This is the reindex argument in UmegakiConditionalBKM.path_integrand_reindex.
private lemma weightedBKM_reindex (e : ι ≃ κ) (A B : Matrix ι ι ℂ) (t : ℝ) :
    weightedBKM (A.reindex e e) (B.reindex e e) t = weightedBKM A B t := by
  unfold weightedBKM bkmPair
  let E := reindexStar e
  change (1 - t) * (((E A - E B)ᴴ *
    logDeriv (E B + t • (E A - E B)) (E A - E B)).trace.re) = _
  rw [← map_sub, ← map_smul, ← map_add, ← reindex_logDeriv]
  change (1 - t) * ((((A - B).reindex e e)ᴴ *
    (logDeriv (B + t • (A - B)) (A - B)).reindex e e).trace.re) = _
  rw [Matrix.conjTranspose_reindex]
  change (1 - t) * ((E (A - B)ᴴ * E (logDeriv (B + t • (A - B)) (A - B))).trace.re) = _
  rw [← map_mul]
  exact congrArg (fun z : ℂ => (1 - t) * z.re) (trace_reindex e _)

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
private lemma matrix_entropy_path (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (htrace : A.trace = B.trace) :
    IntervalIntegrable (weightedBKM A B) volume 0 1 ∧
    D(A, B) = ∫ t in (0 : ℝ)..1, weightedBKM A B t := by
  let e := Fintype.equivFin ι
  let Af := A.reindex e e
  let Bf := B.reindex e e
  have hAf : Af.PosDef := hA.submatrix e.symm.injective
  have hBf : Bf.PosDef := hB.submatrix e.symm.injective
  have hHerm := hAf.isHermitian.sub hBf.isHermitian
  have hI (t : ℝ) : weightedBKM Af Bf t = weightedBKM A B t :=
    weightedBKM_reindex e A B t
  constructor
  · have hi : IntervalIntegrable (weightedBKM Af Bf) volume 0 1 := by
      change IntervalIntegrable (fun t =>
        (1 - t) * (((Af - Bf)ᴴ * logDeriv (Bf + t • (Af - Bf)) (Af - Bf)).trace.re))
        volume 0 1
      simp only [hHerm.eq]
      exact weighted_bkm_integrable Af Bf hAf hBf
    exact IntervalIntegrable.congr (fun t _ => hI t) hi
  · have h := relativeEntropy_eq_integral_bkm Af Bf hAf hBf
    have htracef : Af.trace = Bf.trace :=
      (trace_reindex e A).trans (htrace.trans (trace_reindex e B).symm)
    rw [Matrix.trace_sub, htracef, sub_self, Complex.zero_re, sub_zero] at h
    have hD : D(Af, Bf) = D(A, B) := by
      simp only [Af, Bf, CFC.log, Matrix.cfc_reindex]
      let E := Matrix.reindexAlgEquiv ℝ ℂ e
      change (E A * (E (cfc Real.log A) - E (cfc Real.log B))).trace.re = _
      rw [← map_sub, ← map_mul]
      simp only [E, Matrix.coe_reindexAlgEquiv, trace_reindex]
    rw [← hD, h]
    apply intervalIntegral.integral_congr
    intro t _
    simpa only [weightedBKM, bkmPair, hHerm.eq] using hI t

end Path

-- Linearity and monotonicity on the same interval, for both integrations.
private lemma integrate_gap_inequality (f gB gC gBC : ℝ → ℝ) (c : ℝ)
    (hf : IntervalIntegrable f volume 0 1)
    (hB : IntervalIntegrable gB volume 0 1)
    (hC : IntervalIntegrable gC volume 0 1)
    (hBC : IntervalIntegrable gBC volume 0 1)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x - gBC x ≤ c * ((f x - gB x) + (f x - gC x))) :
    (∫ x in (0 : ℝ)..1, f x) - (∫ x in (0 : ℝ)..1, gBC x) ≤
      c * (((∫ x in (0 : ℝ)..1, f x) - (∫ x in (0 : ℝ)..1, gB x)) +
        ((∫ x in (0 : ℝ)..1, f x) - (∫ x in (0 : ℝ)..1, gC x))) := by
  have hsum := (hf.sub hB).add (hf.sub hC)
  have hmono := intervalIntegral.integral_mono_on zero_le_one (hf.sub hBC) (hsum.const_mul c) h
  simpa only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.sub hB) (hf.sub hC),
    intervalIntegral.integral_sub hf hBC, intervalIntegral.integral_sub hf hB,
    intervalIntegral.integral_sub hf hC] using hmono

universe u
variable {R B C : Type u}
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

local notation "Joint" => Matrix ((R × B) × C) ((R × B) × C) ℂ

private def traceRightLinear {A E : Type u} [Fintype E] :
    Matrix (A × E) (A × E) ℂ →ₗ[ℝ] Matrix A A ℂ where
  toFun := partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' := partialTraceRight_smul

private def forgetBLinear : Joint →ₗ[ℝ] Matrix (R × C) (R × C) ℂ where
  toFun := forgetB
  map_add' X Y := by
    unfold forgetB
    rw [← partialTraceRight_add]
    rfl
  map_smul' r X := by
    change forgetB (r • X) = r • forgetB X
    unfold forgetB
    rw [← partialTraceRight_smul]
    rfl

private lemma forgetB_posDef [Nonempty B] (Z : Joint) (hZ : Z.PosDef) :
    (forgetB Z).PosDef := by
  unfold forgetB
  exact partialTraceRight_posDef _ (hZ.submatrix (Equiv.injective _))

omit [DecidableEq R] [DecidableEq B] [DecidableEq C] in
private lemma forgetB_trace (Z : Joint) : (forgetB Z).trace = Z.trace := by
  unfold forgetB
  rw [trace_partialTraceRight]
  exact trace_reindex _ _

private lemma integrate_kernel [Nonempty B] [Nonempty C]
    (Z H : Joint) (hZ : Z.PosDef) (c : ℝ)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      q Z H u - q (forgetBC Z) (forgetBC H) u ≤
        c * ((q Z H u - q (forgetB Z) (forgetB H) u) +
          (q Z H u - q (forgetC Z) (forgetC H) u))) :
    bkmPair Z H - bkmPair (forgetBC Z) (forgetBC H) ≤
      c * ((bkmPair Z H - bkmPair (forgetB Z) (forgetB H)) +
        (bkmPair Z H - bkmPair (forgetC Z) (forgetC H))) := by
  have hB := forgetB_posDef Z hZ
  have hC : (forgetC Z).PosDef := partialTraceRight_posDef Z hZ
  have hBC : (forgetBC Z).PosDef := partialTraceRight_posDef (forgetC Z) hC
  have he {ι : Type u} [Fintype ι] [DecidableEq ι]
      (X Y : Matrix ι ι ℂ) (hX : X.PosDef) : bkmPair X Y = ∫ u in (0 : ℝ)..1, q X Y u :=
    arithmetic_inverse_pairing_eq_logDeriv X Y hX
  have hi {ι : Type u} [Fintype ι] [DecidableEq ι]
      (X Y : Matrix ι ι ℂ) (hX : X.PosDef) : IntervalIntegrable (q X Y) volume 0 1 :=
    arithmetic_inverse_pairing_intervalIntegrable X Y hX
  rw [he Z H hZ, he _ _ hB, he _ _ hC, he _ _ hBC]
  exact integrate_gap_inequality (q Z H) (q (forgetB Z) (forgetB H))
    (q (forgetC Z) (forgetC H)) (q (forgetBC Z) (forgetBC H)) c
    (hi Z H hZ) (hi _ _ hB) (hi _ _ hC) (hi _ _ hBC) h

private lemma bkm_linear_path {ι κ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (F : Matrix ι ι ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (P Q : Matrix ι ι ℂ) (t : ℝ) :
    bkmPair (F (Q + t • (P - Q))) (F (P - Q)) =
      bkmPair (F Q + t • (F P - F Q)) (F P - F Q) := by
  rw [map_add, map_smul, map_sub]

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
private theorem relativeEntropy_tensorization_of_kernel [Nonempty B] [Nonempty C]
    (S P Q : Joint) (hS : S.PosDef) (hP : P.trace = 1) (hQ : Q.trace = 1)
    (m M : ℝ) (hm : 0 < m)
    (hPlo : (P - m • S).PosSemidef) (hPhi : (M • S - P).PosSemidef)
    (hQlo : (Q - m • S).PosSemidef) (hQhi : (M • S - Q).PosSemidef)
    (hkernel : ∀ (Z H : Joint) (u : ℝ), Z.PosDef →
      (Z - m • S).PosSemidef → (M • S - Z).PosSemidef → u ∈ Set.Icc (0 : ℝ) 1 →
      2 * m * (q Z H u - q (forgetBC Z) (forgetBC H) u) ≤
        (M + m) * ((q Z H u - q (forgetB Z) (forgetB H) u) +
          (q Z H u - q (forgetC Z) (forgetC H) u))) :
    D(P, Q) - D(forgetBC P, forgetBC Q) ≤
      ((M + m) / (2 * m)) *
        ((D(P, Q) - D(forgetB P, forgetB Q)) + (D(P, Q) - D(forgetC P, forgetC Q))) := by
  have positive (X : Joint) (hX : (X - m • S).PosSemidef) : X.PosDef := by
    have he : m • S + (X - m • S) = X := by abel
    rw [← he]
    exact (hS.smul hm).add_posSemidef hX
  have hPpos := positive P hPlo
  have hQpos := positive Q hQlo
  have htr : P.trace = Q.trace := hP.trans hQ.symm
  have hBtr : (forgetB P).trace = (forgetB Q).trace :=
    (forgetB_trace P).trans (htr.trans (forgetB_trace Q).symm)
  have hCtr : (forgetC P).trace = (forgetC Q).trace :=
    (trace_partialTraceRight P).trans (htr.trans (trace_partialTraceRight Q).symm)
  have hBCtr : (forgetBC P).trace = (forgetBC Q).trace :=
    (trace_partialTraceRight (forgetC P)).trans
      (hCtr.trans (trace_partialTraceRight (forgetC Q)).symm)
  have hPC : (forgetC P).PosDef := partialTraceRight_posDef P hPpos
  have hQC : (forgetC Q).PosDef := partialTraceRight_posDef Q hQpos
  obtain ⟨hi, he⟩ := matrix_entropy_path P Q hPpos hQpos htr
  obtain ⟨hiB, heB⟩ := matrix_entropy_path (forgetB P) (forgetB Q)
    (forgetB_posDef P hPpos) (forgetB_posDef Q hQpos) hBtr
  obtain ⟨hiC, heC⟩ := matrix_entropy_path (forgetC P) (forgetC Q) hPC hQC hCtr
  obtain ⟨hiBC, heBC⟩ := matrix_entropy_path (forgetBC P) (forgetBC Q)
    (partialTraceRight_posDef (forgetC P) hPC) (partialTraceRight_posDef (forgetC Q) hQC) hBCtr
  rw [he, heB, heC, heBC]
  refine integrate_gap_inequality _ _ _ _ _ hi hiB hiC hiBC ?_
  intro t ht
  let H := P - Q
  let Z := Q + t • H
  have hlo : (Z - m • S).PosSemidef := by
    have heq : Z - m • S = t • (P - m • S) + (1 - t) • (Q - m • S) := by
      dsimp [Z, H]
      module
    rw [heq]
    exact (hPlo.smul ht.1).add (hQlo.smul (sub_nonneg.mpr ht.2))
  have hhi : (M • S - Z).PosSemidef := by
    have heq : M • S - Z = t • (M • S - P) + (1 - t) • (M • S - Q) := by
      dsimp [Z, H]
      module
    rw [heq]
    exact (hPhi.smul ht.1).add (hQhi.smul (sub_nonneg.mpr ht.2))
  have hpair := integrate_kernel Z H (positive Z hlo) ((M + m) / (2 * m)) (by
    intro u hu
    rw [div_mul_eq_mul_div, le_div_iff₀' (show 0 < 2 * m by positivity)]
    exact hkernel Z H u (positive Z hlo) hlo hhi hu)
  have hpathB := bkm_linear_path forgetBLinear P Q t
  have hpathC := bkm_linear_path (traceRightLinear (A := R × B) (E := C)) P Q t
  have hpathBC := bkm_linear_path
    ((traceRightLinear (A := R) (E := B)).comp (traceRightLinear (A := R × B) (E := C))) P Q t
  change bkmPair (forgetB Z) (forgetB H) =
    bkmPair (forgetB Q + t • (forgetB P - forgetB Q)) (forgetB P - forgetB Q) at hpathB
  change bkmPair (forgetC Z) (forgetC H) =
    bkmPair (forgetC Q + t • (forgetC P - forgetC Q)) (forgetC P - forgetC Q) at hpathC
  change bkmPair (forgetBC Z) (forgetBC H) =
    bkmPair (forgetBC Q + t • (forgetBC P - forgetBC Q)) (forgetBC P - forgetBC Q) at hpathBC
  simp only [weightedBKM, ← hpathB, ← hpathC, ← hpathBC]
  change (1 - t) * bkmPair Z H - (1 - t) * bkmPair (forgetBC Z) (forgetBC H) ≤
    ((M + m) / (2 * m)) *
      (((1 - t) * bkmPair Z H - (1 - t) * bkmPair (forgetB Z) (forgetB H)) +
        ((1 - t) * bkmPair Z H - (1 - t) * bkmPair (forgetC Z) (forgetC H)))
  convert mul_le_mul_of_nonneg_left hpair (sub_nonneg.mpr ht.2) using 1 <;> ring

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
/-- For faithful product reference densities, a common joint sandwich yields
tensorization of the Umegaki gaps for the three physical partial traces. -/
theorem relativeEntropy_tensorization
    (sR : Matrix R R ℂ) (sB : Matrix B B ℂ) (sC : Matrix C C ℂ)
    (hsR : sR.PosDef) (hsB : sB.PosDef) (hsC : sC.PosDef)
    (htrR : sR.trace = 1) (htrB : sB.trace = 1) (htrC : sC.trace = 1)
    (P Q : Joint) (hP : P.trace = 1) (hQ : Q.trace = 1)
    (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M)
    (hPlo : (P - m • ((sR ⊗ₖ sB) ⊗ₖ sC)).PosSemidef)
    (hPhi : (M • ((sR ⊗ₖ sB) ⊗ₖ sC) - P).PosSemidef)
    (hQlo : (Q - m • ((sR ⊗ₖ sB) ⊗ₖ sC)).PosSemidef)
    (hQhi : (M • ((sR ⊗ₖ sB) ⊗ₖ sC) - Q).PosSemidef) :
    D(P, Q) - D(forgetBC P, forgetBC Q) ≤
      ((M + m) / (2 * m)) *
        ((D(P, Q) - D(forgetB P, forgetB Q)) + (D(P, Q) - D(forgetC P, forgetC Q))) := by
  have hS : ((sR ⊗ₖ sB) ⊗ₖ sC).PosDef := (hsR.kronecker hsB).kronecker hsC
  have hStrace : ((sR ⊗ₖ sB) ⊗ₖ sC).trace = 1 := by
    simp only [Matrix.trace_kronecker, htrR, htrB, htrC, mul_one]
  have hne : Nonempty ((R × B) × C) := state_nonempty ⟨hS.posSemidef, hStrace⟩
  have : Nonempty B := hne.map (fun x => x.1.2)
  have : Nonempty C := hne.map Prod.snd
  refine relativeEntropy_tensorization_of_kernel ((sR ⊗ₖ sB) ⊗ₖ sC) P Q
    hS hP hQ m M hm hPlo hPhi hQlo hQhi ?_
  intro Z H u hZ hlo hhi hu
  exact kernel_tensorization sR sB sC hsR hsB hsC Z H hZ m M u hm hmM hu hlo hhi

end D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich
