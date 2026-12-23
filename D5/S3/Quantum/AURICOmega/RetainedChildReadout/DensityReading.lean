/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A trace-one positive joint matrix realizes exactly the rank-constrained Gram tables, with orthogonal mixture budgets adding. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.GramFactors

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H : Type*} [Fintype I] [Fintype H]

noncomputable def densityReading (Y : Matrix (I × H) (I × H) ℂ) (i j : I) : ℝ :=
  frobeniusSquare (block Y i j) / (trace (Y*Y)).re

def DensityAttainable (p : I → I → ℝ) : Prop :=
  ∃ Y : Matrix (I × H) (I × H) ℂ,
    Y.PosSemidef ∧ trace Y = 1 ∧ ∀ i j, densityReading Y i j = p i j

private theorem nonzero_of_frobenius {A : Type*} [Fintype A] {Y : Matrix A A ℂ} (h : Y ≠ 0) :
    0 < frobeniusSquare Y := by
  have hn : 0 ≤ frobeniusSquare Y :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _
  apply lt_of_le_of_ne hn
  intro hh
  apply h
  ext a c
  have lower : Complex.normSq (Y a c) ≤ frobeniusSquare Y :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun c => Complex.normSq (Y a c))
      (fun c _ => Complex.normSq_nonneg _) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ c, Complex.normSq (Y a c))
        (fun a _ => Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _) (Finset.mem_univ a))
  have eq : Complex.normSq (Y a c) = 0 := le_antisymm (hh ▸ lower) (Complex.normSq_nonneg _)
  have nz : Y a c = 0 := Complex.normSq_eq_zero.mp eq
  exact nz

private theorem frobenius_scale {A C : Type*} [Fintype A] [Fintype C]
    (t : ℝ) (Y : Matrix A C ℂ) :
    frobeniusSquare (t • Y) = t^2 * frobeniusSquare Y := by
  unfold frobeniusSquare
  simp_rw [Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
    Finset.mul_sum, pow_two]

omit [Fintype I] [Fintype H] in
private theorem block_scale (Y : Matrix (I × H) (I × H) ℂ) (t : ℝ) (i j : I) :
    block (t • Y) i j = t • block Y i j := rfl

private theorem denominator_eq {Y : Matrix (I × H) (I × H) ℂ} (h : Y.PosSemidef) :
    (trace (Y*Y)).re = frobeniusSquare Y := by
  simpa only [h.isHermitian.eq] using frobenius_trace Y

theorem density_reading_total {p : I → I → ℝ} (physical : DensityAttainable (H := H) p) :
    ∑ i, ∑ j, p i j = 1 := by
  obtain ⟨Y,positive,trace_one,read⟩ := physical
  have Y0 : Y ≠ 0 := by intro h; simp [h] at trace_one
  have f0 := (nonzero_of_frobenius Y0).ne'
  simp_rw [← read, densityReading, denominator_eq positive, ← Finset.sum_div]
  rw [squared_blocks_total, div_self f0]

theorem density_to_gram {p : I → I → ℝ} (physical : DensityAttainable (H := H) p) :
    ∃ G : I → Matrix (I × H) (I × H) ℂ,
      (∀ i, (G i).PosSemidef) ∧ (∀ i, (G i).rank ≤ Fintype.card H) ∧
      ∀ i j, (trace (G i * G j)).re = p i j := by
  classical
  obtain ⟨Y,hy,tr,read⟩ := physical
  have Y0 : Y ≠ 0 := by intro h; rw [h, Matrix.trace_zero] at tr; norm_num at tr
  let f := frobeniusSquare Y
  have f0 : 0 < f := nonzero_of_frobenius Y0
  let t : ℝ := (Real.sqrt f)⁻¹
  have t0 : 0 ≤ t := by unfold t; positivity
  let Z := t • Y
  have hz : Z.PosSemidef := hy.smul t0
  obtain ⟨C,hC⟩ := factor_at_rank (H := I × H) Z hz (Matrix.rank_le_card_height Z)
  let B := Cᴴ
  have bf : B*Bᴴ = Z := by dsimp [B]; simpa using hC
  have t_sq : t^2 = 1/f := by unfold t; rw [inv_pow, Real.sq_sqrt f0.le, one_div]
  refine ⟨gramFactor B,gramFactor_positive B,gramFactor_rank B,?_⟩
  intro i j
  rw [← block_gram_trace, bf, show Z = t • Y by rfl, block_scale, frobenius_scale, t_sq, ← read]
  rw [densityReading, denominator_eq hy]
  change _ = _ / f
  ring

private theorem trace_normalization {Y : Matrix (I × H) (I × H) ℂ}
    (hy : Y.PosSemidef) (Y0 : Y ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ (t • Y).PosSemidef ∧ trace (t • Y) = 1 := by
  have ht : 0 ≤ trace Y := hy.trace_nonneg
  obtain ⟨hre,him⟩ := Complex.nonneg_iff.mp ht
  have good : 0 < (trace Y).re := by
    apply lt_of_le_of_ne hre
    intro r
    apply Y0
    apply hy.trace_eq_zero_iff.mp
    exact Complex.ext r.symm him.symm
  refine ⟨(trace Y).re⁻¹, (inv_pos.mpr good).ne', hy.smul (inv_nonneg.mpr good.le),?_⟩
  rw [Matrix.trace_smul, Complex.real_smul]
  have e : trace Y = ((trace Y).re : ℂ) := Complex.ext (by simp) (by simp [him])
  nth_rw 2 [e]
  exact_mod_cast (inv_mul_cancel₀ good.ne')

theorem gram_to_density {K : Type*} [Fintype K] {p : I → I → ℝ}
    (total : ∑ i, ∑ j, p i j = 1) (G : I → Matrix K K ℂ)
    (positive : ∀ i, (G i).PosSemidef) (rank_bound : ∀ i, (G i).rank ≤ Fintype.card H)
    (eq : ∀ i j, (trace (G i * G j)).re = p i j) :
    DensityAttainable (H := H) p := by
  classical
  choose F hf using fun i => factor_at_rank (H := H) (G i) (positive i) (rank_bound i)
  let B : Matrix (I × H) K ℂ := fun v k => F v.1 v.2 k
  let Y := B * Bᴴ
  have hy : Y.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have identified (i : I) : gramFactor B i = G i := by
    change (F i)ᴴ * F i = G i
    exact hf i
  have reading (i j : I) : frobeniusSquare (block Y i j) = p i j := by
    rw [show Y = B*Bᴴ by rfl, block_gram_trace, identified i, identified j, eq]
  have energy : frobeniusSquare Y = 1 := by
    rw [← squared_blocks_total]
    simpa only [reading] using total
  have Y0 : Y ≠ 0 := by intro h; simp [h, frobeniusSquare] at energy
  obtain ⟨t,t0,positive',unit⟩ := trace_normalization hy Y0
  refine ⟨t • Y,positive',unit,fun i j => ?_⟩
  rw [densityReading, denominator_eq positive', block_scale, frobenius_scale, frobenius_scale,
    energy, reading, mul_one]
  field_simp

/-- The trace of the product of two Hermitian complex matrices is real. -/
theorem trace_hermitian_product_real
    {K : Type*} [Fintype K] {A B : Matrix K K ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    trace (A * B) = ((trace (A * B)).re : ℂ) := by
  have fixed : star (trace (A * B)) = trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq, hA.eq,
      Matrix.trace_mul_comm]
  have imag := congrArg Complex.im fixed
  change -(trace (A * B)).im = (trace (A * B)).im at imag
  exact Complex.ext (by simp) (by simp only [Complex.ofReal_im]; linarith)

/-- For a normalized table, the physical readout condition is equivalent
to a family of positive Gram factors of common size `card I * card H`,
each of rank at most `card H`. -/
theorem attainable_iff_rank_bounded_gram {p : I → I → ℝ}
    (total : ∑ i, ∑ j, p i j = 1) :
    DensityAttainable (H := H) p ↔
      ∃ G : I → Matrix (I × H) (I × H) ℂ,
        (∀ i, (G i).PosSemidef) ∧ (∀ i, (G i).rank ≤ Fintype.card H) ∧
        ∀ i j, trace (G i * G j) = (p i j : ℂ) := by
  constructor
  · intro physical
    obtain ⟨G,positive,rank,readout⟩ := density_to_gram physical
    refine ⟨G,positive,rank,fun i j => ?_⟩
    rw [trace_hermitian_product_real (positive i).isHermitian (positive j).isHermitian, readout]
  · rintro ⟨G,positive,rank,readout⟩
    exact gram_to_density total G positive rank (fun i j => by
      simpa using congrArg Complex.re (readout i j))

end D5.S3.Quantum.AURICOmega.RetainedChildReadout

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H₁ H₂ : Type*} [Fintype I] [Fintype H₁] [Fintype H₂]

private theorem trace_diagonal_blocks {A B : Type*} [Fintype A] [Fintype B]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    trace (Matrix.fromBlocks P 0 0 Q) = trace P + trace Q := by
  unfold Matrix.trace
  rw [Fintype.sum_sum_type]
  rfl

private theorem needed_rank {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : Matrix A C ℂ) (Q : Matrix B D ℂ) :
    (Matrix.fromBlocks (Pᴴ * P) 0 0 (Qᴴ * Q)).rank ≤ Fintype.card (A ⊕ B) := by
  classical
  let X : Matrix (A ⊕ B) (C ⊕ D) ℂ := Matrix.fromBlocks P 0 0 Q
  have eq : Xᴴ * X = Matrix.fromBlocks (Pᴴ * P) 0 0 (Qᴴ * Q) := by
    simp [X, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  rw [← eq, Matrix.rank_conjTranspose_mul_self]
  exact Matrix.rank_le_card_height _

private theorem gram_scale (t : ℝ) {A B : Type*} [Fintype A]
    (P : Matrix A B ℂ) :
    (t • P)ᴴ * (t • P) = (t*t) • (Pᴴ * P) := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Orthogonal direct sums realize convex mixtures with the sum of the two
retained child dimensions. -/
theorem mix_density_tables {p₁ p₂ : I → I → ℝ}
    (attain₁ : DensityAttainable (H := H₁) p₁) (attain₂ : DensityAttainable (H := H₂) p₂)
    {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 1) :
    DensityAttainable (H := H₁ ⊕ H₂) (fun i j => α * p₁ i j + (1-α) * p₂ i j) := by
  classical
  have sum₁ := density_reading_total attain₁
  have sum₂ := density_reading_total attain₂
  obtain ⟨P, Ppos, Prank, Pread⟩ := density_to_gram attain₁
  obtain ⟨Q, Qpos, Qrank, Qread⟩ := density_to_gram attain₂
  choose F hF using fun i => factor_at_rank (H := H₁) (P i) (Ppos i) (Prank i)
  choose G hG using fun i => factor_at_rank (H := H₂) (Q i) (Qpos i) (Qrank i)
  let weight₁ := Real.sqrt (Real.sqrt α)
  let weight₂ := Real.sqrt (Real.sqrt (1-α))
  let lifted (i : I) := Matrix.fromBlocks (weight₁ • weight₁ • P i) 0 0 (weight₂ • weight₂ • Q i)
  have reconstruct (i : I) :
      lifted i = Matrix.fromBlocks ((weight₁ • F i)ᴴ * (weight₁ • F i)) 0 0
        ((weight₂ • G i)ᴴ * (weight₂ • G i)) := by
    unfold lifted
    simp only [gram_scale, hF, hG, smul_smul]
  have liftPSD (i : I) : (lifted i).PosSemidef := by
    rw [reconstruct]
    have h := Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.fromBlocks (weight₁ • F i) 0 0 (weight₂ • G i))
    simpa [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] using h
  have ranks (i : I) : (lifted i).rank ≤ Fintype.card (H₁ ⊕ H₂) := by
    rw [reconstruct]
    exact needed_rank _ _
  have w1 : weight₁*weight₁ = Real.sqrt α := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have w2 : weight₂*weight₂ = Real.sqrt (1-α) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have pair (i j : I) :
      (trace (lifted i * lifted j)).re = α * p₁ i j + (1-α) * p₂ i j := by
    unfold lifted
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      trace_diagonal_blocks, smul_zero, smul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, w1, w2,
      Real.mul_self_sqrt α0, Real.mul_self_sqrt (sub_nonneg.mpr α1), Pread, Qread]
  have normalized :
      (∑ i, ∑ j, (α * p₁ i j + (1-α) * p₂ i j)) = 1 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum₁, sum₂]
    ring
  exact gram_to_density normalized lifted liftPSD ranks pair

end D5.S3.Quantum.AURICOmega.RetainedChildReadout
