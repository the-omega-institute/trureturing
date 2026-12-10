/- GID: D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatPPTPurity
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatPPTPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Odd-dimensional purity bound for real product-flat Grams with positive partial transpose. -/

import D5.S3.QuantumBounds.SpectralTracePrefix
import D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity

open scoped BigOperators ComplexOrder

/-- A centered bounded spectrum has at most twice the integer half-cardinality in squared mass. -/
private theorem sum_sq_le_two_mul_div_two {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hl : ∀ i, -1 ≤ x i) (hu : ∀ i, x i ≤ 1)
    (hz : ∑ i, x i = 0) : ∑ i, x i ^ 2 ≤ 2 * (↑(Fintype.card ι / 2) : ℝ) := by
  let p := Finset.univ.filter (fun i => 0 ≤ x i)
  let q := Finset.univ.filter (fun i => ¬ 0 ≤ x i)
  have hp : ∀ i ∈ p, 0 ≤ x i := fun i hi => (Finset.mem_filter.mp hi).2
  have hq : ∀ i ∈ q, x i < 0 := fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2
  have hsplit (f : ι → ℝ) : (∑ i ∈ p, f i) + (∑ i ∈ q, f i) = ∑ i, f i := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ x i) f
  have hcard : p.card + q.card = Fintype.card ι := by
    simpa [p, q] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ι))) (fun i => 0 ≤ x i)
  have hbal : (∑ i ∈ p, x i) = ∑ i ∈ q, -x i := by
    rw [Finset.sum_neg_distrib]
    have h := hsplit x
    rw [hz] at h
    linarith only [h]
  have hsumP : ∑ i ∈ p, x i ≤ (p.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := p) (fun i _ => hu i)
  have hsumQ : ∑ i ∈ q, -x i ≤ (q.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := q) (fun i _ => show -x i ≤ 1 by linarith only [hl i])
  have hhalf : (∑ i ∈ p, x i) ≤ (↑(Fintype.card ι / 2) : ℝ) := by
    by_cases hpSmall : p.card ≤ Fintype.card ι / 2
    · exact hsumP.trans (by exact_mod_cast hpSmall)
    · have hqSmall : q.card ≤ Fintype.card ι / 2 := by omega
      rw [hbal]
      exact hsumQ.trans (by exact_mod_cast hqSmall)
  have hplus : (∑ i ∈ p, x i ^ 2) ≤ ∑ i ∈ p, x i := by
    refine Finset.sum_le_sum fun i hi => ?_
    nlinarith only [mul_nonneg (hp i hi) (sub_nonneg.mpr (hu i))]
  have hminus : (∑ i ∈ q, x i ^ 2) ≤ ∑ i ∈ q, -x i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h : 0 ≤ x i + 1 := by linarith only [hl i]
    nlinarith only [mul_nonneg (neg_nonneg.mpr (hq i hi).le) h]
  rw [← hsplit (fun i => x i ^ 2)]
  rw [← hbal] at hminus
  linarith only [hplus, hminus, hhalf]

open Matrix

private theorem eigenvalues_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (hcomp : ((2 : ℝ) • (1 : Matrix ι ι ℝ) - C).PosSemidef) (i : ι) :
    hC.eigenvalues i ≤ 2 := by
  let v : ι → ℝ := ⇑(hC.eigenvectorBasis i)
  have hm : C *ᵥ v = hC.eigenvalues i • v := hC.mulVec_eigenvectorBasis i
  have hv : v ≠ 0 := by
    intro he
    apply hC.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun he j
  have hvpos : 0 < v ⬝ᵥ v := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have h := hcomp.dotProduct_mulVec_nonneg v
  rw [star_trivial v, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hm,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  by_contra! hlt
  nlinarith only [h, mul_pos (sub_pos.mpr hlt) hvpos]

private theorem trace_sq_le_card_add_two_mul_div_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (hcomp : ((2 : ℝ) • (1 : Matrix ι ι ℝ) - C).PosSemidef)
    (htrace : C.trace = Fintype.card ι) :
    (C ^ 2).trace ≤ (Fintype.card ι : ℝ) + 2 * (↑(Fintype.card ι / 2) : ℝ) := by
  let e := hC.isHermitian.eigenvalues
  have hsum : (∑ i, e i) = (Fintype.card ι : ℝ) := by
    simpa only [e, RCLike.ofReal_real_eq_id, id_eq] using
      hC.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  have hzero : (∑ i, (e i - 1)) = 0 := by simp [Finset.sum_sub_distrib, hsum]
  have h := sum_sq_le_two_mul_div_two (fun i => e i - 1)
    (fun i => by have hn := hC.eigenvalues_nonneg i; dsimp [e]; linarith only [hn])
    (fun i => by have hu := eigenvalues_le_two hC.isHermitian hcomp i; dsimp [e]; linarith only [hu])
    hzero
  have hid : (∑ i, (e i - 1) ^ 2) =
      (∑ i, e i ^ 2) - (Fintype.card ι : ℝ) := by
    have hpt (i : ι) : (e i - 1) ^ 2 = e i ^ 2 - 2 * e i + 1 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [D5.S3.QuantumBounds.SpectralTracePrefix.trace_sq_eq_sum_eigenvalue_sq hC.isHermitian]
  change (∑ i, e i ^ 2) ≤ _
  rw [hid] at h
  linarith only [h]

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
  (partialTranspose_ofReal_flat_gram)

private theorem posSemidef_of_real_extension {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (h : (A.map Complex.ofReal).PosSemidef) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun v => ?_
  have hv := h.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))
  apply Complex.zero_le_real.mp
  simpa only [Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    star_trivial] using hv

/-- The raw real product-flat PPT Gram has squared raw trace at most
the dimension plus twice its integer half. In odd dimensions this improves the
bound from the positive interval alone by one. -/
theorem raw_purity_le_of_real_product_flat_ppt {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (C : Matrix (m × n) (m × n) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ u v, productVector u v ⬝ᵥ (C *ᵥ productVector u v) =
      (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (hppt : (partialTranspose (C.map Complex.ofReal)).PosSemidef) :
    (C ^ 2).trace ≤ (Fintype.card (m × n) : ℝ) + 2 * (↑(Fintype.card (m × n) / 2) : ℝ) := by
  have hdiag (ij : m × n) : C ij ij = 1 := by
    have hproduct : productVector (Pi.single ij.1 1) (Pi.single ij.2 1) = Pi.single ij 1 := by
      rcases ij with ⟨i, j⟩
      funext ⟨k, l⟩
      by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
        simp [productVector, Prod.mk.injEq, h₁, h₂]
    simpa [hproduct, Matrix.mulVec_single_one, Matrix.col_apply] using
      hflat (Pi.single ij.1 1) (Pi.single ij.2 1)
  have htrace : C.trace = (Fintype.card (m × n) : ℝ) := by
    simp [Matrix.trace, Matrix.diag_apply, hdiag]
  have hsym : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  let A := (2 : ℝ) • (1 : Matrix (m × n) (m × n) ℝ) - C
  have hA : A.IsHermitian := by
    exact (Matrix.isHermitian_one.smul (by simp : IsSelfAdjoint (2 : ℝ))).sub hC.isHermitian
  have heq : partialTranspose (C.map Complex.ofReal) = A.map Complex.ofReal := by
    rw [partialTranspose_ofReal_flat_gram C hsym hflat]
    ext i j
    by_cases hij : i = j <;>
      simp [A, hij, Complex.ofReal_sub]
  rw [heq] at hppt
  exact trace_sq_le_card_add_two_mul_div_two C hC (posSemidef_of_real_extension hA hppt) htrace

end D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity
