/- GID: D5/S3/Quantum/Analysis/Hankel/SignedEigenbasis
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed subspaces, eigenvalue multiplicities and accumulation at zero. -/

import D5.S3.Quantum.Analysis.CompactEigenbasis
import D5.S3.Quantum.Analysis.Hankel.AdjointInjectivity
import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries
import D5.S3.Quantum.Analysis.Hankel.WeightedAnalysis
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Maps.Proper.Basic

/-! Inertia and compact spectral accumulation for the shifted operator series. -/

section

open InnerProductSpace
open scoped InnerProductSpace lp

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def middleForm (R : ℝ) (hR : 0 ≤ R) (z : CoefficientSpace) : ℝ :=
  (⟪z, middleOperator R hR z⟫_ℂ).re

private theorem middleForm_continuous (R : ℝ) (hR : 0 ≤ R) : Continuous (middleForm R hR) :=
  Complex.continuous_re.comp (continuous_id.inner (middleOperator R hR).continuous)

private theorem middle_single_pair (R : ℝ) (hR : 0 ≤ R) (i j : ℕ) (x y : Block) :
    ⟪lp.single 2 i x, middleOperator R hR (lp.single 2 j y)⟫_ℂ =
      if i = j then ⟪x, WithLp.toLp 2 (shiftBlock (2 * R * rate i) y.ofLp)⟫_ℂ else 0 := by
  rw [lp.inner_single_left]
  have hval : (middleOperator R hR (lp.single 2 j y) i).ofLp =
      shiftBlock (2 * R * rate i) ((lp.single 2 j y : CoefficientSpace) i).ofLp := middleOperator_apply _ _ _ _
  by_cases hij : i = j
  · subst j
    simp only [lp.single_apply_self] at hval
    simp only [ite_true]
    have h : middleOperator R hR (lp.single 2 i y) i =
        WithLp.toLp 2 (shiftBlock (2 * R * rate i) y.ofLp) :=
      WithLp.ofLp_injective 2 hval
    exact congrArg (inner ℂ x) h
  · simp only [ite_eq_right hij, lp.single_apply_ne _ _ _ hij] at hval ⊢
    have h := WithLp.ofLp_injective 2 (show _ = WithLp.ofLp (0 : Block) by
      rw [hval]
      simp [shiftBlock])
    rw [h, inner_zero_right]

private theorem middle_single_real (R : ℝ) (i : ℕ) (x : Block) :
    (⟪x, WithLp.toLp 2 (shiftBlock (2 * R * rate i) x.ofLp)⟫_ℂ).re =
      blockForm x.ofLp (shiftBlock (2 * R * rate i) x.ofLp) := by
  rw [WithLp.prod_inner_apply]
  simp [blockForm]
  ring

private theorem signed_block_value (R : ℝ) (hR : 0 ≤ R) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (q : ℕ) :
    ∃ x : Block, 0 < σ * blockForm x.ofLp (shiftBlock (2 * R * rate q) x.ofLp) := by
  obtain ⟨p, n, hp, hn⟩ := shiftBlock_both_signs (2 * R * rate q) (by positivity [rate_pos q])
  rcases hσ with rfl | rfl
  · exact ⟨WithLp.toLp 2 p, by simpa using hp⟩
  · exact ⟨WithLp.toLp 2 n, by simpa using hn⟩

private theorem middleForm_has_signed_finite_families (R : ℝ) (hR : 0 ≤ R)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) :
    ∃ w : Fin n → CoefficientSpace, ∀ c : Fin n → ℂ, c ≠ 0 →
      0 < σ * middleForm R hR (∑ i, c i • w i) := by
  classical
  choose z hz using signed_block_value R hR σ hσ
  let w : Fin n → CoefficientSpace := fun i => lp.single 2 i.val (z i.val)
  refine ⟨w, ?_⟩
  intro c hc
  unfold middleForm
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  have hdiag (i : Fin n) :
      (∑ j : Fin n, (starRingEnd ℂ) (c i) * (c j * ⟪w i, middleOperator R hR (w j)⟫_ℂ)) =
        (starRingEnd ℂ) (c i) * (c i * ⟪z i.val,
          WithLp.toLp 2 (shiftBlock (2 * R * rate i.val) (z i.val).ofLp)⟫_ℂ) := by
    simp only [w, middle_single_pair]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      rw [ite_eq_right (fun hh => hij (Fin.ext hh.symm))]
      simp
    · simp
  have hswap :
      (∑ j : Fin n, ∑ i : Fin n,
        c j * ((starRingEnd ℂ) (c i) * ⟪w i, middleOperator R hR (w j)⟫_ℂ)) =
      (∑ i : Fin n, ∑ j : Fin n,
        (starRingEnd ℂ) (c i) * (c j * ⟪w i, middleOperator R hR (w j)⟫_ℂ)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hswap]
  simp_rw [hdiag, Complex.re_sum, Finset.mul_sum]
  have term (j : Fin n) :
      ((starRingEnd ℂ) (c j) * (c j * ⟪z j.val,
        WithLp.toLp 2 (shiftBlock (2 * R * rate j.val) (z j.val).ofLp)⟫_ℂ)).re =
        ‖c j‖ ^ 2 * blockForm (z j.val).ofLp (shiftBlock (2 * R * rate j.val) (z j.val).ofLp) := by
    have hconj : (starRingEnd ℂ) (c j) * c j = (↑(‖c j‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Complex.conj_mul' (c j)
    rw [← mul_assoc, hconj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, middle_single_real]
  simp_rw [term]
  have hci : ∃ i, c i ≠ 0 := by
    by_contra! h
    apply hc
    exact funext h
  obtain ⟨i, hi⟩ := hci
  apply Finset.sum_pos'
  · intro j _
    have hv := hz j.val
    nlinarith [mul_nonneg (sq_nonneg ‖c j‖) hv.le]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    have hv := hz i.val
    have hc' : 0 < ‖c i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
    nlinarith [mul_pos hc' hv]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Set Filter
open scoped Topology BigOperators

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def positiveCombinations {n : ℕ} (Q : E → ℝ) : Set (Fin n → E) :=
  {w | ∀ c : Fin n → ℂ, ‖c‖ = 1 → 0 < Q (∑ i, c i • w i)}

private theorem positiveCombinations_isOpen {n : ℕ} {Q : E → ℝ} (hQ : Continuous Q) :
    IsOpen (positiveCombinations (n := n) Q) := by
  let sphere : Set (Fin n → ℂ) := Metric.sphere 0 1
  have hcompact : IsCompact sphere := isCompact_sphere _ _
  let : CompactSpace sphere := isCompact_iff_compactSpace.mp hcompact
  let nonpositive : Set ((Fin n → E) × sphere) :=
    {p | Q (∑ i, ((p.2 : Fin n → ℂ) i) • p.1 i) ≤ 0}
  have hvalue : Continuous (fun p : (Fin n → E) × sphere =>
      Q (∑ i, ((p.2 : Fin n → ℂ) i) • p.1 i)) := by
    apply hQ.comp
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply i).comp continuous_fst)
  have hclosed : IsClosed nonpositive := isClosed_le hvalue continuous_const
  have hs : positiveCombinations Q = (Prod.fst '' nonpositive)ᶜ := by
    ext w
    constructor
    · intro hw h
      obtain ⟨⟨v, c⟩, hp, rfl⟩ := h
      have hc : ‖(c : Fin n → ℂ)‖ = 1 := by
        have hc := c.property
        simpa only [sphere, Metric.mem_sphere, dist_zero_right] using hc
      exact (not_le_of_gt (hw c hc)) hp
    · intro hw c hc
      by_contra! hb
      have hcs : c ∈ sphere := by simpa only [sphere, Metric.mem_sphere, dist_zero_right] using hc
      exact hw ⟨(w, ⟨c, hcs⟩), hb, rfl⟩
  rw [hs]
  exact (isClosedMap_fst_of_compactSpace _ hclosed).isOpen_compl

private theorem exists_denseRange_positive_combinations {D : Type*} {A : D → E} (hd : DenseRange A)
    {n : ℕ} {Q : E → ℝ} (hQ : Continuous Q) (w : Fin n → E)
    (hw : ∀ c : Fin n → ℂ, ‖c‖ = 1 → 0 < Q (∑ i, c i • w i)) :
    ∃ v : Fin n → D, ∀ c : Fin n → ℂ, ‖c‖ = 1 → 0 < Q (∑ i, c i • A (v i)) := by
  have dense := DenseRange.piMap (fun _ : Fin n => hd)
  exact dense.exists_mem_open (positiveCombinations_isOpen hQ) ⟨w, hw⟩

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace lp

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def shiftedForm (R : ℝ) (u : H) : ℝ :=
  (⟪u, shiftedOperator R u⟫_ℂ).re

private theorem shiftedForm_eq (R : ℝ) (hR : 0 ≤ R) (u : H) :
    shiftedForm R u =
      (1 / (4 * Real.pi ^ 2)) * middleForm R hR (weightedAnalysis u) := by
  unfold shiftedForm middleForm
  rw [shiftedOperator_eq_weighted_factorization R hR]
  simp only [smul_apply, comp_apply, inner_smul_right, adjoint_inner_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem shiftedForm_has_signed_finite_families (R : ℝ) (hR : 0 ≤ R)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) :
    ∃ v : Fin n → H, ∀ c : Fin n → ℂ, ‖c‖ = 1 →
      0 < σ * shiftedForm R (∑ i, c i • v i) := by
  obtain ⟨w, hw⟩ := middleForm_has_signed_finite_families R hR σ hσ n
  have hcont : Continuous (fun z : CoefficientSpace => σ * middleForm R hR z) :=
    continuous_const.mul (middleForm_continuous R hR)
  obtain ⟨v, hv⟩ := exists_denseRange_positive_combinations weightedAnalysis_denseRange hcont w
    (fun c hc => hw c (by intro hz; simp [hz] at hc))
  refine ⟨v, ?_⟩
  intro c hc
  rw [shiftedForm_eq R hR, map_sum]
  simp only [map_smul]
  rw [mul_left_comm]
  exact mul_pos (by positivity) (hv c hc)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}

private theorem eigenbasis_form_hasSum (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E)
    (eigenvalue : ι → ℝ) (heig : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i)
    (x : E) :
    HasSum (fun i => eigenvalue i * ‖⟪b i, x⟫_ℂ‖ ^ 2) (⟪x, T x⟫_ℂ).re := by
  have h := ((b.hasSum_repr x).mapL T).mapL (innerSL ℂ x)
  have hr := h.mapL Complex.reCLM
  convert hr using 1
  · funext i
    simp only [map_smul, heig, b.repr_apply_apply, innerSL_apply_apply, Complex.reCLM_apply,
      smul_eq_mul]
    have hc : ⟪b i, x⟫_ℂ * ⟪x, b i⟫_ℂ = (↑(‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = (starRingEnd ℂ) ⟪b i, x⟫_ℂ * ⟪b i, x⟫_ℂ := by
          rw [inner_conj_symm, mul_comm]
        _ = _ := by exact_mod_cast Complex.conj_mul' ⟪b i, x⟫_ℂ
    rw [mul_left_comm, hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rfl

private theorem eigenbasis_form_nonpos_of_signed_coordinates_zero
    (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E)
    (eigenvalue : ι → ℝ) (heig : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) (σ : ℝ)
    (x : E) (hx : ∀ i, 0 < σ * eigenvalue i → ⟪b i, x⟫_ℂ = 0) :
    σ * (⟪x, T x⟫_ℂ).re ≤ 0 := by
  have h := (eigenbasis_form_hasSum b T eigenvalue heig x).mul_left σ
  rw [← h.tsum_eq]
  apply tsum_nonpos
  intro i
  rw [← mul_assoc]
  by_cases hi : 0 < σ * eigenvalue i
  · simp [hx i hi]
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace Set
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem signed_eigenbasis_indices_infinite {ι : Type*} (R : ℝ) (hR : 0 ≤ R)
    (b : HilbertBasis ι ℂ H) (eigenvalue : ι → ℝ)
    (heig : ∀ i, shiftedOperator R (b i) = (eigenvalue i : ℂ) • b i)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Set.Infinite {i | 0 < σ * eigenvalue i} := by
  classical
  intro hfin
  let S : Set ι := {i | 0 < σ * eigenvalue i}
  letI : Fintype S := hfin.fintype
  let n := Fintype.card S + 1
  obtain ⟨v, hv⟩ := shiftedForm_has_signed_finite_families R hR σ hσ n
  let V : (Fin n → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ v
  let coordinates : H →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun i => (innerSL ℂ (b i)).toLinearMap
  let C := coordinates.comp V
  have hnot : ¬ Function.Injective C := by
    intro hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hdim
    omega
  have hex : ∃ c, c ≠ 0 ∧ C c = 0 := by
    by_contra! h
    exact hnot ((injective_iff_map_eq_zero C).2 (fun c hc => by
      by_contra! hn
      exact h c hn hc))
  obtain ⟨c, hcz, hc⟩ := hex
  let k : ℂ := (↑‖c‖ : ℂ)⁻¹
  let u := k • c
  have hcn : ‖c‖ ≠ 0 := (norm_ne_zero_iff.mpr hcz)
  have hun : ‖u‖ = 1 := by
    change ‖k • c‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hcn
  have hz : C u = 0 := by
    change C (k • c) = 0
    rw [map_smul, hc, smul_zero]
  have hvanish (i : ι) (hi : 0 < σ * eigenvalue i) :
      ⟪b i, V u⟫_ℂ = 0 :=
    congrFun hz (⟨i, hi⟩ : S)
  have hlow := eigenbasis_form_nonpos_of_signed_coordinates_zero b (shiftedOperator R)
    eigenvalue heig σ (V u) hvanish
  have hup := hv u hun
  change 0 < σ * (⟪V u, shiftedOperator R (V u)⟫_ℂ).re at hup
  exact (not_lt_of_ge hlow) hup

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace ContinuousLinearMap Set
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

theorem shiftedOperator_exists_signed_eigenbasis (R : ℝ) (hR : 0 ≤ R) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H) (eigenvalue : w → ℝ),
      (∀ i, shiftedOperator R (b i) = (eigenvalue i : ℂ) • b i) ∧
      (∀ i, eigenvalue i ≠ 0) ∧ Set.Infinite {i | 0 < eigenvalue i} ∧
      Set.Infinite {i | eigenvalue i < 0} := by
  have hself : IsSelfAdjoint (shiftedOperator R) := by
    change star (shiftedOperator R) = shiftedOperator R
    rw [star_eq_adjoint, shiftedOperator_selfAdjoint R hR]
  obtain ⟨w,b,s,heig⟩ :=
    D5.S3.Quantum.Analysis.CompactEigenbasis.exists_setIndex_real_eigenbasis_rclike
      (shiftedOperator_compact R hR) hself.isSymmetric
  refine ⟨w,b,s,heig, ?_, ?_, ?_⟩
  · intro i hi
    have hz : shiftedOperator R (b i) = 0 := by simpa [hi] using heig i
    have hbi := shiftedOperator_injective R hR (hz.trans (map_zero _).symm)
    exact (b.orthonormal.ne_zero i) hbi
  · simpa using signed_eigenbasis_indices_infinite R hR b s heig 1 (Or.inl rfl)
  · simpa using signed_eigenbasis_indices_infinite R hR b s heig (-1) (Or.inr rfl)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace ContinuousLinearMap Set
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem finite_large_eigenbasis_values {ι : Type*} (T : H →L[ℂ] H)
    (hT : IsCompactOperator T) (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ)
    (eig : ∀ i, T (b i) = (eigval i : ℂ) • b i) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ |eigval i|}.Finite := by
  classical
  obtain ⟨cover, hfinite, hc⟩ := Metric.totallyBounded_iff.mp
    (hT.isCompact_closure_image_closedBall (1 : ℝ)).totallyBounded (ε / 2) (half_pos hε)
  let S := {i | ε ≤ |eigval i|}
  have hcenter (i : S) : ∃ z : cover, dist (T (b i)) z < ε / 2 := by
    have hi : T (b i) ∈ closure (T '' Metric.closedBall 0 1) :=
      subset_closure ⟨b i, by simp [Metric.mem_closedBall, dist_zero_right, b.orthonormal.norm_eq_one], rfl⟩
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hc hi)
    obtain ⟨hzcover, hdist⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z, hzcover⟩, hdist⟩
  let center (i : S) : cover := (hcenter i).choose
  have hdist (i : S) : dist (T (b i)) (center i) < ε / 2 := (hcenter i).choose_spec
  have hinj : Function.Injective center := by
    intro i j hEq
    by_contra hij
    have hij' : (i : ι) ≠ (j : ι) := fun h => hij (Subtype.ext h)
    have hnear : dist (T (b i)) (T (b j)) < ε := by
      have hj := hdist j
      rw [← hEq, dist_comm] at hj
      linarith [dist_triangle (T (b i)) (center i : H) (T (b j)), hdist i]
    have hcoord : ⟪b i, T (b i) - T (b j)⟫_ℂ = (eigval i : ℂ) := by
      rw [inner_sub_right, eig, eig, inner_smul_right, inner_smul_right,
        b.orthonormal.inner_eq_zero hij', inner_self_eq_norm_sq_to_K,
        b.orthonormal.norm_eq_one]
      simp
    have hfar : |eigval i| ≤ dist (T (b i)) (T (b j)) := by
      have hh := norm_inner_le_norm (𝕜 := ℂ) (b i) (T (b i) - T (b j))
      simpa [hcoord, b.orthonormal.norm_eq_one, Complex.norm_real, Real.norm_eq_abs,
        dist_eq_norm] using hh
    exact (not_lt_of_ge (i.property.trans hfar)) hnear
  let : Finite cover := hfinite.to_subtype
  have : Finite S := Finite.of_injective center hinj
  exact Set.toFinite S

private theorem hasEigenvalue_of_basis_equation {ι : Type*} (T : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (eigval : ι → ℝ)
    (eig : ∀ i, T (b i) = (eigval i : ℂ) • b i) (i : ι) :
    Module.End.HasEigenvalue T.toLinearMap (eigval i : ℂ) :=
  Module.End.hasEigenvalue_of_hasEigenvector <| Module.End.hasEigenvector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mpr (eig i), b.orthonormal.ne_zero i⟩

theorem shiftedOperator_signed_eigenvalues_approach_zero (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > (0 : ℝ),
      (∃ t ∈ Ioo 0 ε, Module.End.HasEigenvalue (shiftedOperator R).toLinearMap (t : ℂ)) ∧
      (∃ t ∈ Ioo (-ε) 0, Module.End.HasEigenvalue (shiftedOperator R).toLinearMap (t : ℂ)) := by
  obtain ⟨w,b,eigval,eig,_,hpos,hneg⟩ := shiftedOperator_exists_signed_eigenbasis R hR
  intro ε hε
  have hlarge := finite_large_eigenbasis_values (shiftedOperator R)
    (shiftedOperator_compact R hR) b eigval eig hε
  obtain ⟨i, hi, hi'⟩ := hpos.exists_notMem_finite hlarge
  obtain ⟨j, hj, hj'⟩ := hneg.exists_notMem_finite hlarge
  change 0 < eigval i at hi
  change eigval j < 0 at hj
  change ¬ ε ≤ |eigval i| at hi'
  change ¬ ε ≤ |eigval j| at hj'
  rw [abs_of_pos hi] at hi'
  rw [abs_of_neg hj] at hj'
  exact ⟨⟨eigval i, ⟨hi, lt_of_not_ge hi'⟩, hasEigenvalue_of_basis_equation _ b _ eig i⟩,
    ⟨eigval j, ⟨by linarith, hj⟩, hasEigenvalue_of_basis_equation _ b _ eig j⟩⟩

theorem shiftedOperator_zero_mem_spectrum (R : ℝ) (hR : 0 ≤ R) :
    (0 : ℂ) ∈ spectrum ℂ (shiftedOperator R) := by
  apply (spectrum.isClosed (𝕜 := ℂ) (shiftedOperator R)).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨⟨t, ht, hte⟩, _⟩ := shiftedOperator_signed_eigenvalues_approach_zero R hR ε hε
  refine ⟨(t : ℂ), ?_, ?_⟩
  · exact ((shiftedOperator_compact R hR).hasEigenvalue_iff_mem_spectrum
      (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1))).mp hte
  · simpa [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2

end
end D5.S3.Quantum.Analysis.Hankel

end
