/- GID: D5/S3/Observer/Hilbert/DarsesProbabilisticNymanBeurling
   generality: I
   mirror-B: D5/B/S3/Observer/Hilbert/DarsesProbabilisticNymanBeurling
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A one-point model satisfies Darses's Gram and tail conditions, with frozen RH supplying Mellin nonvanishing. -/

import D5.S3.Observer.Hilbert.DarsesSupportedTargets
import D5.S3.Zeros.GRH
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Darses's probabilistic Nyman–Beurling model

The final question of Sébastien Darses, *Study GRH via pNB (S'il vous plaît)*,
arXiv:2612.18792v1, pp. 1–3, asks for a model satisfying (3) and (4), with
(6) and (7) unconditional. The probability space is a point of mass one.
Under the identification of a function on the point times the positive
half-line with its value at that point, the product-space inner product is
the ordinary real `L²` inner product. The limiting target is `ρ₁ - 2ρ_(1/2)`.
The frozen `riemannHypothesis` supplies zeta nonvanishing for (4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling

section GramDistances

open Filter
open scoped BigOperators InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Appending a vector multiplies the Gram determinant by its squared distance to the
previous span. The determinant identity also holds for a dependent base family. -/
private theorem det_gram_snoc {n : ℕ} (v : Fin n → E) (f : E)
    [(Submodule.span ℝ (Set.range v)).HasOrthogonalProjection] :
    (Matrix.gram ℝ (Fin.snoc v f)).det =
      (Matrix.gram ℝ v).det *
        Metric.infDist f (↑(Submodule.span ℝ (Set.range v)) : Set E) ^ 2 := by
  let V := Submodule.span ℝ (Set.range v)
  let p := V.starProjection f
  let r := f - p
  have hp : p ∈ V := V.starProjection_apply_mem f
  have hr : r ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal (K := V) f
  have horth (x : E) (hx : x ∈ V) : ⟪x, r⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hx hr
  have hdiag : ⟪f, r⟫_ℝ = ⟪r, r⟫_ℝ := by
    change ⟪f, r⟫_ℝ = ⟪f - p, r⟫_ℝ
    rw [inner_sub_left, horth p hp, sub_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v := v)).mp hp
  let w : Fin (n + 1) → E := Fin.snoc v f
  let G := Matrix.gram ℝ w
  let a : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ -c i) 1
  have hcol (k : Fin (n + 1)) : (∑ i, a i • G k i) = ⟪w k, r⟫_ℝ := by
    rw [Fin.sum_univ_castSucc]
    simp only [a, G, w, Fin.snoc_castSucc, Fin.snoc_last, Matrix.gram_apply, smul_eq_mul,
      neg_mul, one_mul, Finset.sum_neg_distrib]
    rw [show r = f - p from rfl, ← hc]
    simp only [inner_sub_right, inner_sum, real_inner_smul_right, neg_add_eq_sub]
  let M := G.updateCol (Fin.last n) (fun k ↦ ⟪w k, r⟫_ℝ)
  have hdet : M.det = G.det := by
    have ha : a (Fin.last n) = 1 := by simp only [a, Fin.snoc_last]
    have h := Matrix.det_updateCol_sum G (Fin.last n) a
    rw [funext hcol, ha, one_smul] at h
    exact h
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have heLeft (i : Fin n) : e (Sum.inl i) = i.castSucc := rfl
  have heRight (i : Fin 1) : e (Sum.inr i) = Fin.last n := by
    have hei : e.symm (Fin.last n) = Sum.inr i :=
      finSumFinEquiv_symm_last.trans (congrArg Sum.inr (Subsingleton.elim 0 i))
    exact (congrArg e hei).symm.trans (e.apply_symm_apply (Fin.last n))
  let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ ⟪f, v j⟫_ℝ
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ⟪r, r⟫_ℝ
  have hblock : M.submatrix e e = Matrix.fromBlocks (Matrix.gram ℝ v) 0 C D := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.submatrix_apply, heLeft, M, Matrix.updateCol_ne (Fin.castSucc_ne_last j),
        G, w, Matrix.gram_apply, Fin.snoc_castSucc, Matrix.fromBlocks_apply₁₁]
    · have hi : v i ∈ V := Submodule.subset_span (Set.mem_range_self i)
      simp only [Matrix.submatrix_apply, heLeft, heRight, M, Matrix.updateCol_self, w,
        Fin.snoc_castSucc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, horth (v i) hi]
    · simp only [Matrix.submatrix_apply, heLeft, heRight, M, Matrix.updateCol_ne
        (Fin.castSucc_ne_last j), G, w, Matrix.gram_apply, Fin.snoc_last, Fin.snoc_castSucc,
        Matrix.fromBlocks_apply₂₁, C, Matrix.of_apply]
    · simp only [Matrix.submatrix_apply, heRight, M, Matrix.updateCol_self, w,
        Fin.snoc_last, Matrix.fromBlocks_apply₂₂, D, Matrix.of_apply, hdiag]
  have hdist : ‖r‖ = Metric.infDist f (V : Set E) := by
    simpa only [r, p, dist_eq_norm] using V.dist_starProjection_eq_infDist f
  let : DecidableEq (Fin 1) := instDecidableEqFin 1
  let : DecidableEq (Fin n ⊕ Fin 1) := fun i j ↦ instDecidableEqSum i j
  change G.det = (Matrix.gram ℝ v).det * Metric.infDist f (V : Set E) ^ 2
  calc
    G.det = M.det := hdet.symm
    _ = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = (Matrix.fromBlocks (Matrix.gram ℝ v) 0 C D).det := congrArg Matrix.det hblock
    _ = (Matrix.gram ℝ v).det * D.det :=
      Matrix.det_fromBlocks_zero₁₂ (Matrix.gram ℝ v) C D
    _ = (Matrix.gram ℝ v).det * Metric.infDist f (V : Set E) ^ 2 := by
      rw [Matrix.det_fin_one D]
      simp only [D, Matrix.of_apply, real_inner_self_eq_norm_sq, hdist]

/-- The ratio of consecutive appended determinants divided by the corresponding base
determinant ratio equals the ratio of consecutive squared distances. -/
private theorem gram_ratio_div_gram_ratio (A B δ : ℕ → ℝ)
    (hA : ∀ j, A j = B j * δ j) (j : ℕ)
    (hB : B j ≠ 0) (hBprev : B (j - 1) ≠ 0) (hδprev : δ (j - 1) ≠ 0) :
    (A j / A (j - 1)) / (B j / B (j - 1)) = δ j / δ (j - 1) := by
  rw [hA j, hA (j - 1)]
  field_simp [hB, hBprev, hδprev]

/-- The squared-distance ratios telescope from index two, including the empty product
at index one. -/
private theorem prod_Icc_sqDist_ratios (δ : ℕ → ℝ) (hδ : ∀ j, 1 ≤ j → δ j ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.Icc 2 n, δ j / δ (j - 1)) = δ n / δ 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty_of_lt (by decide : (1 : ℕ) < 2), Finset.prod_empty,
        div_self (hδ 1 le_rfl)]
  | succ n hn ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hn), ih, Nat.add_sub_cancel]
      exact div_mul_div_cancel₀' (hδ n hn) (δ 1) (δ (n + 1))

/-- A target in the last subspace bounds the weighted product of squared-distance ratios. -/
private theorem norm_sq_mul_prod_Icc_sqDist_ratios_bounds
    (V : ℕ → Submodule ℝ E) (f q : E) (n : ℕ) (hn : 1 ≤ n) (hq : q ∈ V n)
    (hδ : ∀ j, 1 ≤ j → Metric.infDist f (V j : Set E) ^ 2 ≠ 0) :
    0 ≤ ‖f‖ ^ 2 * (∏ j ∈ Finset.Icc 2 n,
      Metric.infDist f (V j : Set E) ^ 2 / Metric.infDist f (V (j - 1) : Set E) ^ 2) ∧
    ‖f‖ ^ 2 * (∏ j ∈ Finset.Icc 2 n,
      Metric.infDist f (V j : Set E) ^ 2 / Metric.infDist f (V (j - 1) : Set E) ^ 2) ≤
      (‖f‖ ^ 2 / Metric.infDist f (V 1 : Set E) ^ 2) * dist f q ^ 2 := by
  rw [prod_Icc_sqDist_ratios (fun j ↦ Metric.infDist f (V j : Set E) ^ 2) hδ n hn,
    ← mul_div_assoc, ← div_mul_eq_mul_div₀]
  have hfactor : 0 ≤ ‖f‖ ^ 2 / Metric.infDist f (V 1 : Set E) ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdist : Metric.infDist f (V n : Set E) ≤ dist f q :=
    Metric.infDist_le_dist_of_mem hq
  exact ⟨mul_nonneg hfactor (sq_nonneg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hdist 2) hfactor⟩

/-- For a sequence converging to a point of `V 2 \ V 1`, the diagonal weighted product
of squared-distance ratios tends to zero. -/
private theorem tendsto_norm_sq_mul_prod_Icc_sqDist_ratios
    (V : ℕ → Submodule ℝ E) (hV : Monotone V)
    (hclosed : ∀ j, IsClosed (V j : Set E))
    (f : ℕ → E) (q : E) (hq₂ : q ∈ V 2) (hq₁ : q ∉ V 1)
    (hf : Tendsto f atTop (𝓝 q)) (hfV : ∀ m j, 1 ≤ j → f m ∉ V j) :
    Tendsto (fun n : ℕ ↦ ‖f n‖ ^ 2 * (∏ j ∈ Finset.Icc 2 n,
      Metric.infDist (f n) (V j : Set E) ^ 2 /
        Metric.infDist (f n) (V (j - 1) : Set E) ^ 2)) atTop (𝓝 0) := by
  have hnonempty (j : ℕ) : (V j : Set E).Nonempty := ⟨0, (V j).zero_mem⟩
  have hδ (m j : ℕ) (hj : 1 ≤ j) : Metric.infDist (f m) (V j : Set E) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (((hclosed j).notMem_iff_infDist_pos (hnonempty j)).mp (hfV m j hj)).ne'
  have hqδ : Metric.infDist q (V 1 : Set E) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (((hclosed 1).notMem_iff_infDist_pos (hnonempty 1)).mp hq₁).ne'
  have hdist₁ : Tendsto (fun n ↦ Metric.infDist (f n) (V 1 : Set E)) atTop
      (𝓝 (Metric.infDist q (V 1 : Set E))) :=
    (Metric.continuous_infDist_pt (V 1 : Set E)).continuousAt.tendsto.comp hf
  have hfactor := (hf.norm.pow 2).div (hdist₁.pow 2) hqδ
  have hdist₀ := tendsto_iff_dist_tendsto_zero.mp hf
  have hupper : Tendsto (fun n ↦
      (‖f n‖ ^ 2 / Metric.infDist (f n) (V 1 : Set E) ^ 2) * dist (f n) q ^ 2)
      atTop (𝓝 0) := by
    simpa only [Pi.div_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      hfactor.mul (hdist₀.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact (norm_sq_mul_prod_Icc_sqDist_ratios_bounds V (f n) q n
      ((by decide : (1 : ℕ) ≤ 2).trans hn) (hV hn hq₂) (hδ n)).1
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact (norm_sq_mul_prod_Icc_sqDist_ratios_bounds V (f n) q n
      ((by decide : (1 : ℕ) ≤ 2).trans hn) (hV hn hq₂) (hδ n)).2

end GramDistances

section ProbabilityModel

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
open DarsesSupportedTargets (RealCarrier V q q_mem_shell supported mem_supported_iff
  generator_not_mem mellin_integral_ne_zero_of_RH targets targets_tendsto targets_squaredDistance)
open NymanUnitIntervalMellin (Carrier unitMeasure mellinFunctional
  mellinFunctional_apply_representative pairing_integrable_representative)

/-- Paper index `k + 1` is represented by Lean index `k`. -/
abbrev generator (k : ℕ) : RealCarrier :=
  fractionalReciprocal (k + 1) (by omega)

abbrev basis (j : ℕ) : Fin j → RealCarrier := fun i => generator i.val

/-- The target is placed last. Simultaneous row and column permutation preserves
the Gram determinant. -/
def A (f : RealCarrier) (j : ℕ) : ℝ := (Matrix.gram ℝ (Fin.snoc (basis j) f)).det

theorem A_eq_target_first (f : RealCarrier) (j : ℕ) :
    A f j = (Matrix.gram ℝ (Fin.cons f (basis j))).det := by
  rw [A, Fin.snoc_eq_cons_rotate]
  exact Matrix.det_submatrix_equiv_self (finRotate (j + 1))
    (Matrix.gram ℝ (Fin.cons f (basis j)))

def B (j : ℕ) : ℝ := (Matrix.gram ℝ (basis j)).det

def squaredDistance (f : RealCarrier) (j : ℕ) : ℝ :=
  Metric.infDist f (V j : Set RealCarrier) ^ 2

private theorem A_eq_B_mul_squaredDistance (f : RealCarrier) (j : ℕ) :
    A f j = B j * squaredDistance f j := by
  let : (Submodule.span ℝ (range (basis j))).HasOrthogonalProjection :=
    show (V j).HasOrthogonalProjection from inferInstance
  exact det_gram_snoc (basis j) f

private theorem V_mono : Monotone V := by
  intro i j hij
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k.val, k.isLt.trans_le hij⟩, rfl⟩

private theorem V_closed (j : ℕ) : IsClosed (V j : Set RealCarrier) :=
  (V j).closed_of_finiteDimensional

theorem B_pos (j : ℕ) : 0 < B j := by
  induction j with
  | zero => simp [B]
  | succ j ih =>
      have hsnoc : basis (j + 1) = Fin.snoc (basis j) (generator j) := by
        funext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · rw [Fin.snoc_last]
          rfl
        · rw [Fin.snoc_castSucc]
          rfl
      have hB : B (j + 1) = B j * squaredDistance (generator j) j := by
        change (Matrix.gram ℝ (basis (j + 1))).det = _
        rw [hsnoc]
        exact A_eq_B_mul_squaredDistance (generator j) j
      have hdist : 0 < Metric.infDist (generator j) (V j : Set RealCarrier) :=
        ((V_closed j).notMem_iff_infDist_pos ⟨0, (V j).zero_mem⟩).mp
          (generator_not_mem j)
      rw [hB]
      exact mul_pos ih (pow_pos hdist 2)

theorem A_div_B (f : RealCarrier) (j : ℕ) :
    A f j / B j = squaredDistance f j := by
  rw [A_eq_B_mul_squaredDistance, mul_div_cancel_left₀ _ (B_pos j).ne']

def a (f : RealCarrier) (j : ℕ) : ℝ := A f j / A f (j - 1)

def b (j : ℕ) : ℝ := B j / B (j - 1)

def epsilon (f : RealCarrier) (j : ℕ) : ℝ :=
  1 - squaredDistance f j / squaredDistance f (j - 1)

private theorem a_div_b (f : RealCarrier) (j : ℕ)
    (hprev : squaredDistance f (j - 1) ≠ 0) :
    a f j / b j = squaredDistance f j / squaredDistance f (j - 1) :=
  gram_ratio_div_gram_ratio (A f) B (squaredDistance f)
    (A_eq_B_mul_squaredDistance f) j (B_pos j).ne' (B_pos (j - 1)).ne' hprev

private theorem squaredDistance_targets (m j : ℕ) :
    0 < squaredDistance (targets m) j ∧
      squaredDistance (targets m) (j + 1) < squaredDistance (targets m) j :=
  targets_squaredDistance m j

/-- The source parameters `α` and `β` range over the positive reals. -/
abbrev PositiveParameter := {r : ℝ // 0 < r}

/-- For positive `β`, its natural floor agrees with the ordinary floor. -/
def T (β : PositiveParameter) : supported := targets ⌊(β : ℝ)⌋₊

def alpha (_n : ℕ) : PositiveParameter := ⟨1, zero_lt_one⟩

/-- The paper uses `β(n) = n` for `n ≥ 1`. The extension at zero uses one. -/
def beta (n : ℕ) : PositiveParameter :=
  ⟨(max 1 n : ℕ), Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n))⟩

private theorem T_beta (n : ℕ) (hn : 1 ≤ n) : T (beta n) = targets n := by
  change targets ⌊((max 1 n : ℕ) : ℝ)⌋₊ = targets n
  rw [Nat.floor_natCast, max_eq_right hn]

theorem A_T_pos (β : PositiveParameter) (j : ℕ) : 0 < A (T β) j := by
  rw [A_eq_B_mul_squaredDistance]
  exact mul_pos (B_pos j) (squaredDistance_targets ⌊(β : ℝ)⌋₊ j).1

/-- Condition (6) holds at every positive step. Both bounds are attained. -/
theorem condition6 (β : PositiveParameter) (j : ℕ) (hj : 1 ≤ j) :
    A (T β) j / A (T β) (j - 1) ≤ a (T β) j ∧
    a (T β) j < b j ∧ b j ≤ B j / B (j - 1) ∧
    0 < epsilon (T β) j ∧ epsilon (T β) j < 1 ∧
    a (T β) j = (1 - epsilon (T β) j) * b j := by
  have hprev : 0 < squaredDistance (T β) (j - 1) :=
    (squaredDistance_targets ⌊(β : ℝ)⌋₊ (j - 1)).1
  have hcurr : 0 < squaredDistance (T β) j :=
    (squaredDistance_targets ⌊(β : ℝ)⌋₊ j).1
  have hlt : squaredDistance (T β) j < squaredDistance (T β) (j - 1) := by
    simpa only [T, show j - 1 + 1 = j by omega] using
      (squaredDistance_targets ⌊(β : ℝ)⌋₊ (j - 1)).2
  have hratio := a_div_b (T β) j hprev.ne'
  have hb : 0 < b j := div_pos (B_pos j) (B_pos (j - 1))
  have hratio_lt := (div_lt_one hprev).2 hlt
  refine ⟨le_rfl, ?_, le_rfl, ?_, ?_, ?_⟩
  · exact (div_lt_one hb).1 (hratio.trans_lt hratio_lt)
  · exact sub_pos.mpr hratio_lt
  · exact sub_lt_self _ (div_pos hcurr hprev)
  · rw [epsilon, sub_sub_cancel, ← hratio, div_mul_cancel₀ _ hb.ne']

def weightedProduct (n : ℕ) : ℝ :=
  ‖(T (beta n) : RealCarrier)‖ ^ 2 *
    (∏ j ∈ Finset.Icc 2 n, (1 - epsilon (T (beta n)) j))

/-- Each factor in (7) uses the same target at index n as the norm prefactor. -/
private theorem weightedProduct_tendsto : Tendsto weightedProduct atTop (𝓝 0) := by
  have hout (m j : ℕ) (_hj : 1 ≤ j) : (targets m : RealCarrier) ∉ V j := by
    intro h
    have hzero := Metric.infDist_zero_of_mem h
    have hpos := (squaredDistance_targets m j).1
    simp only [squaredDistance, hzero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      lt_irrefl] at hpos
  unfold weightedProduct
  refine (tendsto_norm_sq_mul_prod_Icc_sqDist_ratios V V_mono V_closed
      (fun n => (targets n : RealCarrier)) q q_mem_shell.1
      q_mem_shell.2 targets_tendsto hout).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [T_beta n hn, epsilon, sub_sub_cancel, squaredDistance]

theorem condition7 : liminf weightedProduct atTop = 0 :=
  weightedProduct_tendsto.liminf_eq

/-- The probability space is a single point with mass one. -/
def probability : Measure PUnit.{1} := Measure.dirac PUnit.unit

instance : IsProbabilityMeasure probability := by
  unfold probability
  infer_instance

def X (k : ℕ) (_α : PositiveParameter) (_ω : PUnit.{1}) : ℝ := 1 / ((k : ℝ) + 1)

theorem X_pos (k : ℕ) (α : PositiveParameter) (ω : PUnit) : 0 < X k α ω := by
  unfold X
  positivity

theorem X_integrable (k : ℕ) (α : PositiveParameter) : Integrable (X k α) probability :=
  integrable_const _

private theorem fractional_X (k : ℕ) (α : PositiveParameter) (ω : PUnit) (t : ℝ) :
    Int.fract (X k α ω / t) = fractionalReciprocalFn (k + 1) t := by
  simp only [X, fractionalReciprocalFn, Nat.cast_add, Nat.cast_one, div_div]

/-- The Gram generator is the L² class of the source at the unique sample point. -/
theorem generator_coe_ae (k : ℕ) (α : PositiveParameter) (ω : PUnit) :
    (generator k : ℝ → ℝ) =ᵐ[positiveMeasure] fun t => Int.fract (X k α ω / t) := by
  have h : (generator k : ℝ → ℝ) =ᵐ[positiveMeasure] fractionalReciprocalFn (k + 1) :=
    MemLp.coeFn_toLp _
  exact h.trans (Eventually.of_forall fun t => (fractional_X k α ω t).symm)

/-- The maximum for positive sample size is one, with a zero convention at size zero. -/
def theta (n : ℕ) (_α : PositiveParameter) (_ω : PUnit.{1}) : ℝ := if n = 0 then 0 else 1

theorem theta_isGreatest (n : ℕ) (hn : 1 ≤ n) (α : PositiveParameter) (ω : PUnit) :
    IsGreatest ((fun k : Fin n => X k.val α ω) '' univ) (theta n α ω) := by
  have hθ : theta n α ω = 1 := ite_eq_right (by omega)
  rw [hθ]
  constructor
  · exact ⟨⟨0, by omega⟩, mem_univ _, by norm_num [X]⟩
  · rintro _ ⟨k, _, rfl⟩
    exact (div_le_one (by positivity : 0 < (k.val : ℝ) + 1)).2
      (le_add_of_nonneg_left (Nat.cast_nonneg k.val))

private theorem theta_le_one (n : ℕ) (α : PositiveParameter) (ω : PUnit) : theta n α ω ≤ 1 := by
  unfold theta
  split <;> norm_num

private theorem integral_probability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : PUnit.{1} → E) :
    (∫ ω, g ω ∂probability) = g PUnit.unit :=
  integral_dirac _ _

private theorem unitMeasure_eq_restrict :
    positiveMeasure.restrict (Ioo (0 : ℝ) 1) = unitMeasure :=
  Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self

private def restrictUnit : RealCarrier →L[ℝ] Lp ℝ 2 unitMeasure :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa only [one_smul, positiveMeasure] using
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl : unitMeasure ≤ positiveMeasure))

private def complexUnit : RealCarrier →L[ℝ] Carrier :=
  (Complex.ofRealCLM.compLpL 2 unitMeasure).comp restrictUnit

private theorem complexUnit_coe_ae (f : RealCarrier) :
    (complexUnit f : ℝ → ℂ) =ᵐ[unitMeasure] fun t => (f t : ℂ) := by
  have hrestrict : (restrictUnit f : ℝ → ℝ) =ᵐ[unitMeasure] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (restrictUnit f), hrestrict] with t ht hft
  change ((Complex.ofRealCLM.compLpL 2 unitMeasure) (restrictUnit f)) t = _
  simpa only [Complex.ofRealCLM_apply, hft] using ht

def mellinIntegrand (f : RealCarrier) (s : ℂ) (t : ℝ) : ℂ :=
  (f t : ℂ) * (t : ℂ) ^ (s - 1)

private theorem mellinIntegrand_ae_zero (f : supported) (s : ℂ) :
    ∀ᵐ t ∂positiveMeasure, t ∉ Ioo (0 : ℝ) 1 → mellinIntegrand f s t = 0 := by
  filter_upwards [(mem_supported_iff _).1 f.property] with t ht hout
  simp [mellinIntegrand, ht hout]

private theorem mellinIntegrand_integrable (f : supported) (s : ℂ) (hs : 1 / 2 < s.re) :
    Integrable (mellinIntegrand f s) positiveMeasure := by
  have hunit : IntegrableOn (mellinIntegrand f s) (Ioo (0 : ℝ) 1) positiveMeasure := by
    rw [IntegrableOn, unitMeasure_eq_restrict]
    exact pairing_integrable_representative s hs (complexUnit f) _ (complexUnit_coe_ae f)
  exact hunit.integrable_of_ae_notMem_eq_zero (mellinIntegrand_ae_zero f s)

private theorem integral_mellinIntegrand (f : supported) (s : ℂ) (hs : 1 / 2 < s.re) :
    (∫ t, mellinIntegrand f s t ∂positiveMeasure) = mellinFunctional s hs (complexUnit f) := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (mellinIntegrand_ae_zero f s)]
  change (∫ t, mellinIntegrand f s t ∂positiveMeasure.restrict (Ioo (0 : ℝ) 1)) = _
  rw [unitMeasure_eq_restrict]
  exact (mellinFunctional_apply_representative s hs (complexUnit f) _
    (complexUnit_coe_ae f)).symm

abbrev tailMeasure : Measure ℝ := volume.restrict (Ici (1 : ℝ))

private theorem tailMeasure_le : tailMeasure ≤ positiveMeasure :=
  Measure.restrict_mono_set volume (show Ici (1 : ℝ) ⊆ Ioi 0 from
    fun _ ht => mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp ht)))

private theorem ae_zero_tail (f : supported) : ∀ᵐ t ∂tailMeasure, (f : RealCarrier) t = 0 := by
  filter_upwards [ae_mono tailMeasure_le ((mem_supported_iff _).1 f.property),
    ae_restrict_mem measurableSet_Ici] with t hf ht
  exact hf fun hin => hin.2.not_ge ht

/-- The expectation of the event-restricted full Mellin transform. -/
def mellin (n : ℕ) (α β : PositiveParameter) (s : ℂ) : ℂ :=
  ∫ ω, (if theta n α ω ≤ 1 then (1 : ℂ) else 0) *
    (∫ t, mellinIntegrand (T β) s t ∂positiveMeasure) ∂probability

/-- The maximum of the two tail quantities in (3). -/
def tailError (n : ℕ) (α β : PositiveParameter) (s : ℂ) : ℝ :=
  max (∫ ω, ‖(if theta n α ω ≤ 1 then (1 : ℂ) else 0) *
      (∫ t, mellinIntegrand (T β) s t ∂tailMeasure)‖ ^ 2 ∂probability)
    (∫ ω, (if theta n α ω ≤ 1 then (1 : ℝ) else 0) *
      (∫ t, |(T β : RealCarrier) t| ^ 2 ∂tailMeasure) ∂probability)

theorem time_integrable (β : PositiveParameter) (s : ℂ) (hs : 1 / 2 < s.re) :
    Integrable (mellinIntegrand (T β) s) positiveMeasure ∧
    Integrable (mellinIntegrand (T β) s) tailMeasure ∧
    Integrable (fun t => |(T β : RealCarrier) t| ^ 2) tailMeasure := by
  have h := mellinIntegrand_integrable (T β) s hs
  refine ⟨h, h.mono_measure tailMeasure_le, ?_⟩
  exact (integrable_zero ℝ ℝ tailMeasure).congr (by
    filter_upwards [ae_zero_tail (T β)] with t ht
    simp [ht])

private theorem tailError_eq_zero (n : ℕ) (α β : PositiveParameter) (s : ℂ) :
    tailError n α β s = 0 := by
  have hM : mellinIntegrand (T β) s =ᵐ[tailMeasure] 0 := by
    filter_upwards [ae_zero_tail (T β)] with t ht
    simp [mellinIntegrand, ht]
  have hL : (fun t => |(T β : RealCarrier) t| ^ 2) =ᵐ[tailMeasure] 0 := by
    filter_upwards [ae_zero_tail (T β)] with t ht
    simp [ht]
  have hMi : (∫ t, mellinIntegrand (T β) s t ∂tailMeasure) = 0 :=
    (integral_congr_ae hM).trans (integral_zero' ℝ ℂ)
  have hLi : (∫ t, |(T β : RealCarrier) t| ^ 2 ∂tailMeasure) = 0 :=
    (integral_congr_ae hL).trans (integral_zero' ℝ ℝ)
  simp only [tailError, integral_probability, hMi, hLi, mul_zero, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), max_self]

theorem condition3 (s : ℂ) :
    Tendsto (fun n => tailError n (alpha n) (beta n) s) atTop (𝓝 0) := by
  simpa only [tailError_eq_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem mellin_tendsto (s : ℂ) (hs : 1 / 2 < s.re) :
    Tendsto (fun n => mellin n (alpha n) (beta n) s) atTop
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, (q t : ℂ) * (t : ℂ) ^ (s - 1))) := by
  have hlim : Tendsto
      (fun n => mellinFunctional s hs (complexUnit (targets n))) atTop
      (𝓝 (mellinFunctional s hs (complexUnit q))) :=
    (mellinFunctional s hs).continuous.continuousAt.tendsto.comp
      (complexUnit.continuous.continuousAt.tendsto.comp targets_tendsto)
  rw [mellinFunctional_apply_representative s hs (complexUnit q) _
    (complexUnit_coe_ae q)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [mellin, integral_probability, theta_le_one, ite_true, one_mul,
    integral_mellinIntegrand _ s hs, T_beta n hn]

/-- The finite target has nonzero Mellin limit in the right half of the open
critical strip. The frozen `riemannHypothesis` supplies zeta nonvanishing there. -/
theorem condition4 (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    0 < liminf (fun n => ‖mellin n (alpha n) (beta n) s‖) atTop := by
  rw [(mellin_tendsto s hs).norm.liminf_eq]
  exact norm_pos_iff.mpr
    (mellin_integral_ne_zero_of_RH _root_.riemannHypothesis s hs hs1)

/-- The model laws and Darses's conditions (3–4) and (6–7) for the same parameter sequence. -/
theorem conditions :
    IsProbabilityMeasure probability ∧
    (∀ (k : ℕ) (α : PositiveParameter) (ω : PUnit), 0 < X k α ω) ∧
    (∀ (k : ℕ) (α : PositiveParameter), Integrable (X k α) probability) ∧
    (∀ (k : ℕ) (α : PositiveParameter) (ω : PUnit),
      (generator k : ℝ → ℝ) =ᵐ[positiveMeasure] fun t => Int.fract (X k α ω / t)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : PositiveParameter) (ω : PUnit),
      IsGreatest ((fun k : Fin n => X k.val α ω) '' univ) (theta n α ω)) ∧
    (∀ (f : RealCarrier) (j : ℕ), A f j = (Matrix.gram ℝ (Fin.cons f (basis j))).det) ∧
    (∀ j : ℕ, 0 < B j) ∧
    (∀ (β : PositiveParameter) (j : ℕ), 0 < A (T β) j) ∧
    (∀ (f : RealCarrier) (j : ℕ), A f j / B j = squaredDistance f j) ∧
    (∀ (β : PositiveParameter) (s : ℂ), 1 / 2 < s.re →
      Integrable (mellinIntegrand (T β) s) positiveMeasure ∧
      Integrable (mellinIntegrand (T β) s) tailMeasure ∧
      Integrable (fun t => |(T β : RealCarrier) t| ^ 2) tailMeasure) ∧
    (∀ β : PositiveParameter, ∀ j : ℕ, 1 ≤ j →
      A (T β) j / A (T β) (j - 1) ≤ a (T β) j ∧
      a (T β) j < b j ∧ b j ≤ B j / B (j - 1) ∧
      0 < epsilon (T β) j ∧ epsilon (T β) j < 1 ∧
      a (T β) j = (1 - epsilon (T β) j) * b j) ∧
    liminf weightedProduct atTop = 0 ∧
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
      Tendsto (fun n => tailError n (alpha n) (beta n) s) atTop (𝓝 0) ∧
      0 < liminf (fun n => ‖mellin n (alpha n) (beta n) s‖) atTop :=
  ⟨inferInstance, X_pos, X_integrable, generator_coe_ae, theta_isGreatest,
    A_eq_target_first, B_pos, A_T_pos, A_div_B, time_integrable,
    condition6, condition7, fun s hs hs1 => ⟨condition3 s, condition4 s hs hs1⟩⟩

end ProbabilityModel

end D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling
