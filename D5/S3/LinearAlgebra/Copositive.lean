/- GID: D5/S3/LinearAlgebra/Copositive
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Copositive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Copositive and SPN cones, zero supports, and positive semidefinite principal blocks. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Topology.Sequences

/-!
# Copositive and SPN matrices

The support and principal-block criteria correspond to Shaked-Monderer,
*SPN graphs*, arXiv:1604.02172v3, Lemmas 2.10, 3.1 and 3.2.
The single-coordinate extension uses translation along a nonnegative zero.
-/

@[expose] public section


open Matrix
open Filter Set
open scoped BigOperators Topology

namespace D5.S3.LinearAlgebra.Copositive

variable {ι κ : Type*} [finiteIndex : Fintype ι]
variable {A B : Matrix ι ι ℝ}

/-- A symmetric real matrix nonnegative on the nonnegative orthant. -/
def COP (A : Matrix ι ι ℝ) : Prop :=
  A.IsHermitian ∧ ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ x ⬝ᵥ (A *ᵥ x)

/-- A sum of a positive semidefinite matrix and a symmetric entrywise nonnegative matrix. -/
def SPN (A : Matrix ι ι ℝ) : Prop :=
  ∃ P N : Matrix ι ι ℝ, P.PosSemidef ∧ N.IsHermitian ∧
    (∀ i j, 0 ≤ N i j) ∧ A = P + N

theorem COP.isHermitian (hA : COP A) : A.IsHermitian := hA.1

theorem COP.quad_nonneg (hA : COP A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := hA.2 x hx

omit finiteIndex in
theorem SPN.isHermitian (hA : SPN A) : A.IsHermitian := by
  obtain ⟨P, N, hP, hN, _, rfl⟩ := hA
  exact hP.isHermitian.add hN

private theorem psd_quad_nonneg (hA : A.PosSemidef) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x

private theorem psd_of_quad_nonneg (hA : A.IsHermitian)
    (hq : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => by
    simpa only [star_trivial] using hq x

omit finiteIndex in
theorem spn_of_posSemidef_le (hP : B.PosSemidef) (hA : A.IsHermitian)
    (hBA : ∀ i j, B i j ≤ A i j) : SPN A :=
  ⟨B, A - B, hP, hA.sub hP.isHermitian, fun i j => sub_nonneg.mpr (hBA i j),
    (calc
      A = (A - B) + B := (sub_add_cancel A B).symm
      _ = B + (A - B) := add_comm _ _)⟩

omit finiteIndex in
theorem spn_of_posSemidef (hA : A.PosSemidef) : SPN A :=
  spn_of_posSemidef_le hA hA.isHermitian fun _ _ => le_rfl

omit finiteIndex in
theorem spn_of_entrywise_nonneg (hA : A.IsHermitian) (h : ∀ i j, 0 ≤ A i j) : SPN A :=
  spn_of_posSemidef_le Matrix.PosSemidef.zero hA h

theorem COP.of_le (hB : COP B) (hA : A.IsHermitian) (hBA : ∀ i j, B i j ≤ A i j) :
    COP A := by
  refine ⟨hA, fun x hx => (hB.quad_nonneg hx).trans ?_⟩
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hx j)) (hx i)

omit finiteIndex in
theorem SPN.of_le (hB : SPN B) (hA : A.IsHermitian) (hBA : ∀ i j, B i j ≤ A i j) :
    SPN A := by
  obtain ⟨P, N, hP, _, hN, rfl⟩ := hB
  exact spn_of_posSemidef_le hP hA fun i j =>
    (le_add_of_nonneg_right (hN i j) : P i j ≤ (P + N) i j).trans (hBA i j)

theorem SPN.cop (hA : SPN A) : COP A := by
  obtain ⟨P, N, hP, hN, hN0, rfl⟩ := hA
  exact COP.of_le ⟨hP.isHermitian, fun x _ => psd_quad_nonneg hP x⟩
    (hP.isHermitian.add hN) fun i j => le_add_of_nonneg_right (hN0 i j)

theorem COP.add (hA : COP A) (hB : COP B) : COP (A + B) := by
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hA.quad_nonneg hx) (hB.quad_nonneg hx)

theorem COP.smul (hA : COP A) {c : ℝ} (hc : 0 ≤ c) : COP (c • A) := by
  refine ⟨hA.isHermitian.smul (.of_nonneg hc), fun x hx => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA.quad_nonneg hx)

omit finiteIndex in
theorem SPN.add (hA : SPN A) (hB : SPN B) : SPN (A + B) := by
  obtain ⟨P, N, hP, hN, hN0, rfl⟩ := hA
  obtain ⟨Q, M, hQ, hM, hM0, rfl⟩ := hB
  exact ⟨P + Q, N + M, hP.add hQ, hN.add hM, fun i j => add_nonneg (hN0 i j) (hM0 i j),
    add_add_add_comm P N Q M⟩

omit finiteIndex in
theorem SPN.smul (hA : SPN A) {c : ℝ} (hc : 0 ≤ c) : SPN (c • A) := by
  obtain ⟨P, N, hP, hN, hN0, rfl⟩ := hA
  exact ⟨c • P, c • N, hP.smul hc, hN.smul (.of_nonneg hc),
    fun i j => mul_nonneg hc (hN0 i j), smul_add c P N⟩

private theorem quad_add_smul (hA : A.IsHermitian) (x y : ι → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) =
      x ⬝ᵥ (A *ᵥ x) + 2 * t * (y ⬝ᵥ (A *ᵥ x)) +
        t ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
  have hxy : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    simpa only [hA.isSymm.eq] using Matrix.dotProduct_transpose_mulVec A x y
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]
  ring

private theorem quad_single_add (hA : A.IsHermitian) (x : ι → ℝ) (i : ι) (t : ℝ)
    [DecidableEq ι] :
    (x + t • Pi.single i 1) ⬝ᵥ (A *ᵥ (x + t • Pi.single i 1)) =
      x ⬝ᵥ (A *ᵥ x) + 2 * t * (A *ᵥ x) i + t ^ 2 * A i i := by
  simp only [quad_add_smul hA, single_one_dotProduct, Matrix.mulVec_single_one,
    Matrix.col_apply]

theorem COP.diag_nonneg (hA : COP A) (i : ι) : 0 ≤ A i i := by
  classical
  have h := hA.quad_nonneg (x := Pi.single i 1) (fun j => by
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj])
  simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] using h

private theorem linear_nonneg_of_quadratic_variation {g d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ 2 * t * g + t ^ 2 * d) : 0 ≤ g := by
  by_contra hg
  have hg' : g < 0 := lt_of_not_ge hg
  let t := -g / (d + 1)
  have hd1 : 0 < d + 1 := by linarith
  have ht : 0 < t := div_pos (neg_pos.mpr hg') hd1
  have he : t * (d + 1) = -g := div_mul_cancel₀ _ hd1.ne'
  have htg : t * d ≤ -g := by linarith [show t * (d + 1) = t * d + t by ring]
  have hn : 2 * g + t * d < 0 := by linarith
  have hp := mul_neg_of_pos_of_neg ht hn
  have heq : t * (2 * g + t * d) = 2 * t * g + t ^ 2 * d := by ring
  linarith only [hp, heq, h t ht]

private theorem nonneg_add_single [DecidableEq ι] {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j)
    (i : ι) {t : ℝ} (ht : 0 ≤ x i + t) (j : ι) :
    0 ≤ (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)) j := by
  change 0 ≤ x j + t * (Pi.single i (1 : ℝ) : ι → ℝ) j
  by_cases hj : j = i
  · subst j; simpa only [Pi.single_eq_same, mul_one] using ht
  · simpa only [Pi.single_eq_of_ne hj, mul_zero, add_zero] using hx j

/-- The gradient at a nonnegative zero is entrywise nonnegative. -/
theorem COP.mulVec_nonneg_of_zero (hA : COP A) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hq : z ⬝ᵥ (A *ᵥ z) = 0) (i : ι) : 0 ≤ (A *ᵥ z) i := by
  classical
  apply linear_nonneg_of_quadratic_variation (hA.diag_nonneg i)
  intro t ht
  have hv := nonneg_add_single hz i (add_nonneg (hz i) ht.le)
  simpa only [quad_single_add hA.isHermitian, hq, zero_add] using hA.quad_nonneg hv

theorem COP.row_nonneg_of_diag_eq_zero (hA : COP A) {i : ι} (hi : A i i = 0) (j : ι) :
    0 ≤ A i j := by
  classical
  have hz : ∀ j, 0 ≤ (Pi.single i (1 : ℝ) : ι → ℝ) j := by
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  have hq : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i 1) = 0 := by
    simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] using hi
  have h := hA.mulVec_nonneg_of_zero hz hq j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, hA.isHermitian.isSymm.apply i j] using h

theorem COP.mulVec_eq_zero_of_pos (hA : COP A) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hq : z ⬝ᵥ (A *ᵥ z) = 0) {i : ι} (hi : 0 < z i) : (A *ᵥ z) i = 0 := by
  have hgi : 0 ≤ (A *ᵥ z) i := hA.mulVec_nonneg_of_zero hz hq i
  have hterm : z i * (A *ᵥ z) i ≤ z ⬝ᵥ (A *ᵥ z) := by
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (hz j) (hA.mulVec_nonneg_of_zero hz hq j)) (Finset.mem_univ i)
  rw [hq] at hterm
  by_contra hg
  exact (not_lt_of_ge hterm) (mul_pos hi (lt_of_le_of_ne hgi (Ne.symm hg)))

private theorem continuous_quad (A : Matrix ι ι ℝ) :
    Continuous (fun x : ι → ℝ => x ⬝ᵥ (A *ᵥ x)) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

theorem isClosed_COP : IsClosed {A : Matrix ι ι ℝ | COP A} := by
  rw [show {A : Matrix ι ι ℝ | COP A} =
      {A : Matrix ι ι ℝ | A.IsHermitian} ∩
        ⋂ x : ι → ℝ, ⋂ _hx : ∀ i, 0 ≤ x i, {A : Matrix ι ι ℝ | 0 ≤ x ⬝ᵥ (A *ᵥ x)} by
    ext A
    simp [COP]]
  refine IsClosed.inter ?_ ?_
  · change IsClosed {A : Matrix ι ι ℝ | Aᴴ = A}
    exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const))

private theorem psd_entry_bounds (hP : A.PosSemidef) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ i, A i i ≤ M) (i j : ι) : A i j ∈ Icc (-M) M := by
  classical
  by_cases hij : i = j
  · subst j
    exact ⟨(neg_nonpos.mpr hM).trans hP.diag_nonneg, hdiag i⟩
  have hplus := psd_quad_nonneg hP (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
  have hminus := psd_quad_nonneg hP (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
  rw [quad_single_add hP.isHermitian, Matrix.mulVec_single_one, single_one_dotProduct] at hplus hminus
  change 0 ≤ A i i + 2 * 1 * A j i + 1 ^ 2 * A j j at hplus
  change 0 ≤ A i i + 2 * (-1) * A j i + (-1) ^ 2 * A j j at hminus
  rw [hP.isHermitian.isSymm.apply i j] at hplus hminus
  exact ⟨by linarith [hdiag i, hdiag j], by linarith [hdiag i, hdiag j]⟩

include finiteIndex in
/-- Positive semidefinite summands are bounded by the diagonals of the convergent matrices. -/
theorem isClosed_SPN : IsClosed {A : Matrix ι ι ℝ | SPN A} := by
  classical
  let : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  refine isSeqClosed_iff_isClosed.mp ?_
  intro U A hU hlim
  have hminorant : ∀ k, ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ ∀ i j, P i j ≤ U k i j := by
    intro k
    obtain ⟨P, N, hP, _, hN, hsum⟩ := hU k
    refine ⟨P, hP, fun i j => ?_⟩
    rw [hsum]
    exact le_add_of_nonneg_right (hN i j)
  choose P hP hle using hminorant
  have hbounded : ∀ i, ∃ r : ℝ, ∀ k, U k i i ≤ max 0 r := by
    intro i
    have ht : Tendsto (fun k => U k i i) atTop (𝓝 (A i i)) :=
      ((continuous_id.matrix_elem i i).tendsto A).comp hlim
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
      (Metric.isBounded_range_of_tendsto _ ht)
    refine ⟨r, fun k => ?_⟩
    have ha : |U k i i| ≤ r := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hr (mem_range_self k)
    exact (le_abs_self _).trans (ha.trans (le_max_right _ _))
  choose radius hradius using hbounded
  let M : ℝ := ∑ i, max 0 (radius i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hdiag (k : ℕ) (i : ι) : P k i i ≤ M :=
    (hle k i i).trans ((hradius i k).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (radius j)) (Finset.mem_univ i)))
  have hbox : IsCompact ((Icc (-M) M).matrix : Set (Matrix ι ι ℝ)) := isCompact_Icc.matrix
  obtain ⟨P₀, _, φ, hφ, hPlim⟩ := hbox.tendsto_subseq
    (x := P) (fun k i j => psd_entry_bounds (hP k) hM (hdiag k) i j)
  have hP₀ : P₀.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hPlim
    (Eventually.of_forall fun k => hP (φ k))
  have hA : COP A := isClosed_COP.mem_of_tendsto hlim
    (Eventually.of_forall fun k => (hU k : SPN (U k)).cop)
  refine spn_of_posSemidef_le hP₀ hA.isHermitian ?_
  intro i j
  have he : Continuous (fun C : Matrix ι ι ℝ => C i j) := continuous_id.matrix_elem i j
  exact le_of_tendsto_of_tendsto' ((he.tendsto P₀).comp hPlim)
    ((he.tendsto A).comp (hlim.comp hφ.tendsto_atTop)) (fun k => hle (φ k) i j)

section PrincipalSubmatrices

variable [Fintype κ]

private theorem sum_of_zero_off_range (e : κ ↪ ι) (f : ι → ℝ)
    (hf : ∀ i, i ∉ Set.range e → f i = 0) :
    (∑ i, f i) = ∑ k, f (e k) := by
  classical
  symm
  calc
    (∑ k, f (e k)) = (Finset.univ.map e).sum f := (Finset.sum_map _ _ _).symm
    _ = ∑ i, f i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply hf i
      rintro ⟨k, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)

private theorem quad_submatrix_eq_of_extension (e : κ ↪ ι) (x : κ → ℝ) (v : ι → ℝ)
    (hv : ∀ i, i ∉ Set.range e → v i = 0) (he : ∀ j, v (e j) = x j) :
    v ⬝ᵥ (A *ᵥ v) = x ⬝ᵥ (A.submatrix e e *ᵥ x) := by
  unfold dotProduct
  rw [sum_of_zero_off_range e _ (fun i hi => by rw [hv i hi, zero_mul])]
  apply Finset.sum_congr rfl
  intro i _
  rw [he]
  congr 1
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply]
  rw [sum_of_zero_off_range e _ (fun j hj => by rw [hv j hj, mul_zero])]
  simp only [he]

theorem COP.submatrix (hA : COP A) (e : κ ↪ ι) : COP (A.submatrix e e) := by
  classical
  refine ⟨hA.isHermitian.submatrix e, fun x hx => ?_⟩
  let v := Function.extend e x (fun _ => 0)
  have hv (i : ι) (hi : i ∉ Set.range e) : v i = 0 := Function.extend_apply' _ _ _ hi
  have he (i : κ) : v (e i) = x i := e.injective.extend_apply _ _ _
  rw [← quad_submatrix_eq_of_extension e x v hv he]
  apply hA.quad_nonneg
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [he]
    exact hx j
  · simpa only [hv i hi] using (le_rfl : (0 : ℝ) ≤ 0)

omit finiteIndex [Fintype κ] in
/-- Principal restriction preserves SPN, including restriction along a reindexing. -/
theorem SPN.submatrix (hA : SPN A) (e : κ → ι) : SPN (A.submatrix e e) := by
  obtain ⟨P, N, hP, hN, hN0, rfl⟩ := hA
  exact ⟨P.submatrix e e, N.submatrix e e, hP.submatrix e, hN.submatrix e,
    fun i j => hN0 (e i) (e j), rfl⟩

private theorem quad_nonneg_of_translate_along_zero (hA : COP A) {z v : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hq : z ⬝ᵥ (A *ᵥ z) = 0)
    (hv0 : ∀ i, z i = 0 → 0 ≤ v i)
    (hvg : ∀ i, v i ≠ 0 → (A *ᵥ z) i = 0) :
    0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  classical
  let a : ℝ := ∑ i, |v i| / z i
  have hnonneg (i : ι) : 0 ≤ (v + a • z) i := by
    change 0 ≤ v i + a * z i
    rcases (hz i).eq_or_lt with hi | hi
    · rw [← hi, mul_zero, add_zero]
      exact hv0 i hi.symm
    · have hb : |v i| / z i ≤ a := Finset.single_le_sum
        (fun j _ => div_nonneg (abs_nonneg _) (hz j)) (Finset.mem_univ i)
      have hc : |v i| ≤ a * z i := (div_le_iff₀ hi).mp hb
      linarith [neg_abs_le (v i)]
  have hcross : v ⬝ᵥ (A *ᵥ z) = 0 := by
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : v i = 0
    · rw [hi, zero_mul]
    · rw [hvg i hi, mul_zero]
  have hsym : z ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ z) := by
    simpa only [hA.isHermitian.isSymm.eq] using Matrix.dotProduct_transpose_mulVec A z v
  simpa only [quad_add_smul hA.isHermitian, hsym, hcross, hq, mul_zero, add_zero] using
    hA.quad_nonneg hnonneg

/-- A principal block indexed in the positive support of a nonnegative zero is PSD. -/
theorem COP.posSemidef_submatrix_of_support (hA : COP A) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hq : z ⬝ᵥ (A *ᵥ z) = 0)
    (e : κ ↪ ι) (he : ∀ j, 0 < z (e j)) : (A.submatrix e e).PosSemidef := by
  classical
  refine psd_of_quad_nonneg (hA.isHermitian.submatrix e) fun x => ?_
  let v := Function.extend e x (fun _ => 0)
  have hv (i : ι) (hi : i ∉ Set.range e) : v i = 0 := Function.extend_apply' _ _ _ hi
  rw [← quad_submatrix_eq_of_extension e x v hv (fun i => e.injective.extend_apply _ _ i)]
  apply quad_nonneg_of_translate_along_zero hA hz hq
  · intro i hi
    have hout : i ∉ Set.range e := by
      rintro ⟨j, rfl⟩
      exact (he j).ne' hi
    simpa only [hv i hout] using (le_rfl : (0 : ℝ) ≤ 0)
  · intro i hi
    have hir : i ∈ Set.range e := Classical.byContradiction fun hir => hi (hv i hir)
    obtain ⟨j, rfl⟩ := hir
    exact hA.mulVec_eq_zero_of_pos hz hq (he j)

/-- The principal block can contain the support and one extra zero-gradient coordinate. -/
theorem COP.posSemidef_submatrix_of_support_insert (hA : COP A) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hq : z ⬝ᵥ (A *ᵥ z) = 0)
    {r : ι} (hr : (A *ᵥ z) r = 0)
    (e : κ ↪ ι) (he : ∀ j, 0 < z (e j) ∨ e j = r) :
    (A.submatrix e e).PosSemidef := by
  classical
  refine psd_of_quad_nonneg (hA.isHermitian.submatrix e) fun x => ?_
  let v := Function.extend e x (fun _ => 0)
  have hv (i : ι) (hi : i ∉ Set.range e) : v i = 0 := Function.extend_apply' _ _ _ hi
  rw [← quad_submatrix_eq_of_extension e x v hv (fun i => e.injective.extend_apply _ _ i)]
  have hzoutside (i : ι) (hi : z i = 0) (hir : i ≠ r) : v i = 0 := by
    apply hv
    rintro ⟨j, rfl⟩
    exact (he j).elim (fun hp => hp.ne' hi) hir
  have hg (i : ι) (hi : v i ≠ 0) : (A *ᵥ z) i = 0 := by
    have hir : i ∈ Set.range e := Classical.byContradiction fun hir => hi (hv i hir)
    obtain ⟨j, rfl⟩ := hir
    rcases he j with hj | hj
    · exact hA.mulVec_eq_zero_of_pos hz hq hj
    · rw [hj]; exact hr
  by_cases hvsign : 0 ≤ v r
  · apply quad_nonneg_of_translate_along_zero hA hz hq _ hg
    intro i hi
    by_cases hir : i = r
    · simpa only [hir] using hvsign
    · simpa only [hzoutside i hi hir] using (le_rfl : (0 : ℝ) ≤ 0)
  · have hneg : 0 ≤ (-v) ⬝ᵥ (A *ᵥ (-v)) := by
      apply quad_nonneg_of_translate_along_zero hA hz hq
      · intro i hi
        change 0 ≤ -v i
        by_cases hir : i = r
        · rw [hir]; exact neg_nonneg.mpr (le_of_not_ge hvsign)
        · simpa only [hzoutside i hi hir, neg_zero] using (le_rfl : (0 : ℝ) ≤ 0)
      · intro i hi
        apply hg
        intro hvi
        apply hi
        change -v i = 0
        rw [hvi, neg_zero]
    simpa only [Matrix.mulVec_neg, neg_dotProduct_neg] using hneg

end PrincipalSubmatrices

section OneVertex

private def block (Q : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) : Matrix (Option ι) (Option ι) ℝ
  | some i, some j => Q i j
  | some i, none => b i
  | none, some j => b j
  | none, none => c

private theorem block_isHermitian {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (b : ι → ℝ) (c : ℝ) : (block Q b c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  cases i <;> cases j <;> simp [block, hQ.isSymm.apply]

private theorem block_quad (Q : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : Option ι → ℝ) :
    x ⬝ᵥ (block Q b c *ᵥ x) =
      (x ∘ some) ⬝ᵥ (Q *ᵥ (x ∘ some)) +
        2 * x none * (b ⬝ᵥ (x ∘ some)) + c * x none ^ 2 := by
  let v : ι → ℝ := x ∘ some
  have hn : (block Q b c *ᵥ x) none = c * x none + b ⬝ᵥ v := by
    simp only [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, dotProduct, block, v,
      Function.comp_apply]
  have hs (i : ι) : (block Q b c *ᵥ x) (some i) = b i * x none + (Q *ᵥ v) i := by
    simp only [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, block, v, Function.comp_apply]
  change x ⬝ᵥ (block Q b c *ᵥ x) =
    v ⬝ᵥ (Q *ᵥ v) + 2 * x none * (b ⬝ᵥ v) + c * x none ^ 2
  have hrest : (∑ i, x (some i) * (block Q b c *ᵥ x) (some i)) =
      x none * (b ⬝ᵥ v) + v ⬝ᵥ (Q *ᵥ v) := by
    have hsum : (∑ i, x (some i) * (b i * x none)) = x none * (b ⬝ᵥ v) := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change x (some i) * (b i * x none) = x none * (b i * x (some i))
      ring
    simp_rw [hs, mul_add, Finset.sum_add_distrib]
    rw [hsum]
    rfl
  change (∑ i, x i * (block Q b c *ᵥ x) i) =
    v ⬝ᵥ (Q *ᵥ v) + 2 * x none * (b ⬝ᵥ v) + c * x none ^ 2
  rw [Fintype.sum_option, hn, hrest]
  ring

private theorem exists_orthant_minimizer {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (b : ι → ℝ) {ε : ℝ} (hε : 0 < ε) [DecidableEq ι] :
    let Qε := Q + ε • (1 : Matrix ι ι ℝ)
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      y ⬝ᵥ (Qε *ᵥ y) + 2 * (b ⬝ᵥ y) ≤ v ⬝ᵥ (Qε *ᵥ v) + 2 * (b ⬝ᵥ v) := by
  let Qε := Q + ε • (1 : Matrix ι ι ℝ)
  let f (v : ι → ℝ) : ℝ := v ⬝ᵥ (Qε *ᵥ v) + 2 * (b ⬝ᵥ v)
  let β : ℝ := ‖(WithLp.toLp 2 b : EuclideanSpace ℝ ι)‖
  let R : ℝ := 1 + 2 * β / ε
  have hβ : 0 ≤ β := norm_nonneg _
  have hR : 0 ≤ R := add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) hβ) hε.le)
  let O : Set (ι → ℝ) := {v | ∀ i, 0 ≤ v i}
  let K : Set (ι → ℝ) := WithLp.ofLp '' (Metric.closedBall (0 : EuclideanSpace ℝ ι) R) ∩ O
  have hO : IsClosed O := by
    rw [show O = ⋂ i : ι, {v : ι → ℝ | 0 ≤ v i} by ext v; simp [O]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).image (PiLp.continuous_ofLp 2 _)).inter_right hO
  have hzK : (0 : ι → ℝ) ∈ K := by
    refine ⟨⟨0, Metric.mem_closedBall_self hR, rfl⟩, fun _ => le_rfl⟩
  have hf : Continuous f :=
    (continuous_quad Qε).add (continuous_const.mul (continuous_const.dotProduct continuous_id))
  obtain ⟨y, hy, hymin⟩ := hK.exists_isMinOn ⟨0, hzK⟩ hf.continuousOn
  have hy0 : f y ≤ 0 := by
    have hh : f y ≤ f 0 := isMinOn_iff.mp hymin 0 hzK
    simpa [f] using hh
  refine ⟨y, hy.2, fun v hv => ?_⟩
  change f y ≤ f v
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  by_cases hw : ‖w‖ ≤ R
  · have hwK : w ∈ Metric.closedBall 0 R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    exact isMinOn_iff.mp hymin v ⟨⟨w, hwK, rfl⟩, hv⟩
  have hnorm : ‖w‖ = Real.sqrt (∑ i, v i ^ 2) := by
    simp [w, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hbNorm : β = Real.sqrt (∑ i, b i ^ 2) := by
    simp [β, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hvSq : v ⬝ᵥ v = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [w, dotProduct, pow_two]
  have hlin : -(β * ‖w‖) ≤ b ⬝ᵥ v := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (-b) v
    simp only [Pi.neg_apply, neg_sq, neg_mul, Finset.sum_neg_distrib] at hh
    rw [← hbNorm, ← hnorm] at hh
    exact neg_le.mp hh
  have hquad : ε * ‖w‖ ^ 2 ≤ v ⬝ᵥ (Qε *ᵥ v) := by
    change ε * ‖w‖ ^ 2 ≤ v ⬝ᵥ ((Q + ε • (1 : Matrix ι ι ℝ)) *ᵥ v)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hvSq]
    exact le_add_of_nonneg_left (psd_quad_nonneg hQ v)
  have hRlt : R < ‖w‖ := lt_of_not_ge hw
  have hdiv : 2 * β / ε < ‖w‖ := by dsimp [R] at hRlt; linarith
  have hstrict : 0 < ε * ‖w‖ - 2 * β := by
    have hh := (div_lt_iff₀ hε).mp hdiv
    linarith [mul_comm ε ‖w‖]
  have hpos := mul_pos (hR.trans_lt hRlt) hstrict
  have hfactor : ‖w‖ * (ε * ‖w‖ - 2 * β) = ε * ‖w‖ ^ 2 - 2 * (β * ‖w‖) := by ring
  have hfv : 0 < f v := by
    dsimp [f]
    linarith only [hpos, hfactor, hquad, hlin]
  exact hy0.trans hfv.le

private theorem orthant_complementarity {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (b y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hmin : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      y ⬝ᵥ (Q *ᵥ y) + 2 * (b ⬝ᵥ y) ≤ v ⬝ᵥ (Q *ᵥ v) + 2 * (b ⬝ᵥ v)) :
    let g := Q *ᵥ y + b
    (∀ i, 0 ≤ g i) ∧ ∀ i, y i * g i = 0 := by
  classical
  let g := Q *ᵥ y + b
  have hvar (i : ι) (t : ℝ) (ht : 0 ≤ y i + t) :
      0 ≤ 2 * t * g i + t ^ 2 * Q i i := by
    have hm := hmin _ (nonneg_add_single hy i ht)
    rw [quad_single_add hQ.isHermitian, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_single_one] at hm
    change 0 ≤ 2 * t * ((Q *ᵥ y) i + b i) + t ^ 2 * Q i i
    linarith only [hm, show 2 * t * ((Q *ᵥ y) i + b i) =
      2 * t * (Q *ᵥ y) i + 2 * (t * b i) by ring]
  have hg (i : ι) : 0 ≤ g i :=
    linear_nonneg_of_quadratic_variation hQ.diag_nonneg
      (fun t ht => hvar i t (add_nonneg (hy i) ht.le))
  refine ⟨hg, fun i => ?_⟩
  change y i * g i = 0
  by_cases hi : y i = 0
  · rw [hi, zero_mul]
  suffices hg0 : g i = 0 by rw [hg0, mul_zero]
  by_contra hne
  have hgi : 0 < g i := lt_of_le_of_ne (hg i) (Ne.symm hne)
  have hyi : 0 < y i := lt_of_le_of_ne (hy i) (Ne.symm hi)
  let d := Q i i
  have hd : 0 ≤ d := hQ.diag_nonneg
  have hd1 : 0 < d + 1 := by linarith
  let s := min (y i) (g i / (d + 1))
  have hs : 0 < s := lt_min hyi (div_pos hgi hd1)
  have hsd : s * (d + 1) ≤ g i := (le_div_iff₀ hd1).mp (min_le_right _ _)
  have hsd' : s * d ≤ g i := by linarith [show s * (d + 1) = s * d + s by ring]
  have hnegative : -2 * g i + s * d < 0 := by linarith
  have hp := mul_neg_of_pos_of_neg hs hnegative
  have hf : s * (-2 * g i + s * d) = 2 * (-s) * g i + (-s) ^ 2 * d := by ring
  have hfeasible : 0 ≤ y i + -s := by linarith [min_le_left (y i) (g i / (d + 1))]
  exact (not_lt_of_ge (hvar i (-s) hfeasible)) (hf ▸ hp)

private theorem spn_regularized_block {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    {b : ι → ℝ} {c ε : ℝ} (hA : COP (block Q b c)) (hε : 0 < ε) [DecidableEq ι] :
    SPN (block (Q + ε • (1 : Matrix ι ι ℝ)) b c) := by
  let Qε := Q + ε • (1 : Matrix ι ι ℝ)
  have hI : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosSemidef.one
  have hQε : Qε.PosSemidef := hQ.add (hI.smul hε.le)
  have hAε : COP (block Qε b c) := by
    refine hA.of_le (block_isHermitian hQε.isHermitian b c) ?_
    intro i j
    cases i with
    | none => cases j <;> exact le_rfl
    | some i =>
      cases j with
      | none => exact le_rfl
      | some j =>
        change Q i j ≤ Q i j + ε * (1 : Matrix ι ι ℝ) i j
        exact le_add_of_nonneg_right (mul_nonneg hε.le (by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]))
  obtain ⟨y, hy, hmin⟩ := exists_orthant_minimizer hQ b hε
  let g := Qε *ᵥ y + b
  obtain ⟨hg, hcomp⟩ := orthant_complementarity hQε b y hy hmin
  have hdot : y ⬝ᵥ (Qε *ᵥ y) + b ⬝ᵥ y = 0 := by
    rw [dotProduct_comm b y, ← dotProduct_add]
    exact Finset.sum_eq_zero fun i _ => hcomp i
  let P := block Qε (-(Qε *ᵥ y)) (y ⬝ᵥ (Qε *ᵥ y))
  have hP : P.PosSemidef := by
    refine psd_of_quad_nonneg (block_isHermitian hQε.isHermitian _ _) fun x => ?_
    let v : ι → ℝ := x ∘ some
    let t : ℝ := x none
    have hq := psd_quad_nonneg hQε (v + (-t) • y)
    rw [quad_add_smul hQε.isHermitian] at hq
    change 0 ≤ x ⬝ᵥ (block Qε (-(Qε *ᵥ y)) (y ⬝ᵥ (Qε *ᵥ y)) *ᵥ x)
    rw [block_quad, neg_dotProduct]
    change 0 ≤ v ⬝ᵥ (Qε *ᵥ v) + 2 * t * (-(Qε *ᵥ y ⬝ᵥ v)) +
      (y ⬝ᵥ (Qε *ᵥ y)) * t ^ 2
    rw [dotProduct_comm (Qε *ᵥ y) v]
    have hsym : v ⬝ᵥ (Qε *ᵥ y) = y ⬝ᵥ (Qε *ᵥ v) := by
      simpa only [hQε.isHermitian.isSymm.eq] using Matrix.dotProduct_transpose_mulVec Qε v y
    rw [hsym]
    convert hq using 1 <;> ring
  let x : Option ι → ℝ := fun i => i.elim 1 y
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    cases i with
    | none => exact zero_le_one
    | some i => exact hy i
  have hc : y ⬝ᵥ (Qε *ᵥ y) ≤ c := by
    have h := hAε.quad_nonneg hx
    rw [block_quad] at h
    change 0 ≤ y ⬝ᵥ (Qε *ᵥ y) + 2 * 1 * (b ⬝ᵥ y) + c * 1 ^ 2 at h
    linarith only [h, hdot]
  refine spn_of_posSemidef_le hP hAε.isHermitian ?_
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact hc
    | some j =>
      change -(Qε *ᵥ y) j ≤ b j
      have hj : 0 ≤ (Qε *ᵥ y) j + b j := hg j
      linarith
  | some i =>
    cases j with
    | none =>
      change -(Qε *ᵥ y) i ≤ b i
      have hi : 0 ≤ (Qε *ᵥ y) i + b i := hg i
      linarith
    | some j => exact le_rfl

private theorem spn_block {Q : Matrix ι ι ℝ} {b : ι → ℝ} {c : ℝ}
    (hA : COP (block Q b c)) (hQ : Q.PosSemidef) : SPN (block Q b c) := by
  classical
  let F (ε : ℝ) := block (Q + ε • (1 : Matrix ι ι ℝ)) b c
  have hF : Continuous F := by
    apply continuous_matrix
    intro i j
    cases i with
    | none => cases j <;> exact continuous_const
    | some i =>
      cases j with
      | none => exact continuous_const
      | some j =>
        change Continuous (fun ε : ℝ => Q i j + ε * (1 : Matrix ι ι ℝ) i j)
        exact continuous_const.add (continuous_id.mul continuous_const)
  have hpre : IsClosed (F ⁻¹' {A : Matrix (Option ι) (Option ι) ℝ | SPN A}) :=
    isClosed_SPN.preimage hF
  have hpos : Ioi (0 : ℝ) ⊆ F ⁻¹' {A : Matrix (Option ι) (Option ι) ℝ | SPN A} :=
    fun ε hε => spn_regularized_block hQ hA hε
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact le_rfl
  have h : SPN (F 0) := closure_minimal hpos hpre hzero
  simpa [F] using h

/-- A copositive matrix with a PSD principal block after deleting one index is SPN. -/
theorem COP.spn_of_psd_delete (hA : COP A) (r : ι)
    (hQ : (A.submatrix (Subtype.val : {i // i ≠ r} → ι) Subtype.val).PosSemidef) :
    SPN A := by
  classical
  let e := Equiv.optionSubtypeNe r
  let Q := A.submatrix (Subtype.val : {i // i ≠ r} → ι)
    (Subtype.val : {i // i ≠ r} → ι)
  let b : {i // i ≠ r} → ℝ := fun i => A i r
  have hblock : A.submatrix e e = block Q b (A r r) := by
    ext i j
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact hA.isHermitian.isSymm.apply (j : ι) r
    | some i => cases j <;> rfl
  have hAc : COP (block Q b (A r r)) := by
    rw [← hblock]
    exact hA.submatrix e.toEmbedding
  have hspn := (spn_block hAc hQ).submatrix e.symm
  rw [← hblock] at hspn
  have hreindex : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact hreindex ▸ hspn

end OneVertex

/-- The indices at which a vector is strictly positive. -/
noncomputable def positiveSupport (z : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => 0 < z i)

/-- The indices where the matrix times the specified vector is zero. -/
noncomputable def zeroGradient (A : Matrix ι ι ℝ) (z : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => (A *ᵥ z) i = 0)

@[simp] theorem mem_positiveSupport {z : ι → ℝ} {i : ι} :
    i ∈ positiveSupport z ↔ 0 < z i := by
  classical
  simp [positiveSupport]

@[simp] theorem mem_zeroGradient {z : ι → ℝ} {i : ι} :
    i ∈ zeroGradient A z ↔ (A *ᵥ z) i = 0 := by
  classical
  simp [zeroGradient]

private theorem spn_of_large_psd_principal (hA : COP A) (s : Finset ι)
    (hs : Fintype.card ι - 1 ≤ s.card)
    (hP : (A.submatrix (Subtype.val : ↥s → ι) Subtype.val).PosSemidef) :
    SPN A := by
  classical
  by_cases hall : ∀ i, i ∈ s
  · exact spn_of_posSemidef (hP.submatrix (fun i : ι => (⟨i, hall i⟩ : ↥s)))
  obtain ⟨r, hr⟩ := not_forall.mp hall
  have hcard : sᶜ.card ≤ 1 := by
    rw [Finset.card_compl]
    omega
  have hrest (i : ι) (hi : i ≠ r) : i ∈ s := by
    by_contra his
    have hpair : ({i, r} : Finset ι) ⊆ sᶜ := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_compl.mpr his
      · exact Finset.mem_compl.mpr hr
    have hle := Finset.card_le_card hpair
    have htwo : ({i, r} : Finset ι).card = 2 := by simp [hi]
    omega
  exact hA.spn_of_psd_delete r
    (hP.submatrix (fun i : {i // i ≠ r} => (⟨i, hrest i i.property⟩ : ↥s)))

/-- A nonnegative zero with support of size at least the dimension minus one implies SPN. -/
theorem COP.spn_of_large_zero_support (hA : COP A) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hq : z ⬝ᵥ (A *ᵥ z) = 0)
    (hs : Fintype.card ι - 1 ≤ (positiveSupport z).card) : SPN A := by
  classical
  exact spn_of_large_psd_principal hA (positiveSupport z) hs
    (hA.posSemidef_submatrix_of_support hz hq ⟨Subtype.val, Subtype.val_injective⟩
      (fun i => mem_positiveSupport.mp i.property))

/-- Support of size at least the dimension minus two suffices when the zero gradient
has at least the dimension minus one coordinates. -/
theorem COP.spn_of_large_zero_support_and_gradient (hA : COP A) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hq : z ⬝ᵥ (A *ᵥ z) = 0)
    (hs : Fintype.card ι - 2 ≤ (positiveSupport z).card)
    (hg : Fintype.card ι - 1 ≤ (zeroGradient A z).card) : SPN A := by
  classical
  by_cases hlarge : Fintype.card ι - 1 ≤ (positiveSupport z).card
  · exact hA.spn_of_large_zero_support hz hq hlarge
  obtain ⟨r, hrg, hrs⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (show (positiveSupport z).card <
      (zeroGradient A z).card by omega)
  have hcard : Fintype.card ι - 1 ≤ (insert r (positiveSupport z)).card := by
    rw [Finset.card_insert_of_notMem hrs]
    omega
  refine spn_of_large_psd_principal hA (insert r (positiveSupport z)) hcard ?_
  refine hA.posSemidef_submatrix_of_support_insert hz hq (mem_zeroGradient.mp hrg)
    ⟨Subtype.val, Subtype.val_injective⟩ (fun i => ?_)
  rcases Finset.mem_insert.mp i.property with hr | hi
  · exact Or.inr hr
  · exact Or.inl (mem_positiveSupport.mp hi)

end D5.S3.LinearAlgebra.Copositive
