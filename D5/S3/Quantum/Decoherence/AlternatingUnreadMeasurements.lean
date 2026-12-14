/- GID: D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/AlternatingUnreadMeasurements
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive overlap components govern alternating rank-one unread measurements. -/

import D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics
import D5.S3.Quantum.Foundation.FiniteStateChannel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Alternating rank-one unread measurements

Rows are second-basis labels and columns are first-basis labels. The support
relation is formed on their disjoint union. The return operator on the
first-basis coordinates is the Gram matrix of the overlap.
-/

noncomputable section

open Matrix Finset
open scoped BigOperators NNReal

namespace D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements

open ProjectedUnistochasticDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive overlap edges, directed from first-basis labels to second-basis labels. -/
def OverlapEdge (B : Matrix ι ι ℝ) : Sum ι ι → Sum ι ι → Prop
  | .inl i, .inr j => 0 < B j i
  | _, _ => False

/-- Connectedness in the bipartite positive support, with the two label sets kept separate. -/
abbrev SameComponent (B : Matrix ι ι ℝ) := Relation.EqvGen (OverlapEdge B)

/-- Sum of squared entries of a real coordinate vector. -/
def energy (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem row_variance (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) (j : ι) :
    (∑ i, B j i * (x i - (B *ᵥ x) j) ^ 2) =
      (∑ i, B j i * x i ^ 2) - (B *ᵥ x) j ^ 2 := by
  let y := (B *ᵥ x) j
  change (∑ i, B j i * (x i - y) ^ 2) = (∑ i, B j i * x i ^ 2) - y ^ 2
  calc
    _ = ∑ i, (B j i * x i ^ 2 - (B j i * x i) * (2 * y) + B j i * y ^ 2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
        sum_row_of_mem_doublyStochastic hB, one_mul]
      change (∑ i, B j i * x i ^ 2) - y * (2 * y) + y ^ 2 = _
      ring

private theorem variance (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) :
    energy x - energy (B *ᵥ x) = ∑ j, ∑ i, B j i * (x i - (B *ᵥ x) j) ^ 2 := by
  simp_rw [row_variance B hB x]
  rw [sum_sub_distrib, energy, energy]
  rw [show (∑ j, ∑ i, B j i * x i ^ 2) = ∑ i, ∑ j, B j i * x i ^ 2 from sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, sum_col_of_mem_doublyStochastic hB, one_mul]

private theorem eq_of_edge_of_energy_eq (B : Matrix ι ι ℝ)
    (hB : B ∈ doublyStochastic ℝ ι) {x : ι → ℝ}
    (h : energy (B *ᵥ x) = energy x) {i j : ι} (hij : 0 < B j i) :
    x i = (B *ᵥ x) j := by
  have hz := (variance B hB x).symm
  rw [h, sub_self] at hz
  have hrow := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ univ) => sum_nonneg
      (fun i _ => mul_nonneg (nonneg_of_mem_doublyStochastic hB) (sq_nonneg _)))).mp hz j
        (mem_univ j)
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ univ) => mul_nonneg (nonneg_of_mem_doublyStochastic hB)
      (sq_nonneg (x i - (B *ᵥ x) j)))).mp hrow i (mem_univ i)
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    ((mul_eq_zero.mp hi).resolve_left hij.ne'))

private theorem energy_eq_iff_edges (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) :
    energy (B *ᵥ x) = energy x ↔ ∀ i j, 0 < B j i → x i = (B *ᵥ x) j := by
  constructor
  · intro h i j hij
    exact eq_of_edge_of_energy_eq B hB h hij
  · intro h
    have hv := variance B hB x
    have hz : (∑ j, ∑ i, B j i * (x i - (B *ᵥ x) j) ^ 2) = 0 := by
      apply sum_eq_zero
      intro j _
      apply sum_eq_zero
      intro i _
      rcases (nonneg_of_mem_doublyStochastic hB (i := j) (j := i)).eq_or_lt with hz | hp
      · simp [← hz]
      · simp [h i j hp]
    linarith

omit [Fintype ι] [DecidableEq ι] in
theorem component_eq_of_edges (B : Matrix ι ι ℝ) {f : Sum ι ι → ℂ}
    (h : ∀ i j, 0 < B j i → f (.inl i) = f (.inr j))
    {a b : Sum ι ι} (hab : SameComponent B a b) : f a = f b := by
  induction hab with
  | rel a b he =>
    cases a <;> cases b
    · contradiction
    · exact h _ _ he
    · contradiction
    · contradiction
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The norm deficit and equality conditions of the overlap on real amplitudes. -/
theorem overlap_energy (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (x : ι → ℝ) :
    let B := transitionMatrix U
    energy x - energy (B *ᵥ x) = (∑ j, ∑ i, B j i * (x i - (B *ᵥ x) j) ^ 2) ∧
      (energy (B *ᵥ x) = energy x ↔
        ∀ i j, 0 < B j i → x i = (B *ᵥ x) j) := by
  have hB := (projected_dynamics_is_unistochastic U x hU).2.2.1
  exact ⟨variance _ hB x, energy_eq_iff_edges _ hB x⟩

/-- Diagonal entries in second-basis coordinates, followed by transport back to the first basis. -/
def secondReadout (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  unitaryEvolution (star U) (projectiveReadout (unitaryEvolution U X))

/-- One pair of unread measurements, with the first-basis measurement applied first. -/
def pairReadout (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  secondReadout U (projectiveReadout X)

/-- Complex-linear extension of an overlap matrix. -/
def complexOverlap (B : Matrix ι ι ℝ) : Matrix ι ι ℂ := B.map Complex.ofReal

theorem evolution_cancel (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) :
    unitaryEvolution (star U) (unitaryEvolution U X) = X := by
  simp only [unitaryEvolution, star_star]
  rw [← mul_assoc (star U) (U * X), ← mul_assoc (star U) U X,
    Unitary.star_mul_self_of_mem hU, one_mul, mul_assoc,
    Unitary.star_mul_self_of_mem hU, mul_one]

theorem diagonal_overlap (U : Matrix ι ι ℂ) (x : ι → ℂ) :
    Matrix.diag (unitaryEvolution U (Matrix.diagonal x)) =
      complexOverlap (transitionMatrix U) *ᵥ x := by
  funext j
  rw [Matrix.diag_apply, unitaryEvolution, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, Matrix.mulVec, dotProduct, complexOverlap,
    Matrix.map_apply, transitionMatrix, RHLinalg.normSqMatrix, Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_right_comm, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem overlap_star (U : Matrix ι ι ℂ) :
    complexOverlap (transitionMatrix (star U)) = (complexOverlap (transitionMatrix U))ᵀ := by
  ext i j
  simp [complexOverlap, transitionMatrix, RHLinalg.normSqMatrix, Matrix.star_apply]

private theorem diag_return (U : Matrix ι ι ℂ) (x : ι → ℂ) :
    Matrix.diag (unitaryEvolution (star U) (Matrix.diagonal x)) =
      (complexOverlap (transitionMatrix U))ᵀ *ᵥ x := by
  rw [diagonal_overlap, overlap_star]

/-- Pair iterations use alternating overlaps. The exponent of the first-basis return matrix
counts only the returns before the final second-basis readout. -/
theorem pair_readout_power (U : Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (n : ℕ) :
    let B := complexOverlap (transitionMatrix U)
    (pairReadout U)^[n + 1] X =
      unitaryEvolution (star U)
        (Matrix.diagonal (B *ᵥ ((Bᵀ * B) ^ n *ᵥ Matrix.diag X))) := by
  dsimp only
  let B := complexOverlap (transitionMatrix U)
  change (pairReadout U)^[n + 1] X =
    unitaryEvolution (star U) (Matrix.diagonal (B *ᵥ ((Bᵀ * B) ^ n *ᵥ Matrix.diag X)))
  induction n with
  | zero =>
    rw [Function.iterate_one, pow_zero, one_mulVec]
    simp only [pairReadout, secondReadout, projectiveReadout, diagonal_overlap, B]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change unitaryEvolution (star U) (Matrix.diagonal (Matrix.diag
      (unitaryEvolution U (Matrix.diagonal (Matrix.diag (unitaryEvolution (star U)
        (Matrix.diagonal (B *ᵥ ((Bᵀ * B) ^ n *ᵥ Matrix.diag X))))))))) = _
    rw [diagonal_overlap, diag_return, pow_succ', ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]

/-- Recording both endpoints in the first basis yields one Gram-matrix factor per pair. -/
theorem first_basis_return (U : Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (n : ℕ) :
    let B := complexOverlap (transitionMatrix U)
    Matrix.diag ((pairReadout U)^[n] X) = (Bᵀ * B) ^ n *ᵥ Matrix.diag X := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pair_readout_power]
    dsimp only
    rw [diag_return, pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
private theorem energy_gram (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    energy (B *ᵥ x) = x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [energy, dotProduct, pow_two]

omit [DecidableEq ι] in
theorem mulVec_re (B : Matrix ι ι ℝ) (x : ι → ℂ) :
    (fun j => ((complexOverlap B *ᵥ x) j).re) = B *ᵥ (fun i => (x i).re) := by
  ext j
  simp [complexOverlap, Matrix.mulVec, dotProduct, Complex.mul_re, Complex.re_sum]

omit [DecidableEq ι] in
theorem mulVec_im (B : Matrix ι ι ℝ) (x : ι → ℂ) :
    (fun j => ((complexOverlap B *ᵥ x) j).im) = B *ᵥ (fun i => (x i).im) := by
  ext j
  simp [complexOverlap, Matrix.mulVec, dotProduct, Complex.mul_im, Complex.im_sum]

omit [Fintype ι] [DecidableEq ι] in
private theorem complexOverlap_transpose (B : Matrix ι ι ℝ) :
    complexOverlap Bᵀ = (complexOverlap B)ᵀ := rfl

private theorem intertwines_diagonal (U : Matrix ι ι ℂ) {x y : ι → ℂ}
    (h : ∀ i j, 0 < transitionMatrix U j i → x i = y j) :
    U * Matrix.diagonal x = Matrix.diagonal y * U := by
  ext j i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hji : U j i = 0
  · simp [hji]
  · have hp : 0 < transitionMatrix U j i := by
      change 0 < ‖U j i‖ ^ 2
      exact pow_pos (norm_pos_iff.mpr hji) _
    rw [h i j hp, mul_comm]

theorem shared_diagonal (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) {x y : ι → ℂ}
    (h : ∀ i j, 0 < transitionMatrix U j i → x i = y j) :
    unitaryEvolution U (Matrix.diagonal x) = Matrix.diagonal y := by
  rw [unitaryEvolution, intertwines_diagonal U h, mul_assoc,
    Unitary.mul_star_self_of_mem hU, mul_one]

/-- A matrix survives all alternating pairs exactly when it is diagonal in the first
basis and its diagonal admits common coefficients on the bipartite support components. -/
theorem pair_fixed_iff (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    pairReadout U X = X ↔
      ∃ f : Sum ι ι → ℂ,
        (∀ a b, SameComponent (transitionMatrix U) a b → f a = f b) ∧
        X = Matrix.diagonal (fun i => f (.inl i)) := by
  let B := transitionMatrix U
  let C := complexOverlap B
  let x := Matrix.diag X
  let y := C *ᵥ x
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  constructor
  · intro hX
    have hpair : unitaryEvolution (star U) (Matrix.diagonal y) = X := by
      simpa only [Function.iterate_one, pow_zero, one_mulVec, x, y, C, B] using
        (pair_readout_power U X 0).symm.trans hX
    have hx : Cᵀ *ᵥ y = x := by
      have hd := congrArg Matrix.diag hpair
      simpa only [diag_return, x, C, B] using hd
    have hre : Bᵀ *ᵥ (B *ᵥ (fun i => (x i).re)) = fun i => (x i).re := by
      have h := congrArg (fun v : ι → ℂ => fun i => (v i).re) hx
      simpa only [C, y, ← complexOverlap_transpose, mulVec_re] using h
    have him : Bᵀ *ᵥ (B *ᵥ (fun i => (x i).im)) = fun i => (x i).im := by
      have h := congrArg (fun v : ι → ℂ => fun i => (v i).im) hx
      simpa only [C, y, ← complexOverlap_transpose, mulVec_im] using h
    have edge (i j : ι) (hij : 0 < B j i) : x i = y j := by
      apply Complex.ext
      · have h := eq_of_edge_of_energy_eq B hB
          (x := fun i => (x i).re) (by
            rw [energy_gram, ← Matrix.mulVec_mulVec, hre]
            simp only [energy, dotProduct, pow_two]) hij
        exact h.trans (congrFun (mulVec_re B x) j).symm
      · have h := eq_of_edge_of_energy_eq B hB
          (x := fun i => (x i).im) (by
            rw [energy_gram, ← Matrix.mulVec_mulVec, him]
            simp only [energy, dotProduct, pow_two]) hij
        exact h.trans (congrFun (mulVec_im B x) j).symm
    refine ⟨Sum.elim x y, fun a b hab => component_eq_of_edges B edge hab, ?_⟩
    rw [← hpair, ← shared_diagonal U hU edge, evolution_cancel U hU]
    rfl
  · rintro ⟨f, hf, rfl⟩
    have he (i j : ι) (hij : 0 < B j i) : f (.inl i) = f (.inr j) :=
      hf _ _ (.rel _ _ hij)
    simp only [pairReadout, secondReadout, projectiveReadout, Matrix.diag_diagonal,
      shared_diagonal U hU he]
    rw [← shared_diagonal U hU he, evolution_cancel U hU]

omit [Fintype ι] [DecidableEq ι] in
private theorem component_indicator_eq {B : Matrix ι ι ℝ} {a b c : Sum ι ι}
    (h : SameComponent B a b) :
    SameComponent B c a ↔ SameComponent B c b :=
  ⟨fun hca => .trans _ _ _ hca h, fun hcb => .trans _ _ _ hcb (.symm _ _ h)⟩

/-- The first-basis labels in the component of a vertex. -/
noncomputable def columns (B : Matrix ι ι ℝ) (a : Sum ι ι) : Finset ι :=
  open scoped Classical in univ.filter fun i => SameComponent B a (.inl i)

/-- The second-basis labels in the component of a vertex. -/
noncomputable def rows (B : Matrix ι ι ℝ) (a : Sum ι ι) : Finset ι :=
  open scoped Classical in univ.filter fun j => SameComponent B a (.inr j)

omit [DecidableEq ι] in
theorem mem_columns {B : Matrix ι ι ℝ} {a : Sum ι ι} {i : ι} :
    i ∈ columns B a ↔ SameComponent B a (.inl i) := by simp [columns]

omit [DecidableEq ι] in
private theorem mem_rows {B : Matrix ι ι ℝ} {a : Sum ι ι} {j : ι} :
    j ∈ rows B a ↔ SameComponent B a (.inr j) := by simp [rows]

theorem within_component (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (a : Sum ι ι) (i j : ι) (hne : ¬ (i ∈ columns B a ↔ j ∈ rows B a)) : B j i = 0 := by
  apply le_antisymm _ (nonneg_of_mem_doublyStochastic hB)
  refine le_of_not_gt fun hij => hne ?_
  have he : SameComponent B (.inl i) (.inr j) := .rel _ _ hij
  exact mem_columns.trans ((component_indicator_eq he).trans mem_rows.symm)

theorem component_row_sum (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (a : Sum ι ι) (j : ι) (hj : j ∈ rows B a) : ∑ i ∈ columns B a, B j i = 1 := by
  rw [← sum_row_of_mem_doublyStochastic hB j]
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  exact within_component B hB a i j (by simp [hi, hj])

theorem component_col_sum (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (a : Sum ι ι) (i : ι) (hi : i ∈ columns B a) : ∑ j ∈ rows B a, B j i = 1 := by
  rw [← sum_col_of_mem_doublyStochastic hB i]
  refine sum_subset (subset_univ _) fun j _ hj => ?_
  exact within_component B hB a i j (by simp [hi, hj])

/-- Each bipartite component contains the same number of first- and second-basis labels. -/
theorem component_balance (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (a : Sum ι ι) :
    (columns (transitionMatrix U) a).card = (rows (transitionMatrix U) a).card := by
  let B := transitionMatrix U
  change (columns B a).card = (rows B a).card
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  suffices h : ((columns B a).card : ℝ) = (rows B a).card by exact_mod_cast h
  calc
    _ = ∑ i ∈ columns B a, ∑ j ∈ rows B a, B j i := by
      rw [sum_congr rfl (component_col_sum B hB a), sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ j ∈ rows B a, ∑ i ∈ columns B a, B j i := sum_comm
    _ = _ := by
      rw [sum_congr rfl (component_row_sum B hB a), sum_const, nsmul_eq_mul, mul_one]

/-- Uniform averaging on the first-basis side of each component. -/
def componentAverage (B : Matrix ι ι ℝ) (x : ι → ℂ) (i : ι) : ℂ :=
  (∑ k ∈ columns B (.inl i), x k) / ((columns B (.inl i)).card : ℂ)

/-- The candidate limit distributes each component's trace mass uniformly. -/
def componentReadout (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (componentAverage (transitionMatrix U) (Matrix.diag X))

omit [DecidableEq ι] in
theorem columns_eq {B : Matrix ι ι ℝ} {a b : Sum ι ι} (hab : SameComponent B a b) :
    columns B a = columns B b := by
  ext i
  rw [mem_columns, mem_columns]
  exact ⟨fun h => .trans _ _ _ (.symm _ _ hab) h, fun h => .trans _ _ _ hab h⟩

omit [DecidableEq ι] in
theorem component_card_pos (B : Matrix ι ι ℝ) (i : ι) :
    0 < (columns B (.inl i)).card :=
  card_pos.mpr ⟨i, mem_columns.mpr (.refl _)⟩

/-- The component average is the unique alternating fixed matrix with the same
component traces as the initial matrix. -/
theorem component_readout_unique (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X Y : Matrix ι ι ℂ) :
    Y = componentReadout U X ↔
      pairReadout U Y = Y ∧ ∀ i : ι,
        (∑ k ∈ columns (transitionMatrix U) (.inl i), Y k k) =
          ∑ k ∈ columns (transitionMatrix U) (.inl i), X k k := by
  let B := transitionMatrix U
  constructor
  · rintro rfl
    refine ⟨(pair_fixed_iff U hU _).mpr ⟨fun a =>
      (∑ k ∈ columns B a, X k k) / ((columns B a).card : ℂ),
      fun a b hab => by dsimp only; rw [columns_eq (B := B) hab], rfl⟩, ?_⟩
    intro i
    simp only [componentReadout, Matrix.diagonal_apply_eq, componentAverage, Matrix.diag_apply]
    rw [sum_congr rfl (fun k hk => by rw [← columns_eq (mem_columns.mp hk)]),
      sum_const, nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast (component_card_pos B i).ne'
  · rintro ⟨hY, hsum⟩
    obtain ⟨f, hf, rfl⟩ := (pair_fixed_iff U hU Y).mp hY
    apply congrArg Matrix.diagonal
    funext i
    specialize hsum i
    simp only [Matrix.diagonal_apply_eq] at hsum
    rw [sum_congr rfl (fun k hk => (hf _ _ (mem_columns.mp hk)).symm),
      sum_const, nsmul_eq_mul] at hsum
    change f (.inl i) = (∑ k ∈ columns B (.inl i), X k k) / _
    rw [← hsum, mul_comm, mul_div_cancel_right₀]
    exact_mod_cast (component_card_pos B i).ne'

omit [DecidableEq ι] in
theorem gram_pos (B : Matrix ι ι ℝ) : (Bᵀ * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B

/-- Return eigenvalues are the squared singular values of the overlap. -/
def returnEigenvalue (B : Matrix ι ι ℝ) : ι → ℝ := (gram_pos B).isHermitian.eigenvalues

/-- A real orthonormal eigenbasis for the first-basis return operator. -/
def returnBasis (B : Matrix ι ι ℝ) : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) :=
  (gram_pos B).isHermitian.eigenvectorBasis

theorem gram_power_basis (B : Matrix ι ι ℝ) (i : ι) (n : ℕ) :
    (Bᵀ * B) ^ n *ᵥ (returnBasis B i : ι → ℝ) =
      returnEigenvalue B i ^ n • (returnBasis B i : ι → ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    have he : (Bᵀ * B) *ᵥ (returnBasis B i : ι → ℝ) =
        returnEigenvalue B i • (returnBasis B i : ι → ℝ) :=
      (gram_pos B).isHermitian.mulVec_eigenvectorBasis i
    rw [he, smul_smul, pow_succ]

theorem gram_power_split (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (n : ℕ) :
    (Bᵀ * B) ^ n *ᵥ (x : ι → ℝ) =
      ∑ i, ((returnBasis B).repr x i * returnEigenvalue B i ^ n) •
        (returnBasis B i : ι → ℝ) := by
  have h := congrArg (fun y : EuclideanSpace ℝ ι => (y : ι → ℝ)) ((returnBasis B).sum_repr x)
  change ((∑ i, (returnBasis B).repr x i • returnBasis B i : EuclideanSpace ℝ ι) : ι → ℝ)
    = (x : ι → ℝ) at h
  have h' : (∑ i, (returnBasis B).repr x i • (returnBasis B i : ι → ℝ)) = (x : ι → ℝ) := by
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using h
  nth_rw 1 [← h']
  change ((Bᵀ * B) ^ n).mulVecLin (∑ i, (returnBasis B).repr x i •
    (returnBasis B i : ι → ℝ)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, Matrix.mulVecLin_apply, gram_power_basis, smul_smul]

theorem dot_basis (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    (x : ι → ℝ) ⬝ᵥ (returnBasis B i : ι → ℝ) = (returnBasis B).repr x i := by
  rw [dotProduct_comm, (returnBasis B).repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  rw [star_trivial, dotProduct_comm]

theorem gram_power_form (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (n : ℕ) :
    (x : ι → ℝ) ⬝ᵥ ((Bᵀ * B) ^ n *ᵥ (x : ι → ℝ)) =
      ∑ i, (returnBasis B).repr x i ^ 2 * returnEigenvalue B i ^ n := by
  rw [gram_power_split, dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_smul, dot_basis]
  simp only [smul_eq_mul]
  ring

private theorem gram_power_transpose (B : Matrix ι ι ℝ) (n : ℕ) :
    ((Bᵀ * B) ^ n)ᵀ = (Bᵀ * B) ^ n := by
  rw [transpose_pow, transpose_mul, transpose_transpose]

theorem half_return_form (B : Matrix ι ι ℝ) (x : ι → ℝ) (n : ℕ) :
    energy (B *ᵥ ((Bᵀ * B) ^ n *ᵥ x)) = x ⬝ᵥ ((Bᵀ * B) ^ (2 * n + 1) *ᵥ x) := by
  let A := Bᵀ * B
  rw [energy_gram]
  change (A ^ n *ᵥ x) ⬝ᵥ (A *ᵥ (A ^ n *ᵥ x)) = x ⬝ᵥ (A ^ (2 * n + 1) *ᵥ x)
  calc
    _ = (A *ᵥ (A ^ n *ᵥ x)) ⬝ᵥ ((A ^ n)ᵀ *ᵥ x) := by
      rw [gram_power_transpose, dotProduct_comm]
    _ = x ⬝ᵥ (A ^ n *ᵥ (A *ᵥ (A ^ n *ᵥ x))) :=
      dotProduct_transpose_mulVec _ _ _
    _ = _ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ, ← pow_add]
      rw [show n + 1 + n = 2 * n + 1 by omega]

private theorem full_return_form (B : Matrix ι ι ℝ) (x : ι → ℝ) (n : ℕ) :
    energy ((Bᵀ * B) ^ n *ᵥ x) = x ⬝ᵥ ((Bᵀ * B) ^ (2 * n) *ᵥ x) := by
  let A := Bᵀ * B
  have hs (y : ι → ℝ) : energy y = y ⬝ᵥ y := by simp only [energy, dotProduct, pow_two]
  rw [hs]
  change (A ^ n *ᵥ x) ⬝ᵥ (A ^ n *ᵥ x) = _
  calc
    _ = (A ^ n *ᵥ x) ⬝ᵥ ((A ^ n)ᵀ *ᵥ x) := by rw [gram_power_transpose]
    _ = _ := by rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, ← pow_add, two_mul]

theorem return_eigenvalue_le_one (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (i : ι) : returnEigenvalue B i ≤ 1 := by
  let x : ι → ℝ := returnBasis B i
  have hx : energy x = 1 := by
    change (∑ j, (returnBasis B i j) ^ 2) = 1
    rw [← EuclideanSpace.real_norm_sq_eq, (returnBasis B).orthonormal.1 i, one_pow]
  have hv := variance B hB x
  have hnon : 0 ≤ ∑ j, ∑ k, B j k * (x k - (B *ᵥ x) j) ^ 2 :=
    sum_nonneg fun j _ => sum_nonneg fun k _ =>
      mul_nonneg (nonneg_of_mem_doublyStochastic hB) (sq_nonneg _)
  have hGram : (Bᵀ * B) *ᵥ x = returnEigenvalue B i • x :=
    (gram_pos B).isHermitian.mulVec_eigenvectorBasis i
  rw [energy_gram, hGram, dotProduct_smul] at hv
  change energy x - returnEigenvalue B i * (x ⬝ᵥ x) = _ at hv
  have hxx : x ⬝ᵥ x = energy x := by simp only [energy, dotProduct, pow_two]
  rw [hxx, hx, mul_one] at hv
  linarith

/-- The largest singular value among the return eigenmodes with eigenvalue strictly below one. -/
def subunitSingularValue (B : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((univ.filter fun i => returnEigenvalue B i < 1).sup fun i =>
    (⟨returnEigenvalue B i, (gram_pos B).eigenvalues_nonneg i⟩ : ℝ≥0) : ℝ≥0)

/-- Squared energies in both coordinate conventions.
The sum coefficients are the squared coordinates in a real orthonormal return eigenbasis. -/
theorem return_spectral_energy (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (x : EuclideanSpace ℝ ι) (n : ℕ) :
    let B := transitionMatrix U
    (∀ i, 0 ≤ returnEigenvalue B i ∧ returnEigenvalue B i ≤ 1) ∧
      energy (B *ᵥ ((Bᵀ * B) ^ n *ᵥ (x : ι → ℝ))) =
        ∑ i, (returnBasis B).repr x i ^ 2 * returnEigenvalue B i ^ (2 * n + 1) ∧
      energy ((Bᵀ * B) ^ n *ᵥ (x : ι → ℝ)) =
        ∑ i, (returnBasis B).repr x i ^ 2 * returnEigenvalue B i ^ (2 * n) := by
  dsimp only
  let B := transitionMatrix U
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  refine ⟨fun i => ⟨(gram_pos B).eigenvalues_nonneg i, return_eigenvalue_le_one B hB i⟩, ?_, ?_⟩
  · rw [half_return_form, gram_power_form]
  · rw [full_return_form, gram_power_form]

/-- A real coordinate direction has no component along any unit singular mode. -/
def Centered (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ i, returnEigenvalue B i = 1 → (returnBasis B).repr x i = 0

def subunitSquare (B : Matrix ι ι ℝ) : ℝ≥0 :=
  (univ.filter fun i => returnEigenvalue B i < 1).sup fun i =>
    ⟨returnEigenvalue B i, (gram_pos B).eigenvalues_nonneg i⟩

private theorem subunitSquare_lt_one (B : Matrix ι ι ℝ) : subunitSquare B < 1 := by
  apply (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 by norm_num)).mpr
  intro i hi
  exact (mem_filter.mp hi).2

theorem subunitSquare_attained (B : Matrix ι ι ℝ) (hs : 0 < subunitSquare B) :
    ∃ i, returnEigenvalue B i < 1 ∧ returnEigenvalue B i = (subunitSquare B : ℝ) := by
  obtain ⟨i, hi, hle⟩ := (Finset.le_sup_iff hs).mp (le_refl (subunitSquare B))
  have hge : (⟨returnEigenvalue B i, (gram_pos B).eigenvalues_nonneg i⟩ : ℝ≥0) ≤
      subunitSquare B := Finset.le_sup (f := fun j =>
        (⟨returnEigenvalue B j, (gram_pos B).eigenvalues_nonneg j⟩ : ℝ≥0)) hi
  exact ⟨i, (mem_filter.mp hi).2, congrArg NNReal.toReal (le_antisymm hge hle)⟩

theorem centered_basis (B : Matrix ι ι ℝ) (i : ι) (hi : returnEigenvalue B i < 1) :
    Centered B (returnBasis B i) := by
  intro j hj
  have hij : i ≠ j := by
    intro h
    subst j
    exact (ne_of_lt hi) hj
  rw [OrthonormalBasis.repr_self]
  simp [Ne.symm hij]

private theorem centered_spectral_bound (B : Matrix ι ι ℝ)
    (hB : B ∈ doublyStochastic ℝ ι) (x : EuclideanSpace ℝ ι) (hx : Centered B x) (m : ℕ) :
    (∑ i, (returnBasis B).repr x i ^ 2 * returnEigenvalue B i ^ m) ≤
      (subunitSquare B : ℝ) ^ m * energy (x : ι → ℝ) := by
  have he : energy (x : ι → ℝ) = ∑ i, (returnBasis B).repr x i ^ 2 := by
    simpa only [pow_zero, one_mulVec, mul_one, energy, dotProduct, pow_two]
      using gram_power_form B x 0
  rw [he, mul_sum]
  apply sum_le_sum
  intro i _
  rcases (return_eigenvalue_le_one B hB i).lt_or_eq with hi | hi
  · have hsup : (⟨returnEigenvalue B i, (gram_pos B).eigenvalues_nonneg i⟩ : ℝ≥0) ≤
        subunitSquare B := Finset.le_sup (f := fun j =>
          (⟨returnEigenvalue B j, (gram_pos B).eigenvalues_nonneg j⟩ : ℝ≥0))
          (mem_filter.mpr ⟨mem_univ i, hi⟩)
    have hle : returnEigenvalue B i ≤ (subunitSquare B : ℝ) := hsup
    rw [mul_comm ((subunitSquare B : ℝ) ^ m)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((gram_pos B).eigenvalues_nonneg i) hle m) (sq_nonneg _)
  · simp [hx i hi]

private theorem centered_spectral_sharp (B : Matrix ι ι ℝ) {m : ℕ} (hm : 0 < m) :
    (∀ c : ℝ, 0 ≤ c →
      (∀ x : EuclideanSpace ℝ ι, Centered B x →
        (∑ i, (returnBasis B).repr x i ^ 2 * returnEigenvalue B i ^ m) ≤
          c * energy (x : ι → ℝ)) →
      (subunitSquare B : ℝ) ^ m ≤ c) := by
  intro c hc h
  rcases (show 0 ≤ subunitSquare B from bot_le).eq_or_lt with hs | hs
  · simpa [← hs, zero_pow hm.ne'] using hc
  · obtain ⟨i, hi, heigen⟩ := subunitSquare_attained B hs
    have hbound := h (returnBasis B i) (centered_basis B i hi)
    rw [OrthonormalBasis.repr_self, sum_eq_single i] at hbound
    · have he : energy (returnBasis B i : ι → ℝ) = 1 := by
        rw [energy, ← EuclideanSpace.real_norm_sq_eq, (returnBasis B).orthonormal.1 i,
          one_pow]
      simpa [PiLp.single_apply, he, heigen] using hbound
    · intro j _ hj
      simp [hj]
    · simp

/-- Sharp squared error constants on coordinates orthogonal to every unit mode.
Taking square roots gives the norm constants with exponents 2n+1 and 2n+2
after n+1 pairs. -/
theorem sharp_coordinate_rates (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (n : ℕ) :
    let B := transitionMatrix U
    let s := subunitSingularValue B
    0 ≤ s ∧ s < 1 ∧
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ x : EuclideanSpace ℝ ι, Centered B x →
      energy (B *ᵥ ((Bᵀ * B) ^ n *ᵥ (x : ι → ℝ))) ≤ c * energy (x : ι → ℝ)}
      (s ^ (2 * (2 * n + 1))) ∧
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ x : EuclideanSpace ℝ ι, Centered B x →
      energy ((Bᵀ * B) ^ (n + 1) *ᵥ (x : ι → ℝ)) ≤ c * energy (x : ι → ℝ)}
      (s ^ (2 * (2 * (n + 1)))) := by
  dsimp only
  let B := transitionMatrix U
  let s := subunitSingularValue B
  have hs : s = Real.sqrt (subunitSquare B : ℝ) := rfl
  have hsq : s ^ 2 = (subunitSquare B : ℝ) := by rw [hs, Real.sq_sqrt (by positivity)]
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  change 0 ≤ s ∧ s < 1 ∧ _
  refine ⟨hs ▸ Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [hs, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) (subunitSquare_lt_one B)
  · rw [pow_mul s 2, hsq]
    simp_rw [half_return_form, gram_power_form]
    exact ⟨⟨by positivity, fun x hx => centered_spectral_bound B hB x hx _⟩,
      fun c hc => centered_spectral_sharp B (by omega : 0 < 2 * n + 1) c hc.1 hc.2⟩
  · rw [pow_mul s 2, hsq]
    simp_rw [full_return_form, gram_power_form]
    exact ⟨⟨by positivity, fun x hx => centered_spectral_bound B hB x hx _⟩,
      fun c hc => centered_spectral_sharp B (by omega : 0 < 2 * (n + 1)) c hc.1 hc.2⟩

/-- The common projector onto the first-basis columns of the selected support component. -/
def componentProjector (B : Matrix ι ι ℝ) (a : Sum ι ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if i ∈ columns B a then 1 else 0

/-- Component projectors are the same physical projector in both bases. Their trace
pairing with the input gives the numerator of the uniform component readout. -/
theorem component_projector_coordinates (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (a : Sum ι ι) (X : Matrix ι ι ℂ) :
    let B := transitionMatrix U
    unitaryEvolution U (componentProjector B a) =
      Matrix.diagonal (fun j => if j ∈ rows B a then 1 else 0) ∧
    Matrix.trace (componentProjector B a * X) = ∑ i ∈ columns B a, X i i := by
  dsimp only
  let B := transitionMatrix U
  constructor
  · apply shared_diagonal U hU
    intro i j h
    have he : SameComponent B (.inl i) (.inr j) := .rel _ _ h
    exact ite_congr (propext (mem_columns.trans ((component_indicator_eq he).trans mem_rows.symm)))
      (fun _ => rfl) (fun _ => rfl)
  · simp only [componentProjector, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _)]

theorem component_mass_preserved (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) (a : Sum ι ι) :
    (∑ i ∈ columns (transitionMatrix U) a, pairReadout U X i i) =
      ∑ i ∈ columns (transitionMatrix U) a, X i i := by
  let B := transitionMatrix U
  let R := componentProjector B a
  let Q : Matrix ι ι ℂ := Matrix.diagonal fun j => if j ∈ rows B a then 1 else 0
  have hR := (component_projector_coordinates U hU a X).1
  have htrace (D : ι → ℂ) (Y : Matrix ι ι ℂ) :
      Matrix.trace (Matrix.diagonal D * projectiveReadout Y) =
        Matrix.trace (Matrix.diagonal D * Y) := by
    simp [projectiveReadout, Matrix.trace, Matrix.diagonal_mul]
  rw [← (component_projector_coordinates U hU a (pairReadout U X)).2,
    ← (component_projector_coordinates U hU a X).2]
  change Matrix.trace (R * unitaryEvolution (star U)
    (projectiveReadout (unitaryEvolution U (projectiveReadout X)))) = Matrix.trace (R * X)
  have htransport (A Y : Matrix ι ι ℂ) :
      Matrix.trace (A * unitaryEvolution (star U) Y) =
        Matrix.trace (unitaryEvolution U A * Y) := by
    simp only [unitaryEvolution, star_star]
    rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm _ U]
    simp only [mul_assoc]
  rw [htransport, hR]
  change Matrix.trace (Q * projectiveReadout (unitaryEvolution U (projectiveReadout X))) = _
  rw [htrace, ← hR]
  have hback : Matrix.trace (unitaryEvolution U R * unitaryEvolution U (projectiveReadout X)) =
      Matrix.trace (R * projectiveReadout X) := by
    rw [← htransport, evolution_cancel U hU]
  rw [hback]
  exact htrace _ _

/-- Repeated alternating readout preserves every component's total probability mass. -/
theorem component_mass_invariant (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) (a : Sum ι ι) (n : ℕ) :
    (∑ i ∈ columns (transitionMatrix U) a, ((pairReadout U)^[n] X) i i) =
      ∑ i ∈ columns (transitionMatrix U) a, X i i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', component_mass_preserved U hU, ih]

theorem unit_mode_edges (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (i : ι) (hi : returnEigenvalue B i = 1) :
    ∀ k j, 0 < B j k →
      returnBasis B i k = (B *ᵥ (returnBasis B i : ι → ℝ)) j := by
  apply (energy_eq_iff_edges B hB _).mp
  have he := gram_power_basis B i 1
  simp only [pow_one, hi, one_smul] at he
  rw [energy_gram, he]
  simp only [energy, dotProduct, pow_two]

/-- The distinct first-basis label sets of the positive support components. -/
def columnComponents (B : Matrix ι ι ℝ) : Finset (Finset ι) :=
  univ.image fun i => columns B (.inl i)

theorem sum_over_components {K : Type*} [AddCommMonoid K]
    (B : Matrix ι ι ℝ) (f : ι → K) :
    (∑ i, f i) = ∑ a ∈ columnComponents B, ∑ i ∈ a, f i := by
  classical
  let partition := columnComponents B
  have hu : partition.biUnion id = (univ : Finset ι) := by
    ext i
    simp only [mem_univ, iff_true]
    exact mem_biUnion.mpr ⟨columns B (.inl i), mem_image.mpr ⟨i, mem_univ _, rfl⟩,
      mem_columns.mpr (.refl _)⟩
  have hdis : (partition : Set (Finset ι)).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr fun l hlj hlk => hab ?_
    exact columns_eq (.trans _ _ _ (mem_columns.mp hlj) (.symm _ _ (mem_columns.mp hlk)))
  nth_rw 1 [← hu]
  exact sum_biUnion hdis

theorem centered_of_zero_component_sums (B : Matrix ι ι ℝ)
    (hB : B ∈ doublyStochastic ℝ ι) (x : EuclideanSpace ℝ ι)
    (hz : ∀ i, ∑ k ∈ columns B (.inl i), x k = 0) : Centered B x := by
  classical
  intro i hi
  rw [← dot_basis, dotProduct_comm]
  let v : ι → ℝ := returnBasis B i
  let f : Sum ι ι → ℂ := Sum.elim (fun j => (v j : ℂ)) (fun j => ((B *ᵥ v) j : ℂ))
  have hconst (j k : ι) (h : k ∈ columns B (.inl j)) : v j = v k := by
    have hf := component_eq_of_edges B (f := f)
      (fun x y hxy => congrArg Complex.ofReal (unit_mode_edges B hB i hi x y hxy))
      (mem_columns.mp h)
    exact Complex.ofReal_injective hf
  change ∑ j, v j * x j = 0
  rw [sum_over_components B]
  apply sum_eq_zero
  intro a ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha
  change ∑ k ∈ columns B (.inl j), v k * x k = 0
  rw [sum_congr rfl (fun k hk => by rw [← hconst j k hk]), ← mul_sum, hz, mul_zero]

/-- The uniform component readout is Hilbert–Schmidt orthogonal to its residual
when tested against every alternating fixed matrix. -/
theorem component_readout_orthogonal (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X Y : Matrix ι ι ℂ) (hY : pairReadout U Y = Y) :
    Matrix.trace (Yᴴ * (X - componentReadout U X)) = 0 := by
  classical
  let B := transitionMatrix U
  let Z := X - componentReadout U X
  obtain ⟨f, hf, rfl⟩ := (pair_fixed_iff U hU Y).mp hY
  rw [diagonal_conjTranspose]
  change Matrix.trace (Matrix.diagonal (fun i => star (f (.inl i))) * Z) = 0
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [sum_over_components B]
  apply sum_eq_zero
  intro a ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha
  change ∑ k ∈ columns B (.inl j), star (f (.inl k)) * Z k k = 0
  rw [sum_congr rfl (fun k hk => by rw [← hf _ _ (mem_columns.mp hk)]), ← mul_sum]
  have hz : ∑ k ∈ columns B (.inl j), Z k k = 0 := by
    dsimp only [Z]
    simp only [Matrix.sub_apply, sum_sub_distrib]
    rw [((component_readout_unique U hU X _).mp rfl).2 j, sub_self]
  rw [hz, mul_zero]

end D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements
