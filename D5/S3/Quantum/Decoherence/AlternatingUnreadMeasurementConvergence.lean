/- GID: D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp convergence, physical attainers and finite termination for alternating unread measurements. -/

import D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements
import D5.S3.Quantum.Foundation.FiniteStateChannel

/-! Sharp convergence, physical attainers and finite termination for alternating unread measurements. -/

noncomputable section

open Matrix Finset
open scoped BigOperators NNReal

namespace D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurementConvergence

open ProjectedUnistochasticDynamics
open AlternatingUnreadMeasurements

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Hilbert–Schmidt norm for an arbitrary complex matrix. -/
def hsSquare (X : Matrix ι ι ℂ) : ℝ := (Matrix.trace (Xᴴ * X)).re

omit [DecidableEq ι] in
private theorem hs_entries (X : Matrix ι ι ℂ) :
    hsSquare X = ∑ j, ∑ i, Complex.normSq (X i j) := by
  simp [hsSquare, Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
    Complex.normSq_apply, sub_eq_add_neg]

omit [DecidableEq ι] in
private theorem hs_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hsSquare X := by
  rw [hs_entries]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq ι] in
private theorem hs_eq_zero (X : Matrix ι ι ℂ) : hsSquare X = 0 ↔ X = 0 := by
  rw [hs_entries]
  constructor
  · intro h
    ext i j
    have hj := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) =>
      sum_nonneg fun i _ => Complex.normSq_nonneg (X i j))).mp h j (mem_univ _)
    simpa only [Matrix.zero_apply, Complex.normSq_eq_zero] using
      (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) =>
        Complex.normSq_nonneg (X i j))).mp hj i (mem_univ _)
  · rintro rfl
    simp

private theorem hs_evolution (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) : hsSquare (unitaryEvolution U X) = hsSquare X := by
  have hu := Unitary.star_mul_self_of_mem hU
  simp only [hsSquare, unitaryEvolution, ← Matrix.star_eq_conjTranspose, star_mul, star_star]
  congr 1
  calc
    _ = Matrix.trace (U * Xᴴ * (star U * U) * X * star U) := by
      simp only [← Matrix.star_eq_conjTranspose, mul_assoc]
    _ = Matrix.trace (Xᴴ * X) := by
      rw [hu, mul_one, trace_mul_cycle, ← mul_assoc (star U), hu, one_mul]

theorem hs_diagonal (x : ι → ℂ) :
    hsSquare (Matrix.diagonal x) =
      energy (fun i => (x i).re) + energy (fun i => (x i).im) := by
  rw [hs_entries, energy, energy, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single j]
  · simp [Complex.normSq_apply, pow_two]
  · intro i _ hij
    simp [Matrix.diagonal_apply_ne _ hij]
  · simp

theorem diag_energy_le (X : Matrix ι ι ℂ) :
    energy (fun i => (X i i).re) + energy (fun i => (X i i).im) ≤ hsSquare X := by
  rw [← hs_diagonal, hs_entries, hs_entries]
  apply sum_le_sum
  intro j _
  calc
    _ = Complex.normSq (X j j) := by
      rw [sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Matrix.diagonal_apply_ne _ hij]
      · simp
    _ ≤ _ := single_le_sum (fun i _ => Complex.normSq_nonneg (X i j)) (mem_univ j)

theorem overlap_map_pow (B : Matrix ι ι ℝ) (n : ℕ) :
    ((complexOverlap B)ᵀ * complexOverlap B) ^ n = complexOverlap ((Bᵀ * B) ^ n) := by
  let φ := RingHom.mapMatrix (m := ι) Complex.ofRealHom
  change (φ Bᵀ * φ B) ^ n = φ ((Bᵀ * B) ^ n)
  rw [map_pow, map_mul]

private theorem evolution_diagonal_sub (U : Matrix ι ι ℂ) (x y : ι → ℂ) :
    unitaryEvolution U (diagonal x) - unitaryEvolution U (diagonal y) =
      unitaryEvolution U (diagonal (x - y)) := by
  change _ = unitaryEvolution U (diagonal (fun i => x i - y i))
  rw [← diagonal_sub]
  simp only [unitaryEvolution, Matrix.mul_sub, Matrix.sub_mul]

private theorem pair_centered_formula (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) (n : ℕ) :
    let B := complexOverlap (transitionMatrix U)
    (pairReadout U)^[n + 1] X - componentReadout U X =
      unitaryEvolution (star U) (diagonal
        (B *ᵥ ((Bᵀ * B) ^ n *ᵥ Matrix.diag (X - componentReadout U X)))) := by
  dsimp only
  have hfixed := ((component_readout_unique U hU X _).mp rfl).1
  have hf (m : ℕ) : (pairReadout U)^[m] (componentReadout U X) = componentReadout U X := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfixed]
  have hp := pair_readout_power U (componentReadout U X) n
  dsimp only at hp
  rw [hf] at hp
  conv_lhs => rw [pair_readout_power, hp, evolution_diagonal_sub]
  rw [Matrix.diag_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]

theorem residual_centered (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) :
    let B := transitionMatrix U
    let Z := X - componentReadout U X
    Centered B (WithLp.toLp 2 fun i => (Z i i).re) ∧
      Centered B (WithLp.toLp 2 fun i => (Z i i).im) := by
  dsimp only
  have hz (i : ι) : ∑ k ∈ columns (transitionMatrix U) (.inl i),
      (X - componentReadout U X) k k = 0 := by
    simp only [Matrix.sub_apply, sum_sub_distrib]
    rw [((component_readout_unique U hU X _).mp rfl).2 i, sub_self]
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  exact ⟨centered_of_zero_component_sums _ hB _ fun i => by
    simpa only [PiLp.toLp_apply, Complex.re_sum, Complex.zero_re] using congrArg Complex.re (hz i),
    centered_of_zero_component_sums _ hB _ fun i => by
    simpa only [PiLp.toLp_apply, Complex.im_sum, Complex.zero_im] using congrArg Complex.im (hz i)⟩

/-- The sharp coordinate estimate bounds the squared Hilbert–Schmidt error
of arbitrary starting matrices by their squared initial error from the limit. -/
theorem pair_hilbert_schmidt_bound (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) (n : ℕ) :
    hsSquare ((pairReadout U)^[n + 1] X - componentReadout U X) ≤
      subunitSingularValue (transitionMatrix U) ^ (2 * (2 * n + 1)) *
        hsSquare (X - componentReadout U X) := by
  let B := transitionMatrix U
  let Z := X - componentReadout U X
  let c := subunitSingularValue B ^ (2 * (2 * n + 1))
  have hc := (sharp_coordinate_rates U hU n).2.2.1.1
  have hs := residual_centered U hU X
  have hstar : star U ∈ unitaryGroup ι ℂ := Unitary.star_mem hU
  rw [pair_centered_formula U hU, hs_evolution _ hstar, hs_diagonal, overlap_map_pow]
  simp only [mulVec_re, mulVec_im, Matrix.diag_apply]
  calc
    _ ≤ c * energy (fun i => (Z i i).re) + c * energy (fun i => (Z i i).im) :=
      add_le_add (hc.2 _ hs.1) (hc.2 _ hs.2)
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (diag_energy_le Z) hc.1

private theorem gram_indicator (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (a : Sum ι ι) :
    (Bᵀ * B) *ᵥ (fun i => if i ∈ columns B a then 1 else 0) =
      fun i => if i ∈ columns B a then 1 else 0 := by
  have hrow : B *ᵥ (fun i => if i ∈ columns B a then 1 else 0) =
      fun j => if j ∈ rows B a then 1 else 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _)]
    split_ifs with hj
    · exact component_row_sum B a j hj (sum_row_of_mem_doublyStochastic hB j)
        (fun _ _ => nonneg_of_mem_doublyStochastic hB)
    · exact sum_eq_zero fun i hi => within_component B a i j (nonneg_of_mem_doublyStochastic hB) (by simp [hi, hj])
  rw [← Matrix.mulVec_mulVec, hrow]
  funext i
  simp only [Matrix.mulVec, dotProduct, transpose_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _)]
  split_ifs with hi
  · exact component_col_sum B a i hi (sum_col_of_mem_doublyStochastic hB i)
      (fun _ _ => nonneg_of_mem_doublyStochastic hB)
  · exact sum_eq_zero fun j hj => within_component B a i j (nonneg_of_mem_doublyStochastic hB) (by simp [hi, hj])

theorem zero_component_sums_of_centered (B : Matrix ι ι ℝ)
    (hB : B ∈ doublyStochastic ℝ ι) (x : EuclideanSpace ℝ ι) (hx : Centered B x)
    (a : Sum ι ι) : ∑ k ∈ columns B a, x k = 0 := by
  let y : ι → ℝ := fun i => if i ∈ columns B a then 1 else 0
  have hy : (Bᵀ * B) *ᵥ y = y := gram_indicator B hB a
  have hsum : (x : ι → ℝ) ⬝ᵥ y = ∑ k ∈ columns B a, x k := by
    simp only [dotProduct, y, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _)]
  rw [← hsum]
  have hy' := gram_power_split B (WithLp.toLp 2 y) 1
  simp only [pow_one, hy] at hy'
  rw [hy', dotProduct_sum]
  apply sum_eq_zero
  intro i _
  rw [dotProduct_smul, dot_basis]
  by_cases hi : returnEigenvalue B i = 1
  · simp [hx i hi]
  · have he := gram_power_basis B i 1
    simp only [pow_one] at he
    have hsym : y ⬝ᵥ ((Bᵀ * B) *ᵥ (returnBasis B i : ι → ℝ)) =
        (returnBasis B i : ι → ℝ) ⬝ᵥ ((Bᵀ * B) *ᵥ y) := by
      simpa only [transpose_mul, transpose_transpose] using
        (Matrix.dotProduct_transpose_mulVec (Bᵀ * B) y (returnBasis B i : ι → ℝ))
    rw [he, hy, dotProduct_smul, dotProduct_comm _ y, smul_eq_mul] at hsym
    have hd : y ⬝ᵥ (returnBasis B i : ι → ℝ) =
        (returnBasis B).repr (WithLp.toLp 2 y) i := dot_basis B (WithLp.toLp 2 y) i
    rw [hd] at hsym
    have hzero : (returnBasis B).repr (WithLp.toLp 2 y) i = 0 := by
      have hprod : (returnEigenvalue B i - 1) *
          (returnBasis B).repr (WithLp.toLp 2 y) i = 0 := by
        change returnEigenvalue B i * (returnBasis B).repr (WithLp.toLp 2 y) i =
          (returnBasis B).repr (WithLp.toLp 2 y) i at hsym
        rw [sub_mul, one_mul, hsym, sub_self]
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hi)
    simp [hzero]

theorem component_readout_centered_diagonal (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (x : EuclideanSpace ℝ ι)
    (hx : Centered (transitionMatrix U) x) : componentReadout U (diagonalState x) = 0 := by
  let B := transitionMatrix U
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  have hz (i : ι) : ∑ k ∈ columns B (.inl i), x k = 0 :=
    zero_component_sums_of_centered B hB x hx _
  have hc (i : ι) : componentAverage B (fun j => (x j : ℂ)) i = 0 := by
    unfold componentAverage
    rw [← Complex.ofReal_sum, hz, Complex.ofReal_zero, zero_div]
  have he : componentAverage B (fun j => (x j : ℂ)) = 0 := funext hc
  change Matrix.diagonal (componentAverage B (Matrix.diag (Matrix.diagonal
    (fun j => (x j : ℂ))))) = 0
  rw [Matrix.diag_diagonal, he]
  exact diagonal_zero

private theorem real_diagonal_error (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (x : EuclideanSpace ℝ ι)
    (hx : Centered (transitionMatrix U) x) (n : ℕ) :
    hsSquare ((pairReadout U)^[n + 1] (diagonalState x) -
      componentReadout U (diagonalState x)) =
      energy (transitionMatrix U *ᵥ (((transitionMatrix U)ᵀ * transitionMatrix U) ^ n *ᵥ
        (x : ι → ℝ))) := by
  have hstar : star U ∈ unitaryGroup ι ℂ := Unitary.star_mem hU
  rw [component_readout_centered_diagonal U hU x hx, sub_zero, pair_readout_power,
    hs_evolution _ hstar, hs_diagonal, overlap_map_pow]
  simp only [diagonalState, Matrix.diag_diagonal, mulVec_re, mulVec_im, Complex.ofReal_re,
    Complex.ofReal_im]
  have hz : (fun _ : ι => (0 : ℝ)) = 0 := rfl
  rw [hz, mulVec_zero, mulVec_zero]
  simp [energy]

/-- The Hilbert–Schmidt pair bound is sharp even among inputs diagonal in the
first basis. The quotient uses the initial residual from the fixed space. -/
theorem sharp_pair_hilbert_schmidt (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (n : ℕ) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ X : Matrix ι ι ℂ,
      hsSquare ((pairReadout U)^[n + 1] X - componentReadout U X) ≤
        c * hsSquare (X - componentReadout U X)}
      (subunitSingularValue (transitionMatrix U) ^ (2 * (2 * n + 1))) ∧
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ x : ι → ℝ,
      hsSquare ((pairReadout U)^[n + 1] (diagonalState x) -
        componentReadout U (diagonalState x)) ≤
        c * hsSquare (diagonalState x - componentReadout U (diagonalState x))}
      (subunitSingularValue (transitionMatrix U) ^ (2 * (2 * n + 1))) := by
  have hc := (sharp_coordinate_rates U hU n).2.2.1
  have hlower (c : ℝ) (hn : 0 ≤ c)
      (h : ∀ x : ι → ℝ, hsSquare ((pairReadout U)^[n + 1] (diagonalState x) -
        componentReadout U (diagonalState x)) ≤
        c * hsSquare (diagonalState x - componentReadout U (diagonalState x))) :
      subunitSingularValue (transitionMatrix U) ^ (2 * (2 * n + 1)) ≤ c := by
    apply hc.2
    refine ⟨hn, fun x hx => ?_⟩
    have he := h x
    rw [real_diagonal_error U hU x hx, component_readout_centered_diagonal U hU x hx,
      sub_zero, diagonalState, hs_diagonal] at he
    simpa [energy] using he
  exact ⟨⟨⟨hc.1.1, fun X => pair_hilbert_schmidt_bound U hU X n⟩,
      fun c h => hlower c h.1 (fun x => h.2 (diagonalState x))⟩,
    ⟨⟨hc.1.1, fun x => pair_hilbert_schmidt_bound U hU (diagonalState x) n⟩,
      fun c h => hlower c h.1 h.2⟩⟩

/-- Every input reaches its component limit after a common positive number of
pairs exactly when the centered singular value is zero. One pair then suffices. -/
theorem finite_pairs_iff (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    ((∃ n : ℕ, ∀ X : Matrix ι ι ℂ, (pairReadout U)^[n + 1] X = componentReadout U X) ↔
      subunitSingularValue (transitionMatrix U) = 0) ∧
    ((∀ X : Matrix ι ι ℂ, pairReadout U X = componentReadout U X) ↔
      subunitSingularValue (transitionMatrix U) = 0) := by
  have hforward : (∃ n : ℕ, ∀ X : Matrix ι ι ℂ,
      (pairReadout U)^[n + 1] X = componentReadout U X) →
        subunitSingularValue (transitionMatrix U) = 0 := by
    rintro ⟨n, h⟩
    have hle : subunitSingularValue (transitionMatrix U) ^ (2 * (2 * n + 1)) ≤ 0 :=
      (sharp_pair_hilbert_schmidt U hU n).1.2 (show (0 : ℝ) ∈ _ from
        ⟨le_rfl, fun X => by simp [h X, (hs_eq_zero _).mpr rfl]⟩)
    exact (pow_eq_zero_iff (by omega : 2 * (2 * n + 1) ≠ 0)).mp
      (le_antisymm hle (by unfold subunitSingularValue; positivity))
  have hback : subunitSingularValue (transitionMatrix U) = 0 →
      ∀ X : Matrix ι ι ℂ, pairReadout U X = componentReadout U X := by
    intro hs X
    apply sub_eq_zero.mp
    apply (hs_eq_zero _).mp
    apply le_antisymm _ (hs_nonneg _)
    simpa [hs, Function.iterate_one] using pair_hilbert_schmidt_bound U hU X 0
  exact ⟨⟨hforward, fun h => ⟨0, by simpa using hback h⟩⟩,
    ⟨fun h => hforward ⟨0, by simpa using h⟩, hback⟩⟩

/-- The overlap is uniform on each full component block and zero across blocks. -/
def FlatComponents (B : Matrix ι ι ℝ) : Prop :=
  ∀ i j, B j i =
    if i ∈ columns B (.inr j) then ((columns B (.inr j)).card : ℝ)⁻¹ else 0

private theorem transport_component_average (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    unitaryEvolution U (componentReadout U X) =
      Matrix.diagonal (fun j =>
        (∑ i ∈ columns (transitionMatrix U) (.inr j), X i i) /
          ((columns (transitionMatrix U) (.inr j)).card : ℂ)) := by
  apply shared_diagonal U hU
  intro i j hij
  have he : SameComponent (transitionMatrix U) (.inl i) (.inr j) := .rel _ _ hij
  unfold componentAverage
  rw [columns_eq he]
  rfl

private theorem flat_iff_one_pair (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    FlatComponents (transitionMatrix U) ↔
      ∀ X : Matrix ι ι ℂ, pairReadout U X = componentReadout U X := by
  let B := transitionMatrix U
  have hstar : star U ∈ unitaryGroup ι ℂ := Unitary.star_mem hU
  have hcancel (X : Matrix ι ι ℂ) : unitaryEvolution U (unitaryEvolution (star U) X) = X := by
    simpa only [star_star] using evolution_cancel (star U) hstar X
  have he (X : Matrix ι ι ℂ) :
      unitaryEvolution U (pairReadout U X) =
        Matrix.diagonal (complexOverlap B *ᵥ Matrix.diag X) := by
    simp only [pairReadout, secondReadout, hcancel, projectiveReadout, diagonal_overlap, B]
  constructor
  · intro hflat X
    change ∀ i j, B j i = _ at hflat
    have hh : unitaryEvolution U (pairReadout U X) =
        unitaryEvolution U (componentReadout U X) := by
      rw [he, transport_component_average U hU]
      apply congrArg Matrix.diagonal
      funext j
      change (∑ i, (B j i : ℂ) * X i i) = _
      simp_rw [hflat, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_zero, ite_mul, zero_mul]
      rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _), ← mul_sum, div_eq_mul_inv,
        mul_comm]
    exact (evolution_cancel U hU _).symm.trans
      ((congrArg (unitaryEvolution (star U)) hh).trans (evolution_cancel U hU _))
  · intro hh i j
    change B j i = if i ∈ columns B (.inr j) then ((columns B (.inr j)).card : ℝ)⁻¹ else 0
    let X : Matrix ι ι ℂ := Matrix.diagonal (Pi.single i (1 : ℂ))
    have hd := congrArg (fun Y : Matrix ι ι ℂ => Y j j)
      ((he X).symm.trans ((congrArg (unitaryEvolution U) (hh X)).trans
        (transport_component_average U hU X)))
    simp only [Matrix.diagonal_apply_eq, X, Matrix.diag_diagonal, Matrix.mulVec_single_one,
      Matrix.col_apply, complexOverlap, Matrix.map_apply] at hd
    have hs : (∑ k ∈ columns B (.inr j), Pi.single i (1 : ℂ) k) =
        if i ∈ columns B (.inr j) then 1 else 0 := by
      classical
      by_cases hi : i ∈ columns B (.inr j)
      · rw [ite_eq_left hi, sum_eq_single_of_mem i hi]
        · simp
        · intro k _ hk
          simp [hk]
      · rw [ite_eq_right hi]
        exact sum_eq_zero fun k hk => by
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          simp [hki]
    change (B j i : ℂ) = (∑ k ∈ columns B (.inr j), Pi.single i (1 : ℂ) k) /
      ((columns B (.inr j)).card : ℂ) at hd
    rw [hs] at hd
    by_cases hi : i ∈ columns B (.inr j)
    · rw [ite_eq_left hi, one_div] at hd
      rw [ite_eq_left hi]
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hd
    · rw [ite_eq_right hi, zero_div] at hd
      rw [ite_eq_right hi]
      exact_mod_cast hd

/-- Finite convergence on all operators, one-pair convergence, and a flat
overlap on every support component are equivalent. -/
theorem finite_pairs_iff_flat (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    ((∃ n : ℕ, ∀ X : Matrix ι ι ℂ, (pairReadout U)^[n + 1] X = componentReadout U X) ↔
      FlatComponents (transitionMatrix U)) ∧
    ((∀ X : Matrix ι ι ℂ, pairReadout U X = componentReadout U X) ↔
      FlatComponents (transitionMatrix U)) :=
  ⟨(finite_pairs_iff U hU).1.trans
      ((finite_pairs_iff U hU).2.symm.trans (flat_iff_one_pair U hU).symm),
    (flat_iff_one_pair U hU).symm⟩

open scoped Matrix.Norms.Frobenius in
private theorem hs_norm (X : Matrix ι ι ℂ) : hsSquare X = ‖X‖ ^ 2 := by
  rw [hs_entries, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Complex.normSq_eq_norm_sq]
  rw [sum_comm]
  exact (Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).symm

open scoped Matrix.Norms.Frobenius in
/-- The alternating pair orbit converges in the Hilbert–Schmidt norm to the
uniform component readout. -/
theorem tendsto_pair_readout (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) :
    Filter.Tendsto (fun n : ℕ => (pairReadout U)^[n] X) Filter.atTop
      (nhds (componentReadout U X)) := by
  let s := subunitSingularValue (transitionMatrix U)
  let Y := componentReadout U X
  have hs := sharp_coordinate_rates U hU 0
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hs.1 hs.2.1
  have hshift : Filter.Tendsto (fun n : ℕ => (pairReadout U)^[n + 1] X) Filter.atTop (nhds Y) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hrate : Filter.Tendsto (fun n : ℕ => s ^ (2 * (2 * n + 1)) * hsSquare (X - Y))
        Filter.atTop (nhds 0) := by
      have he : Filter.Tendsto (fun n : ℕ => 2 * (2 * n + 1)) Filter.atTop Filter.atTop := by
        apply Filter.tendsto_atTop.mpr
        intro b
        filter_upwards [Filter.eventually_ge_atTop b] with n hn
        omega
      simpa only [Function.comp_apply, zero_mul] using (ht.comp he).mul_const (hsSquare (X - Y))
    have he := squeeze_zero (fun n => hs_nonneg _) (pair_hilbert_schmidt_bound U hU X) hrate
    have hroot := he.sqrt
    simpa only [hs_norm, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero]
      using hroot
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

omit [Fintype ι] in
private theorem readout_idempotent (X : Matrix ι ι ℂ) :
    projectiveReadout (projectiveReadout X) = projectiveReadout X := by
  simp [projectiveReadout]

private theorem second_idempotent (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) : secondReadout U (secondReadout U X) = secondReadout U X := by
  have hstar : star U ∈ unitaryGroup ι ℂ := Unitary.star_mem hU
  have hc (Y : Matrix ι ι ℂ) :
      unitaryEvolution U (unitaryEvolution (star U) Y) = Y := by
    simpa only [star_star] using evolution_cancel (star U) hstar Y
  simp only [secondReadout, hc, readout_idempotent]

private theorem trace_readout_swap (X Y : Matrix ι ι ℂ) :
    Matrix.trace (X * projectiveReadout Y) = Matrix.trace (projectiveReadout X * Y) := by
  simp [Matrix.trace, projectiveReadout, Matrix.mul_diagonal, Matrix.diagonal_mul]

omit [DecidableEq ι] in
private theorem trace_evolution_swap (U X Y : Matrix ι ι ℂ) :
    Matrix.trace (X * unitaryEvolution (star U) Y) =
      Matrix.trace (unitaryEvolution U X * Y) := by
  simp only [unitaryEvolution, star_star]
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm _ U]
  simp only [mul_assoc]

private theorem trace_second_swap (U X Y : Matrix ι ι ℂ) :
    Matrix.trace (X * secondReadout U Y) = Matrix.trace (secondReadout U X * Y) := by
  unfold secondReadout
  rw [trace_evolution_swap, trace_readout_swap]
  simpa only [star_star] using
    (trace_evolution_swap (star U) (projectiveReadout (unitaryEvolution U X)) Y)

/-- The pinchings commute exactly when the positive overlap is flat on its support components. -/
theorem pinchings_commute_iff_flat (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    Function.Commute (projectiveReadout : Matrix ι ι ℂ → _) (secondReadout U) ↔
      FlatComponents (transitionMatrix U) := by
  constructor
  · intro hc
    apply (flat_iff_one_pair U hU).mpr
    intro X
    apply (component_readout_unique U hU X _).mpr
    refine ⟨?_, fun i => component_mass_preserved U hU X (.inl i)⟩
    change secondReadout U (projectiveReadout (secondReadout U (projectiveReadout X))) = _
    rw [hc, second_idempotent U hU, readout_idempotent]
    rfl
  · intro hflat X
    have hl := (flat_iff_one_pair U hU).mp hflat
    let Z := projectiveReadout (secondReadout U X) - pairReadout U X
    have hpair (Y : Matrix ι ι ℂ) : pairReadout U (componentReadout U Y) = componentReadout U Y :=
      ((component_readout_unique U hU Y _).mp rfl).1
    have hcomm (Y : Matrix ι ι ℂ) :
        Matrix.trace (Y * projectiveReadout (secondReadout U X)) =
          Matrix.trace (Y * pairReadout U X) := by
      rw [trace_readout_swap, trace_second_swap]
      change Matrix.trace (pairReadout U Y * X) = _
      rw [Matrix.trace_mul_comm Y, hl X, hl Y]
      unfold componentReadout
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
      -- Pairing with a component-constant diagonal depends only on component mass.
      have hr (A B : Matrix ι ι ℂ) :
          Matrix.trace (componentReadout U A * (B - componentReadout U B)) = 0 := by
        let D := componentReadout U A
        have hD : pairReadout U Dᴴ = Dᴴ := by
          obtain ⟨f, hf, hd⟩ := (pair_fixed_iff U hU D).mp (hpair A)
          exact (pair_fixed_iff U hU _).mpr ⟨fun a => star (f a),
            fun a b hab => congrArg star (hf a b hab), by rw [hd, diagonal_conjTranspose]; rfl⟩
        simpa only [conjTranspose_conjTranspose] using
          component_readout_orthogonal U hU B Dᴴ hD
      have hAX := hr Y X
      have hAY := hr X Y
      rw [mul_sub, trace_sub, sub_eq_zero] at hAX hAY
      have h := hAX.trans ((Matrix.trace_mul_comm _ _).trans hAY.symm)
      simpa only [componentReadout, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul] using h
    have hz : hsSquare Z = 0 := by
      simp only [hsSquare, Z, mul_sub, trace_sub, hcomm, sub_self, Complex.zero_re]
    exact sub_eq_zero.mp ((hs_eq_zero Z).mp hz)

private theorem centered_trace_zero (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (x : EuclideanSpace ℝ ι) (hx : Centered B x) : ∑ i, x i = 0 := by
  classical
  rw [sum_over_components B]
  apply sum_eq_zero
  intro a ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha
  exact zero_component_sums_of_centered B hB x hx (.inl j)

private theorem eigenpair_error (B : Matrix ι ι ℝ) (i : ι) (n : ℕ) :
    energy (B *ᵥ ((Bᵀ * B) ^ n *ᵥ (returnBasis B i : ι → ℝ))) =
      returnEigenvalue B i ^ (2 * n + 1) := by
  rw [half_return_form, gram_power_form, OrthonormalBasis.repr_self, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

open scoped ComplexOrder MatrixOrder in
/-- A positive definite trace-one state attains the sharp ratio whenever the
subunit singular value is positive. The initial residual has positive norm. -/
theorem positive_density_attains (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (hs : 0 < subunitSingularValue (transitionMatrix U)) :
    ∃ ρ : D5.S3.Quantum.Foundation.FiniteStateChannel.DensityState ι,
      let X : Matrix ι ι ℂ := CStarMatrix.ofMatrix.symm ρ.1
      X.PosDef ∧ projectiveReadout X = X ∧ 0 < hsSquare (X - componentReadout U X) ∧
      ∀ n : ℕ, hsSquare ((pairReadout U)^[n + 1] X - componentReadout U X) =
        subunitSingularValue (transitionMatrix U) ^ (2 * (2 * n + 1)) *
          hsSquare (X - componentReadout U X) := by
  classical
  let B := transitionMatrix U
  let s := subunitSingularValue B
  have hsq : s ^ 2 = (subunitSquare B : ℝ) := Real.sq_sqrt (by positivity)
  have hpos : 0 < subunitSquare B := by
    have h : 0 < s ^ 2 := pow_pos hs _
    exact_mod_cast hsq ▸ h
  obtain ⟨i, hi, heigen⟩ := subunitSquare_attained B hpos
  letI : Nonempty ι := ⟨i⟩
  let x := returnBasis B i
  have hx : Centered B x := centered_basis B i hi
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Fintype.card_pos (α := ι)
  let M : ℝ := 1 + ∑ j, |x j|
  have hM : 0 < M := by dsimp [M]; positivity
  let ε : ℝ := (2 * d * M)⁻¹
  have he : 0 < ε := by dsimp [ε]; positivity
  let v := ε • x
  let p : ι → ℝ := fun j => d⁻¹ + v j
  let X := diagonalState p
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  have hv : Centered B v := by
    intro j hj
    change (returnBasis B).repr (ε • x) j = 0
    rw [map_smul]
    change ε * (returnBasis B).repr x j = 0
    rw [hx j hj, mul_zero]
  have hpositive (j : ι) : 0 < p j := by
    have hb : |x j| ≤ M := by
      have h := single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg (x k)) (mem_univ j)
      dsimp [M]
      linarith
    have hme : ε * M = (2 * d)⁻¹ := by
      dsimp only [ε]
      field_simp [hM.ne', hd.ne']
    have hl : -M ≤ x j := (abs_le.mp hb).1
    have hm := mul_le_mul_of_nonneg_left hl he.le
    have hhalf : (2 * d)⁻¹ = d⁻¹ / 2 := by field_simp [hd.ne']
    change 0 < d⁻¹ + ε * x j
    have hd' : 0 < d⁻¹ := inv_pos.mpr hd
    rw [mul_neg, hme, hhalf] at hm
    linarith
  have hX : X.PosDef := by
    apply Matrix.PosDef.diagonal
    intro j
    exact RCLike.ofReal_pos.mpr (hpositive j)
  have ht : Matrix.trace X = 1 := by
    have hz := centered_trace_zero B hB v hv
    rw [show X = diagonal (fun i => (p i : ℂ)) from rfl, Matrix.trace_diagonal]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_one]
    congr 1
    simp only [p, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hz, add_zero]
    exact mul_inv_cancel₀ hd.ne'
  let ρ : D5.S3.Quantum.Foundation.FiniteStateChannel.DensityState ι :=
    ⟨CStarMatrix.ofMatrix X, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hX.posSemidef.nonneg, ht⟩
  have hread : componentReadout U X = diagonalState (fun _ => d⁻¹) := by
    apply congrArg Matrix.diagonal
    funext j
    change componentAverage B (Matrix.diag X) j = ((d⁻¹ : ℝ) : ℂ)
    rw [show X = diagonal (fun i => (p i : ℂ)) from rfl, Matrix.diag_diagonal]
    unfold componentAverage
    have hz := zero_component_sums_of_centered B hB v hv (.inl j)
    simp only [p, Complex.ofReal_add, sum_add_distrib, ← Complex.ofReal_sum, hz,
      Complex.ofReal_zero, sum_const, nsmul_eq_mul, add_zero]
    have hcard : ((columns B (.inl j)).card : ℂ) ≠ 0 := by
      exact_mod_cast (component_card_pos B j).ne'
    rw [mul_comm, mul_div_cancel_right₀ _ hcard]
  have hres : X - componentReadout U X = diagonalState v := by
    rw [hread]
    change diagonal (fun j => (p j : ℂ)) - diagonal (fun _ => ((d⁻¹ : ℝ) : ℂ)) =
      diagonal (fun j => (v j : ℂ))
    rw [diagonal_sub]
    apply congrArg Matrix.diagonal
    funext j
    simp [p]
  have hvenergy : energy (v : ι → ℝ) = ε ^ 2 := by
    have hnorm := (returnBasis B).orthonormal.1 i
    rw [energy, ← EuclideanSpace.real_norm_sq_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos he]
    change (ε * ‖returnBasis B i‖) ^ 2 = _
    rw [hnorm, mul_one]
  have hresnorm : hsSquare (X - componentReadout U X) = ε ^ 2 := by
    rw [hres, diagonalState, hs_diagonal]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have hzero : energy (fun _ : ι => 0) = 0 := by simp [energy]
    rw [hzero, add_zero, hvenergy]
  refine ⟨ρ, hX, ?_, ?_, ?_⟩
  · change projectiveReadout X = X
    simp [X, diagonalState, projectiveReadout]
  · change 0 < hsSquare (X - componentReadout U X)
    rw [hresnorm]
    positivity
  · intro n
    change hsSquare ((pairReadout U)^[n + 1] X - componentReadout U X) =
      s ^ (2 * (2 * n + 1)) * hsSquare (X - componentReadout U X)
    have hstar : star U ∈ unitaryGroup ι ℂ := Unitary.star_mem hU
    rw [hresnorm, pair_centered_formula U hU, hres, hs_evolution _ hstar, hs_diagonal,
      overlap_map_pow]
    simp only [diagonalState, Matrix.diag_diagonal, mulVec_re, mulVec_im, Complex.ofReal_re,
      Complex.ofReal_im]
    have hzero : (fun _ : ι => (0 : ℝ)) = 0 := rfl
    rw [hzero, mulVec_zero, mulVec_zero, show energy (0 : ι → ℝ) = 0 by simp [energy],
      add_zero]
    change energy (B *ᵥ ((Bᵀ * B) ^ n *ᵥ (ε • (x : ι → ℝ)))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hscale (y : ι → ℝ) : energy (ε • y) = ε ^ 2 * energy y := by
      simp only [energy, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
    rw [hscale, eigenpair_error B i n, heigen, pow_mul s 2, hsq, mul_comm]

open scoped ComplexOrder MatrixOrder in
/-- The same flatness criterion applies when the convergence time is allowed to
depend on the initial density state. -/
theorem finite_density_pairs_iff_flat (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) :
    (∀ ρ : D5.S3.Quantum.Foundation.FiniteStateChannel.DensityState ι,
      ∃ n : ℕ, (pairReadout U)^[n + 1] (CStarMatrix.ofMatrix.symm ρ.1) =
        componentReadout U (CStarMatrix.ofMatrix.symm ρ.1)) ↔
      FlatComponents (transitionMatrix U) := by
  constructor
  · intro h
    apply (finite_pairs_iff_flat U hU).2.mp
    apply (finite_pairs_iff U hU).2.mpr
    have hs := (sharp_coordinate_rates U hU 0).1
    rcases hs.eq_or_lt with hs | hs
    · exact hs.symm
    · obtain ⟨ρ, _, _, hres, hrate⟩ := positive_density_attains U hU hs
      obtain ⟨n, hn⟩ := h ρ
      have he := hrate n
      rw [hn, sub_self, (hs_eq_zero _).mpr rfl] at he
      exact (ne_of_gt (mul_pos (pow_pos hs _) hres) he.symm).elim
  · intro hf ρ
    exact ⟨0, by simpa using (finite_pairs_iff_flat U hU).2.mpr hf (CStarMatrix.ofMatrix.symm ρ.1)⟩

open scoped Classical in
/-- At time zero the sharp relative constant is one for any input domain
containing a nonfixed matrix, and zero for a domain of fixed matrices. -/
theorem time_zero_rate (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (S : Set (Matrix ι ι ℂ)) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ X ∈ S,
      hsSquare ((pairReadout U)^[0] X - componentReadout U X) ≤
        c * hsSquare (X - componentReadout U X)}
      (if ∃ X ∈ S, pairReadout U X ≠ X then 1 else 0) := by
  classical
  split_ifs with h
  · obtain ⟨X, hm, hX⟩ := h
    have hpos : 0 < hsSquare (X - componentReadout U X) := by
      refine (hs_nonneg _).lt_of_ne fun he => hX ?_
      have heq := sub_eq_zero.mp ((hs_eq_zero _).mp he.symm)
      exact ((component_readout_unique U hU X X).mp heq).1
    refine ⟨⟨zero_le_one, fun Y _ => by simp⟩, fun c hc => ?_⟩
    have hb := hc.2 X hm
    simpa using (le_of_mul_le_mul_right (by simpa using hb) hpos :
      1 ≤ c)
  · refine ⟨⟨le_rfl, fun X hX => ?_⟩, fun c hc => hc.1⟩
    have hf : pairReadout U X = X := by
      by_contra hn
      exact h ⟨X, hX, hn⟩
    have he := (component_readout_unique U hU X X).mpr ⟨hf, fun _ => rfl⟩
    simp [show X - componentReadout U X = 0 from sub_eq_zero.mpr he, (hs_eq_zero _).mpr rfl]

private theorem hs_pythagorean (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) :
    hsSquare X = hsSquare (componentReadout U X) + hsSquare (X - componentReadout U X) := by
  let Y := componentReadout U X
  let Z := X - Y
  have hfix : pairReadout U Y = Y := ((component_readout_unique U hU X Y).mp rfl).1
  have hz : Matrix.trace (Yᴴ * Z) = 0 := component_readout_orthogonal U hU X Y hfix
  have hz' : Matrix.trace (Zᴴ * Y) = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose Y, ← Matrix.conjTranspose_mul,
      Matrix.trace_conjTranspose, hz, star_zero]
  have hsplit : X = Y + Z := by dsimp [Z]; abel
  conv_lhs => rw [hsplit]
  simp only [hsSquare, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    hz, hz', add_zero, zero_add, Complex.add_re]
  rfl

/-- The induced squared Hilbert–Schmidt norm of the error map uses the norm
of the entire input as denominator. Centered real diagonal modes attain it. -/
theorem sharp_induced_hilbert_schmidt (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (n : ℕ) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ X : Matrix ι ι ℂ,
      hsSquare ((pairReadout U)^[n + 1] X - componentReadout U X) ≤ c * hsSquare X}
      (subunitSingularValue (transitionMatrix U) ^ (2 * (2 * n + 1))) := by
  have hc := (sharp_coordinate_rates U hU n).2.2.1
  refine ⟨⟨hc.1.1, fun X => ?_⟩, fun c h => ?_⟩
  · refine (pair_hilbert_schmidt_bound U hU X n).trans
      (mul_le_mul_of_nonneg_left ?_ hc.1.1)
    rw [hs_pythagorean U hU X]
    linarith [hs_nonneg (componentReadout U X)]
  · apply hc.2
    refine ⟨h.1, fun x hx => ?_⟩
    have he := h.2 (diagonalState x)
    rw [real_diagonal_error U hU x hx, diagonalState, hs_diagonal] at he
    simpa [energy] using he

end D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurementConvergence
