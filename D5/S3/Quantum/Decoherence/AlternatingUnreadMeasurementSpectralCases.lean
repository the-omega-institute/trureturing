/- GID: D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unit-mode counts, overlap rank and special cases of the alternating measurement return. -/

import D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurementConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Unit-mode counts, overlap rank and special cases of the alternating measurement return. -/

noncomputable section

open Matrix Finset
open scoped BigOperators NNReal

namespace D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurementSpectralCases

open ProjectedUnistochasticDynamics
open AlternatingUnreadMeasurements AlternatingUnreadMeasurementConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def averageMatrix (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j ∈ columns B (.inl i) then ((columns B (.inl i)).card : ℝ)⁻¹ else 0

private theorem averageMatrix_mulVec (B : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (averageMatrix B *ᵥ x) i =
      (∑ j ∈ columns B (.inl i), x j) / ((columns B (.inl i)).card : ℝ) := by
  simp only [averageMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _), ← mul_sum, div_eq_mul_inv,
    mul_comm]

private theorem averageMatrix_eigenmode (B : Matrix ι ι ℝ)
    (hB : B ∈ doublyStochastic ℝ ι) (i : ι) :
    averageMatrix B *ᵥ (returnBasis B i : ι → ℝ) =
      (if returnEigenvalue B i = 1 then 1 else 0 : ℝ) • (returnBasis B i : ι → ℝ) := by
  funext j
  rw [averageMatrix_mulVec, Pi.smul_apply]
  split_ifs with hi
  · rw [one_smul]
    let v : ι → ℝ := returnBasis B i
    let f : Sum ι ι → ℂ := Sum.elim (fun k => (v k : ℂ)) (fun k => ((B *ᵥ v) k : ℂ))
    have hconst (k : ι) (hk : k ∈ columns B (.inl j)) : v k = v j := by
      have hf := component_eq_of_edges B (f := f)
        (fun x y hxy => congrArg Complex.ofReal (unit_mode_edges B hB i hi x y hxy))
        (mem_columns.mp hk)
      exact Complex.ofReal_injective hf.symm
    change (∑ k ∈ columns B (.inl j), v k) / _ = v j
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀]
    exact_mod_cast (component_card_pos B j).ne'
  · rw [zero_smul, zero_component_sums_of_centered B hB _
      (centered_basis B i (lt_of_le_of_ne (return_eigenvalue_le_one B hB i) hi)), zero_div]

private theorem trace_averageMatrix (B : Matrix ι ι ℝ) :
    Matrix.trace (averageMatrix B) = (columnComponents B).card := by
  have hd (i : ι) : averageMatrix B i i = ((columns B (.inl i)).card : ℝ)⁻¹ := by
    simp [averageMatrix, mem_columns.mpr (Relation.EqvGen.refl (Sum.inl i) :
      SameComponent B (.inl i) (.inl i))]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hd]
  rw [sum_over_components B]
  rw [← nsmul_one (columnComponents B).card, ← sum_const]
  apply sum_congr rfl
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  rw [sum_congr rfl (fun j hj => by rw [← columns_eq (mem_columns.mp hj)]),
    sum_const, nsmul_eq_mul, mul_inv_cancel₀]
  exact_mod_cast (component_card_pos B i).ne'

open scoped Classical in
/-- The multiplicity of the unit singular value equals the number of support
components. Each component is represented by its nonempty set of columns. -/
theorem unit_singular_multiplicity (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    let B := transitionMatrix U
    (univ.filter fun i => returnEigenvalue B i = 1).card = (columnComponents B).card := by
  classical
  dsimp only
  let B := transitionMatrix U
  let V : Matrix ι ι ℝ := (gram_pos B).isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i => if returnEigenvalue B i = 1 then 1 else 0
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  have hV : V ∈ unitaryGroup ι ℝ := (gram_pos B).isHermitian.eigenvectorUnitary.property
  have hPV : averageMatrix B * V = V * D := by
    ext j i
    rw [show (V * D) j i = V j i * (if returnEigenvalue B i = 1 then 1 else 0) from
      Matrix.mul_diagonal _ _ _ _]
    have hentry (k l : ι) : V k l = returnBasis B l k :=
      (gram_pos B).isHermitian.eigenvectorUnitary_apply k l
    rw [Matrix.mul_apply]
    simp only [hentry]
    have h := congrFun (averageMatrix_eigenmode B hB i) j
    rw [mul_comm]
    exact h
  have hP : averageMatrix B = V * D * star V := by
    rw [← hPV, mul_assoc, Unitary.mul_star_self_of_mem hV, mul_one]
  have hTD : Matrix.trace D = ((univ.filter fun i => returnEigenvalue B i = 1).card : ℝ) := by
    dsimp only [D]
    rw [Matrix.trace_diagonal, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h := trace_averageMatrix B
  rw [hP, trace_mul_cycle, Unitary.star_mul_self_of_mem hV,
    one_mul, hTD] at h
  exact_mod_cast h

open scoped Classical in
/-- Flat overlaps have rank equal to the number of positive support components,
and this rank condition forces flatness. -/
theorem rank_iff_flat (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    let B := transitionMatrix U
    B.rank = (columnComponents B).card ↔ FlatComponents B := by
  classical
  dsimp only
  let B := transitionMatrix U
  have hB := (projected_dynamics_is_unistochastic U (0 : ι → ℝ) hU).2.2.1
  have hr : B.rank = (univ.filter fun i => returnEigenvalue B i ≠ 0).card := by
    rw [← Matrix.rank_conjTranspose_mul_self B, Matrix.conjTranspose_eq_transpose_of_trivial,
      (gram_pos B).isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    rfl
  change B.rank = (columnComponents B).card ↔ _
  rw [hr, ← unit_singular_multiplicity U hU, ← (finite_pairs_iff_flat U hU).2,
    (finite_pairs_iff U hU).2]
  have hsubset : (univ.filter fun i => returnEigenvalue B i = 1) ⊆
      univ.filter fun i => returnEigenvalue B i ≠ 0 := by
    intro i hi
    simp [(mem_filter.mp hi).2]
  constructor
  · intro h
    have heq := eq_of_subset_of_card_le hsubset (le_of_eq h)
    have hz : subunitSquare B = 0 := by
      apply le_antisymm _ bot_le
      apply Finset.sup_le
      intro i hi
      have hlt := (mem_filter.mp hi).2
      have hzero : returnEigenvalue B i = 0 := by
        by_contra hn
        have hh : i ∈ univ.filter (fun i => returnEigenvalue B i ≠ 0) := by simp [hn]
        rw [← heq] at hh
        exact (ne_of_lt hlt) (mem_filter.mp hh).2
      exact le_of_eq (Subtype.ext hzero)
    change Real.sqrt (subunitSquare B : ℝ) = 0
    rw [hz, NNReal.coe_zero, Real.sqrt_zero]
  · intro hs
    have hz : (subunitSquare B : ℝ) = 0 := by
      change Real.sqrt (subunitSquare B : ℝ) = 0 at hs
      rw [← Real.sq_sqrt (show 0 ≤ (subunitSquare B : ℝ) from by positivity), hs, zero_pow two_ne_zero]
    apply congrArg Finset.card
    refine Subset.antisymm (fun i hi => ?_) hsubset
    have hi' := (mem_filter.mp hi).2
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (return_eigenvalue_le_one B hB i).lt_or_eq with hlt | heq
    · have hb : (⟨returnEigenvalue B i, (gram_pos B).eigenvalues_nonneg i⟩ : ℝ≥0) ≤
          subunitSquare B := Finset.le_sup (f := fun j =>
            (⟨returnEigenvalue B j, (gram_pos B).eigenvalues_nonneg j⟩ : ℝ≥0))
            (mem_filter.mpr ⟨mem_univ i, hlt⟩)
      have hb' : returnEigenvalue B i ≤ (subunitSquare B : ℝ) := hb
      rw [hz] at hb'
      exact (hi' (le_antisymm hb' ((gram_pos B).eigenvalues_nonneg i))).elim
    · exact heq

/-- First-basis return readout has the sharp squared constant with two powers of the
subunit singular value per return in the unsquared norm. -/
theorem sharp_first_basis_return (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (n : ℕ) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ X : Matrix ι ι ℂ,
      hsSquare (projectiveReadout ((pairReadout U)^[n + 1] X) - componentReadout U X) ≤
        c * hsSquare (X - componentReadout U X)}
      (subunitSingularValue (transitionMatrix U) ^ (2 * (2 * (n + 1)))) := by
  let B := transitionMatrix U
  let A := (Bᵀ * B) ^ (n + 1)
  let c := subunitSingularValue B ^ (2 * (2 * (n + 1)))
  have hc := (sharp_coordinate_rates U hU n).2.2.2
  have hf (X : Matrix ι ι ℂ) :
      projectiveReadout ((pairReadout U)^[n + 1] X) - componentReadout U X =
        diagonal (complexOverlap A *ᵥ (Matrix.diag (X - componentReadout U X))) := by
    have hp (m : ℕ) : (pairReadout U)^[m] (componentReadout U X) = componentReadout U X := by
      have hf := ((component_readout_unique U hU X _).mp rfl).1
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hf]
    have hY := first_basis_return U (componentReadout U X) (n + 1)
    dsimp only at hY
    rw [hp, overlap_map_pow] at hY
    have hproj : projectiveReadout (componentReadout U X) = componentReadout U X := by
      simp [componentReadout, projectiveReadout]
    conv_lhs => rw [← hproj]
    change diagonal (diag ((pairReadout U)^[n + 1] X)) -
      diagonal (diag (componentReadout U X)) = _
    have hX := first_basis_return U X (n + 1)
    dsimp only at hX
    rw [overlap_map_pow] at hX
    rw [diagonal_sub, diag_sub, hX]
    congr 1
    rw [mulVec_sub, ← hY]
    rfl
  refine ⟨⟨hc.1.1, fun X => ?_⟩, fun k hk => ?_⟩
  · let Z := X - componentReadout U X
    have hs := residual_centered U hU X
    rw [hf, hs_diagonal]
    simp only [mulVec_re, mulVec_im, Matrix.diag_apply]
    calc
      _ ≤ c * energy (fun i => (Z i i).re) + c * energy (fun i => (Z i i).im) :=
        add_le_add (hc.1.2 _ hs.1) (hc.1.2 _ hs.2)
      _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (diag_energy_le Z) hc.1.1
  · apply hc.2
    refine ⟨hk.1, fun x hx => ?_⟩
    have h := hk.2 (diagonalState x)
    rw [hf, component_readout_centered_diagonal U hU x hx, sub_zero, diagonalState,
      hs_diagonal, hs_diagonal] at h
    simp only [Matrix.diag_diagonal, mulVec_re, mulVec_im, Complex.ofReal_re,
      Complex.ofReal_im] at h
    have hz : (fun _ : ι => (0 : ℝ)) = 0 := rfl
    rw [hz, mulVec_zero, show energy (0 : ι → ℝ) = 0 by simp [energy], add_zero, add_zero] at h
    exact h

omit [DecidableEq ι] in
/-- Independent permutations of the two bases act on the return only through
the first-basis permutation. -/
theorem return_reindex (B : Matrix ι ι ℝ) (rows columns : Equiv.Perm ι) :
    (Matrix.reindex rows columns B)ᵀ * Matrix.reindex rows columns B =
      Matrix.reindex columns columns (Bᵀ * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp rows.symm (fun k => B k (columns.symm i) * B k (columns.symm j))

omit [DecidableEq ι] in
private theorem full_support_component (B : Matrix ι ι ℝ) [Nonempty ι]
    (h : ∀ i j, 0 < B j i) (a : Sum ι ι) : columns B a = univ := by
  let j0 : ι := Classical.choice ‹Nonempty ι›
  apply eq_univ_of_forall
  intro i
  apply mem_columns.mpr
  have hi : SameComponent B (.inl i) (.inr j0) := .rel _ _ (h i j0)
  cases a with
  | inl k =>
    have hk : SameComponent B (.inl k) (.inr j0) := .rel _ _ (h k j0)
    exact .trans _ _ _ hk (.symm _ _ hi)
  | inr j =>
    have hj : SameComponent B (.inl i) (.inr j) := .rel _ _ (h i j)
    exact .symm _ _ hj

/-- Every all-flat overlap, including the Fourier overlap, reaches the globally
uniform diagonal with the input trace after one pair. -/
theorem uniform_overlap_one_pair [Nonempty ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ)
    (hflat : ∀ i j, transitionMatrix U j i = (Fintype.card ι : ℝ)⁻¹)
    (X : Matrix ι ι ℂ) :
    pairReadout U X = diagonal (fun _ => Matrix.trace X / (Fintype.card ι : ℂ)) := by
  have hp : ∀ i j, 0 < transitionMatrix U j i := by
    intro i j
    rw [hflat]
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := ι))
  have hf : FlatComponents (transitionMatrix U) := by
    intro i j
    rw [hflat, full_support_component _ hp, card_univ]
    simp
  rw [(finite_pairs_iff_flat U hU).2.mpr hf, componentReadout]
  apply congrArg diagonal
  funext i
  simp [componentAverage, full_support_component _ hp, Matrix.trace]

/-- A real plane rotation written as a complex unitary candidate. -/
def planeRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]

private theorem plane_rotation_unitary (θ : ℝ) :
    planeRotation θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [planeRotation, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

private theorem plane_rotation_overlap (θ : ℝ) :
    transitionMatrix (planeRotation θ) =
      !![Real.cos θ ^ 2, Real.sin θ ^ 2; Real.sin θ ^ 2, Real.cos θ ^ 2] := by
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [transitionMatrix, RHLinalg.normSqMatrix, planeRotation, Complex.norm_real, sq_abs,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- For a plane rotation with nonzero sine and cosine, the centered singular
value is the absolute cosine of twice the rotation angle. -/
theorem plane_rotation_rate (θ : ℝ) (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    planeRotation θ ∈ unitaryGroup (Fin 2) ℂ ∧
      subunitSingularValue (transitionMatrix (planeRotation θ)) = |Real.cos (2 * θ)| := by
  let U := planeRotation θ
  let B := transitionMatrix U
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := plane_rotation_unitary θ
  refine ⟨hU, ?_⟩
  change subunitSingularValue B = _
  have hB : B ∈ doublyStochastic ℝ (Fin 2) :=
    (projected_dynamics_is_unistochastic U 0 hU).2.2.1
  have hpos : ∀ i j, 0 < B j i := by
    intro i j
    change 0 < transitionMatrix (planeRotation θ) j i
    rw [plane_rotation_overlap]
    fin_cases i <;> fin_cases j <;>
      simp [sq_pos_iff, hsin, hcos]
  have hcount : (univ.filter fun i => returnEigenvalue B i = 1).card = 1 := by
    have h := unit_singular_multiplicity U hU
    change (univ.filter fun i => returnEigenvalue B i = 1).card = (columnComponents B).card at h
    simpa [columnComponents, full_support_component _ hpos, Finset.image_const] using h
  have htrace : returnEigenvalue B 0 + returnEigenvalue B 1 = 1 + Real.cos (2 * θ) ^ 2 := by
    have ht := (gram_pos B).isHermitian.trace_eq_sum_eigenvalues
    change Matrix.trace (Bᵀ * B) = ∑ i, returnEigenvalue B i at ht
    rw [Fin.sum_univ_two] at ht
    rw [← ht]
    change Matrix.trace ((transitionMatrix (planeRotation θ))ᵀ *
      transitionMatrix (planeRotation θ)) = _
    rw [plane_rotation_overlap]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Real.cos_two_mul']
    nlinarith [sq_nonneg (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1),
      congrArg (fun x : ℝ => x ^ 2) (Real.sin_sq_add_cos_sq θ)]
  have hu : ∃ i : Fin 2, returnEigenvalue B i = 1 := by
    obtain ⟨i, hi⟩ := card_pos.mp (hcount ▸ Nat.zero_lt_one)
    exact ⟨i, (mem_filter.mp hi).2⟩
  have hn : ∃ i : Fin 2, returnEigenvalue B i < 1 := by
    by_contra! hc
    have hfull : (univ.filter fun i => returnEigenvalue B i = 1) = univ := by
      apply eq_univ_of_forall
      intro i
      exact mem_filter.mpr ⟨mem_univ _, le_antisymm (return_eigenvalue_le_one B hB i) (hc i)⟩
    rw [hfull, card_univ, Fintype.card_fin] at hcount
    omega
  have hvalue (i : Fin 2) (hi : returnEigenvalue B i < 1) :
      returnEigenvalue B i = Real.cos (2 * θ) ^ 2 := by
    obtain ⟨j, hj⟩ := hu
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
    all_goals first | exact ((ne_of_lt hi) hj).elim | linarith
  let e : ℝ≥0 := ⟨Real.cos (2 * θ) ^ 2, sq_nonneg _⟩
  have he : subunitSquare B = e := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      exact le_of_eq (Subtype.ext (hvalue i (mem_filter.mp hi).2))
    · obtain ⟨i, hi⟩ := hn
      have hle : (⟨returnEigenvalue B i, (gram_pos B).eigenvalues_nonneg i⟩ : ℝ≥0) ≤
          subunitSquare B := Finset.le_sup (f := fun j =>
            (⟨returnEigenvalue B j, (gram_pos B).eigenvalues_nonneg j⟩ : ℝ≥0))
            (mem_filter.mpr ⟨mem_univ i, hi⟩)
      exact le_trans (le_of_eq (Subtype.ext (hvalue i hi).symm)) hle
  change Real.sqrt (subunitSquare B : ℝ) = _
  rw [he]
  exact Real.sqrt_sq_eq_abs _

/-- Even for two labels, connected rotations admit centered rates arbitrarily close to one. -/
theorem no_uniform_two_label_rate (r : ℝ) (hr : r < 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ ∧
      (∀ i j, 0 < transitionMatrix U j i) ∧ r < subunitSingularValue (transitionMatrix U) := by
  have hc : ContinuousAt (fun θ : ℝ => Real.cos (2 * θ)) 0 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
  have hn : ∃ δ > 0, ∀ x : ℝ, dist x 0 < δ → dist (Real.cos (2 * x)) 1 < 1 - r := by
    simpa using (Metric.continuousAt_iff.mp hc (1 - r) (sub_pos.mpr hr))
  obtain ⟨δ, hδ, hnear⟩ := hn
  let θ := min (δ / 2) (Real.pi / 4)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity [Real.pi_pos])
  have hθδ : θ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hθπ : θ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ⟩).ne'
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])).ne'
  obtain ⟨hU, hs⟩ := plane_rotation_rate θ hcos hsin
  refine ⟨planeRotation θ, hU, ?_, ?_⟩
  · intro i j
    rw [plane_rotation_overlap]
    fin_cases i <;> fin_cases j <;> simp [sq_pos_iff, hsin, hcos]
  · rw [hs]
    have hdist : dist θ 0 < δ := by simpa [Real.dist_eq, abs_of_pos hθ] using hθδ
    have ha := hnear θ hdist
    rw [Real.dist_eq, abs_lt] at ha
    exact (show r < Real.cos (2 * θ) by linarith [ha.1]).trans_le (le_abs_self _)

/-- The direct sum of a singleton and a two-dimensional Hadamard basis. -/
def singletonHadamard : Matrix (Fin 3) (Fin 3) ℂ :=
  let a : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  !![1, 0, 0; 0, a, a; 0, a, -a]

private theorem singleton_hadamard_unitary : singletonHadamard ∈ unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have ha : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, ha]
    norm_num
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [singletonHadamard, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ,
      -Complex.ofReal_div, -Complex.ofReal_ofNat]
  all_goals linear_combination 2 * hc

private theorem singleton_hadamard_overlap :
    transitionMatrix singletonHadamard =
      !![1, 0, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, 1 / 2] := by
  have ha : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext j i
  fin_cases j <;> fin_cases i <;>
    norm_num [transitionMatrix, RHLinalg.normSqMatrix, singletonHadamard, Complex.norm_real, sq_abs, ha, abs_of_nonneg (Real.sqrt_nonneg 2)]

private def singletonSide : Sum (Fin 3) (Fin 3) → Bool :=
  Sum.elim (fun i => decide (i = 0)) (fun j => decide (j = 0))

private theorem singleton_component (a b : Sum (Fin 3) (Fin 3)) :
    SameComponent (transitionMatrix singletonHadamard) a b ↔ singletonSide a = singletonSide b := by
  let B := transitionMatrix singletonHadamard
  have he (i j : Fin 3) : 0 < B j i ↔ singletonSide (.inl i) = singletonSide (.inr j) := by
    change 0 < transitionMatrix singletonHadamard j i ↔ _
    rw [singleton_hadamard_overlap]
    fin_cases i <;> fin_cases j <;> norm_num [singletonSide]
  constructor
  · intro hab
    have hf := component_eq_of_edges B (f := fun c => if singletonSide c then 1 else 0)
      (fun i j hij => by rw [(he i j).mp hij]) hab
    cases ha : singletonSide a <;> cases hb : singletonSide b <;> simp [ha, hb] at hf ⊢
  · intro hab
    cases a with
    | inl i =>
      cases b with
      | inl k =>
        have hf : SameComponent B (.inl k) (.inr i) := .rel _ _ ((he k i).mpr hab.symm)
        have hg : SameComponent B (.inl i) (.inr i) := .rel _ _ ((he i i).mpr rfl)
        exact .trans _ _ _ hg (.symm _ _ hf)
      | inr j => exact .rel _ _ ((he i j).mpr hab)
    | inr j =>
      cases b with
      | inl i => exact .symm _ _ (.rel _ _ ((he i j).mpr hab.symm))
      | inr k =>
        have hf : SameComponent B (.inl j) (.inr j) := .rel _ _ ((he j j).mpr rfl)
        have hg : SameComponent B (.inl j) (.inr k) := .rel _ _ ((he j k).mpr hab)
        exact .trans _ _ _ (.symm _ _ hf) hg

/-- The singleton–Hadamard example has two surviving masses and still converges in one pair. -/
theorem singleton_hadamard_one_pair :
    let U := singletonHadamard
    let B := transitionMatrix U
    U ∈ unitaryGroup (Fin 3) ℂ ∧ (columnComponents B).card = 2 ∧
      ∀ X : Matrix (Fin 3) (Fin 3) ℂ, pairReadout U X =
        Matrix.diagonal ![X 0 0, (X 1 1 + X 2 2) / 2, (X 1 1 + X 2 2) / 2] := by
  dsimp only
  let B := transitionMatrix singletonHadamard
  have hc (i : Fin 3) : columns B (.inl i) = if i = 0 then {0} else {1, 2} := by
    ext j
    rw [mem_columns, singleton_component]
    fin_cases i <;> fin_cases j <;> decide
  have hr (i : Fin 3) : columns B (.inr i) = columns B (.inl i) :=
    columns_eq ((singleton_component (.inr i) (.inl i)).mpr rfl)
  have hflat : FlatComponents B := by
    intro i j
    rw [hr, hc]
    change transitionMatrix singletonHadamard j i = _
    rw [singleton_hadamard_overlap]
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨singleton_hadamard_unitary, ?_, fun X => ?_⟩
  · have hall : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    change (columnComponents B).card = 2
    simp [columnComponents, hall, hc]
    decide
  · rw [(finite_pairs_iff_flat singletonHadamard singleton_hadamard_unitary).2.mpr hflat]
    apply congrArg Matrix.diagonal
    funext i
    change componentAverage B (Matrix.diag X) i = _
    rw [componentAverage, hc]
    fin_cases i <;> norm_num [Matrix.diag_apply, Finset.sum_insert]

end D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurementSpectralCases
