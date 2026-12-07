/- GID: D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Group.AddCircle]
   utility: none
   digest: The sharp inverse distance bound for invertible integer readouts on a finite torus. -/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith

/-! # Sharp recovery for integer phase readouts -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.AngularReadouts.IntegerPhaseReadoutStability

open scoped BigOperators Matrix Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

/-- Apply each row by integer scalar multiplication and addition of circle phases. -/
def readout (A : Matrix ι ι ℤ) : (ι → UnitAddCircle) →+ (ι → UnitAddCircle) where
  toFun x i := ∑ j, A i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

/-- The maximum absolute row sum, using Mathlib's matrix infinity norm.
The finite supremum defining this norm is zero on the empty index type. -/
noncomputable def maxRowSum (B : Matrix ι ι ℤ) : ℝ :=
  ‖B.map (Int.castRingHom ℝ)‖

private def project (v : ι → ℝ) : ι → UnitAddCircle := fun i => v i

private theorem project_mulVec (A : Matrix ι ι ℤ) (v : ι → ℝ) :
    project ((A.map (Int.castRingHom ℝ)) *ᵥ v) = readout A (project v) := by
  funext i
  change (↑(∑ j, (A i j : ℝ) * v j) : UnitAddCircle) = ∑ j, A i j • (v j : UnitAddCircle)
  rw [show (↑(∑ j, (A i j : ℝ) * v j) : UnitAddCircle) =
      ∑ j, (↑((A i j : ℝ) * v j) : UnitAddCircle) from
    map_sum (QuotientAddGroup.mk' _) _ _]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

omit [Fintype ι] in
private theorem norm_project_coordinate (v : ι → ℝ) (i : ι) (h : |v i| ≤ 1 / 2) :
    ‖project v i‖ = ‖v i‖ := by
  rw [Real.norm_eq_abs]
  exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h)

private theorem norm_project (v : ι → ℝ) (h : ∀ i, |v i| ≤ 1 / 2) :
    ‖project v‖ = ‖v‖ := by
  simp only [Pi.norm_def, NNReal.coe_inj]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Subtype.ext (norm_project_coordinate v i (h i))

/-- Each tuple has a real lift with the same maximum norm. -/
private theorem exists_shortest_lift (x : ι → UnitAddCircle) :
    ∃ v : ι → ℝ, project v = x ∧ ‖v‖ = ‖x‖ := by
  let e := AddCircle.equivIco (1 : ℝ) (-(1 / 2))
  let v : ι → ℝ := fun i => (e (x i)).1
  have hv : project v = x := funext fun i => e.symm_apply_apply (x i)
  refine ⟨v, hv, ?_⟩
  rw [← hv, norm_project]
  intro i
  have hi := (e (x i)).2
  exact abs_le.2 ⟨hi.1, by linarith [hi.2]⟩

/-- An integer left inverse of the matrix is a left inverse on all phase tuples. -/
theorem readout_leftInverse [DecidableEq ι] (A B : Matrix ι ι ℤ) (hBA : B * A = 1) :
    Function.LeftInverse (readout B) (readout A) := by
  intro x
  obtain ⟨v, rfl, _⟩ := exists_shortest_lift x
  rw [← project_mulVec, ← project_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, hBA,
    Matrix.map_one, Matrix.one_mulVec] <;> simp

private theorem norm_readout_le (B : Matrix ι ι ℤ) (x : ι → UnitAddCircle) :
    ‖readout B x‖ ≤ maxRowSum B * ‖x‖ := by
  obtain ⟨v, rfl, hv⟩ := exists_shortest_lift x
  rw [← project_mulVec, ← hv]
  let M := B.map (Int.castRingHom ℝ)
  change ‖project (M *ᵥ v)‖ ≤ ‖M‖ * ‖v‖
  refine le_trans ?_ (Matrix.linfty_opNorm_mulVec M v)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact (QuotientAddGroup.norm_mk_le_norm).trans (norm_le_pi_norm (M *ᵥ v) i)

/-- The inverse row sum is the least nonnegative recovery factor. For a nonempty index type,
the factor is attained about any reference tuple at every positive observed distance up to
`1 / (2 * max 1 (maxRowSum B))`. -/
theorem sharp_inverse_bound [DecidableEq ι] (A B : Matrix ι ι ℤ)
    (hBA : B * A = 1) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x y, dist x y ≤ C * dist (readout A x) (readout A y)}
      (maxRowSum B) ∧
    (Nonempty ι → ∀ (y : ι → UnitAddCircle) (t : ℝ),
      0 < t → t ≤ 1 / (2 * max 1 (maxRowSum B)) →
      ∃ x, dist (readout A x) (readout A y) = t ∧ dist x y = maxRowSum B * t) := by
  have hC : 0 ≤ maxRowSum B := norm_nonneg _
  have hAB : A * B = 1 := mul_eq_one_symm hBA
  have recover := readout_leftInverse A B hBA
  have realize := readout_leftInverse B A hAB
  have upper (x y : ι → UnitAddCircle) :
      dist x y ≤ maxRowSum B * dist (readout A x) (readout A y) := by
    have estimate := norm_readout_le B (readout A x - readout A y)
    rwa [map_sub, recover x, recover y, ← dist_eq_norm, ← dist_eq_norm] at estimate
  have hden : 0 < 2 * max 1 (maxRowSum B) :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have attain (h : Nonempty ι) (y : ι → UnitAddCircle) (t : ℝ)
      (ht : 0 < t) (ht_bound : t ≤ 1 / (2 * max 1 (maxRowSum B))) :
      ∃ x, dist (readout A x) (readout A y) = t ∧ dist x y = maxRowSum B * t := by
    let := h
    let M := B.map (Int.castRingHom ℝ)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i : ι => ∑ j : ι, ‖M i j‖₊)
    have hrow : maxRowSum B = ∑ j : ι, |M i j| := by
      change ‖M‖ = _
      rw [Matrix.linfty_opNorm_def, hi, NNReal.coe_sum]
      simp only [coe_nnnorm, Real.norm_eq_abs]
    let s : ι → ℝ := fun j => if 0 ≤ M i j then 1 else -1
    have hs (j : ι) : |s j| = 1 := by dsimp [s]; split_ifs <;> simp
    have hs_norm : ‖s‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 ?_) ?_
      · intro j
        rw [Real.norm_eq_abs, hs]
      · simpa only [Real.norm_eq_abs, hs] using norm_le_pi_norm s i
    have hdot : (M *ᵥ s) i = maxRowSum B := by
      rw [hrow]
      change ∑ j, M i j * s j = ∑ j, |M i j|
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [s]
      split_ifs with hj
      · rw [mul_one, abs_of_nonneg hj]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hj)]
    -- Scale both real vectors into the interval where quotienting preserves their norms.
    have ht_max : t * max 1 (maxRowSum B) ≤ 1 / 2 := by
      nlinarith only [(le_div_iff₀ hden).1 ht_bound]
    have ht_one : t ≤ 1 / 2 := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (le_max_left 1 (maxRowSum B)) ht.le).trans ht_max
    have ht_row : t * maxRowSum B ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (le_max_right 1 (maxRowSum B)) ht.le).trans ht_max
    let v : ι → ℝ := t • s
    have hv : ‖v‖ = t := by
      rw [norm_smul, hs_norm, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have hMv_norm : ‖M *ᵥ v‖ ≤ maxRowSum B * t := by
      change ‖M *ᵥ v‖ ≤ ‖M‖ * t
      simpa only [hv] using Matrix.linfty_opNorm_mulVec M v
    have hMv_coordinate : (M *ᵥ v) i = t * maxRowSum B := by
      rw [Matrix.mulVec_smul]
      change t * (M *ᵥ s) i = _
      rw [hdot]
    have hMv : ‖M *ᵥ v‖ = maxRowSum B * t := by
      refine le_antisymm hMv_norm ?_
      rw [mul_comm (maxRowSum B), ← abs_of_nonneg (mul_nonneg ht.le hC),
        ← hMv_coordinate, ← Real.norm_eq_abs]
      exact norm_le_pi_norm _ i
    have hv_small (j : ι) : |v j| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm v j).trans (hv.trans_le ht_one)
    have hMv_small (j : ι) : |(M *ᵥ v) j| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ j).trans (hMv_norm.trans (by rwa [mul_comm]))
    refine ⟨readout B (project v) + y, ?_, ?_⟩
    · rw [map_add, dist_eq_norm, add_sub_cancel_right, realize, norm_project v hv_small, hv]
    · rw [dist_eq_norm, add_sub_cancel_right, ← project_mulVec, norm_project _ hMv_small, hMv]
  refine ⟨⟨⟨hC, upper⟩, ?_⟩, attain⟩
  intro C h
  rcases h with ⟨hC_nonneg, hC_bound⟩
  cases isEmpty_or_nonempty ι with
  | inl h =>
      rw [maxRowSum, Matrix.linfty_opNorm_def]
      simpa using hC_nonneg
  | inr h =>
      have ht : 0 < 1 / (2 * max 1 (maxRowSum B)) := div_pos one_pos hden
      obtain ⟨x, hx, heq⟩ := attain h 0 _ ht le_rfl
      have bound := hC_bound x 0
      rw [hx, heq] at bound
      exact (mul_le_mul_iff_left₀ ht).1 bound

end D5.S3.Geometry.AngularReadouts.IntegerPhaseReadoutStability
