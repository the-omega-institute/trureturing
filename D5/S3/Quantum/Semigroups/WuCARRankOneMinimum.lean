/- GID: D5/S3/Quantum/Semigroups/WuCARRankOneMinimum
   generality: G
   mirror-B: D5/B/S3/Quantum/Semigroups/WuCARRankOneMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [https://arxiv.org/html/2610.33686v1#S3.E54]
   utility: none
   digest: Sharp equal-temperature rank-one energy bound for finitely many CAR modes. -/

import D5.S3.Quantum.Fermionic.FockMajoranaCarrier
import D5.S3.Quantum.SpinChains.SupersymmetricFermion.HardCoreCompression

/-! The equal-temperature rank-one specialization of Wu's deficit, in the
Jordan–Wigner occupation basis. The normalized coherence vector selects a
single CAR jump. Its hole occupation controls both the coherent gain and the
total hole cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Matrix
open scoped BigOperators Matrix InnerProductSpace
open PredictiveThermodynamic.Physical (Assignment)
open D5.S3.Quantum.SpinChains.SupersymmetricFermion.JordanWigner
open D5.S3.Quantum.SpinChains.SupersymmetricFermion.HardCoreCompression (fullC_entry)
open D5.S3.Quantum.Fermionic.FockMajoranaCarrier (numberOperator numberOperator_eq_diagonal)
open D5.S3.Quantum.FockSpace.ForbiddenNeighbourDeterminant (occupationCount)

namespace D5.S3.Quantum.Semigroups.WuCARRankOneMinimum

abbrev State (n : ℕ) := EuclideanSpace ℂ (Assignment n)

variable {n : ℕ}

/-- The expectation of a matrix in occupation coordinates. -/
def expectation (u : Assignment n → ℂ) (A : FullOperator n) : ℂ :=
  star u ⬝ᵥ (A *ᵥ u)

/-- The jump in the direction of a one-particle coefficient vector. -/
def combinedJump (w : Fin n → ℂ) : FullOperator n :=
  ∑ j, w j • fullC j

/-- The total squared lowering coherence in a pure state. -/
def coherenceSq (ψ : State n) : ℝ :=
  ∑ j : Fin n, Complex.normSq (expectation (WithLp.ofLp ψ) (fullC j))

/-- The total expected number of holes. -/
def totalHoles (ψ : State n) : ℝ :=
  ∑ j : Fin n, ‖WithLp.toLp 2 ((fullC j)ᴴ *ᵥ WithLp.ofLp ψ)‖ ^ 2

/-- Wu's equal-temperature pure deficit with the filled value removed and
the positive energy prefactor divided out. -/
def pureDeficit (c d : ℝ) (ψ : State n) : ℝ :=
  d * totalHoles ψ - c * coherenceSq ψ

private theorem fullC_nilpotent (j : Fin n) : fullC j * fullC j = 0 := by
  classical
  ext s t
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  rw [fullC_entry j s x, fullC_entry j x t]
  split_ifs with hx ht
  · have h : x j = false := by rw [ht.2]; simp
    simp [h] at hx
  all_goals simp

private theorem fullC_anticomm (i j : Fin n) :
    fullC i * fullC j + fullC j * fullC i = 0 := by
  rcases lt_trichotomy i j with h | h | h
  · exact fullC_anticomm_of_lt i j h
  · subst j
    simp [fullC_nilpotent]
  · simpa only [add_comm] using fullC_anticomm_of_lt j i h

private theorem fullC_mixed (i j : Fin n) :
    fullC i * (fullC j)ᴴ + (fullC j)ᴴ * fullC i = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · simpa only [ite_eq_right (ne_of_lt h)] using fullC_mixed_anticomm_of_lt i j h
  · subst j
    simpa using fullC_CAR i
  · simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, ite_eq_right (ne_of_gt h)]
      using congrArg Matrix.conjTranspose (fullC_mixed_anticomm_of_lt j i h)

private theorem sum_anticommutator (w v : Fin n → ℂ) (A B : Fin n → FullOperator n) :
    (∑ i, w i • A i) * (∑ j, v j • B j) + (∑ j, v j • B j) * (∑ i, w i • A i) =
      ∑ i, ∑ j, (w i * v j) • (A i * B j + B j * A i) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm (f := fun j i => (w i • A i) * (v j • B j))]
  simp only [← Finset.sum_add_distrib, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (v _) (w _), smul_add]

/-- The combined jump squares to zero and has the canonical anticommutator
when its mode coefficients have squared norm one. -/
theorem combinedJump_car (w : Fin n → ℂ) (hw : ∑ j, Complex.normSq (w j) = 1) :
    combinedJump w * combinedJump w = 0 ∧
      combinedJump w * (combinedJump w)ᴴ + (combinedJump w)ᴴ * combinedJump w = 1 := by
  classical
  constructor
  · have h : combinedJump w * combinedJump w + combinedJump w * combinedJump w = 0 := by
      unfold combinedJump
      rw [sum_anticommutator]
      simp [fullC_anticomm]
    rw [← two_smul ℂ] at h
    simpa [smul_smul] using congrArg (fun A : FullOperator n => (2 : ℂ)⁻¹ • A) h
  · unfold combinedJump
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    rw [sum_anticommutator]
    have h (i : Fin n) : w i * star (w i) = (Complex.normSq (w i) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm]
      rfl
    simp only [fullC_mixed, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, h]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw]
    simp

private theorem column_inner (B C : FullOperator n) (u : Assignment n → ℂ) :
    star (B *ᵥ u) ⬝ᵥ (C *ᵥ u) = expectation u (Bᴴ * C) := by
  rw [expectation, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

private theorem norm_sq_eq_expectation (A : FullOperator n) (u : Assignment n → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ u)‖ ^ 2 = (expectation u (Aᴴ * A)).re := by
  rw [← column_inner, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

private theorem expectation_one (ψ : State n) (hψ : ‖ψ‖ = 1) :
    expectation (WithLp.ofLp ψ) 1 = 1 := by
  rw [expectation, one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, hψ]
  norm_num

private theorem expectation_add (u : Assignment n → ℂ) (A B : FullOperator n) :
    expectation u (A + B) = expectation u A + expectation u B := by
  simp only [expectation, add_mulVec, dotProduct_add]

/-- On unit vectors the hole cost is the deficit of the diagonal total number
operator from the fully filled occupation. -/
theorem totalHoles_eq_number (ψ : State n) (hψ : ‖ψ‖ = 1) :
    totalHoles ψ = (n : ℝ) -
      (expectation (WithLp.ofLp ψ) (diagonal fun s => (occupationCount s : ℂ))).re := by
  let u := WithLp.ofLp ψ
  have h (j : Fin n) : ‖WithLp.toLp 2 ((fullC j)ᴴ *ᵥ u)‖ ^ 2 =
      1 - (expectation u ((fullC j)ᴴ * fullC j)).re := by
    have hc := congrArg Complex.re (congrArg (expectation u) (fullC_CAR j))
    rw [expectation_add, Complex.add_re, expectation_one ψ hψ, Complex.one_re] at hc
    rw [norm_sq_eq_expectation, Matrix.conjTranspose_conjTranspose]
    linarith
  rw [← numberOperator_eq_diagonal]
  unfold totalHoles numberOperator
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  simp only [expectation, sum_mulVec, dotProduct_sum, Complex.re_sum, u]

private theorem single_jump_coherence (J : FullOperator n) (hn : J * J = 0)
    (hc : J * Jᴴ + Jᴴ * J = 1) (ψ : State n) (hψ : ‖ψ‖ = 1) :
    let u := WithLp.ofLp ψ
    let q := ‖WithLp.toLp 2 (Jᴴ *ᵥ u)‖ ^ 2
    q ≤ 1 ∧ Complex.normSq (expectation u J) ≤ q * (1 - q) := by
  let u := WithLp.ofLp ψ
  let q := ‖WithLp.toLp 2 (Jᴴ *ᵥ u)‖ ^ 2
  let P := Jᴴ * J
  have hJ : J * P = J := by
    have h := congrArg (fun A : FullOperator n => A * J) hc
    simpa [P, add_mul, mul_assoc, hn] using h
  have hP : Pᴴ * P = P := by
    have hh : Pᴴ = P := by simp [P]
    rw [hh, show P = Jᴴ * J from rfl, mul_assoc]
    exact congrArg (fun A : FullOperator n => Jᴴ * A) hJ
  have hp : ‖WithLp.toLp 2 (P *ᵥ u)‖ ^ 2 = 1 - q := by
    have h := congrArg Complex.re (congrArg (expectation u) hc)
    rw [expectation_add, Complex.add_re, expectation_one ψ hψ, Complex.one_re] at h
    rw [norm_sq_eq_expectation, hP]
    dsimp only [q]
    rw [norm_sq_eq_expectation, Matrix.conjTranspose_conjTranspose]
    change (expectation u (Jᴴ * J)).re = _
    linarith
  have hinner : star (Jᴴ *ᵥ u) ⬝ᵥ (P *ᵥ u) = expectation u J := by
    rw [column_inner, Matrix.conjTranspose_conjTranspose, hJ]
  have hcs := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 (Jᴴ *ᵥ u) : State n) (WithLp.toLp 2 (P *ᵥ u) : State n)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hinner] at hcs
  refine ⟨by nlinarith [sq_nonneg ‖WithLp.toLp 2 (P *ᵥ u)‖], ?_⟩
  rw [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (‖WithLp.toLp 2 (Jᴴ *ᵥ u)‖ * ‖WithLp.toLp 2 (P *ᵥ u)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = q * (1 - q) := by rw [mul_pow, hp]

private theorem norm_sq_weighted_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Fin n → ℂ) (v : Fin n → E) :
    ‖∑ j, w j • v j‖ ^ 2 ≤ (∑ j, Complex.normSq (w j)) * ∑ j, ‖v j‖ ^ 2 := by
  have h := norm_sum_le Finset.univ (fun j => w j • v j)
  simp only [norm_smul] at h
  simp_rw [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖w j‖) (fun j => ‖v j‖))

/-- Every normalized state has a hole occupation in a single direction
controlling the coherence of all its modes at once. -/
theorem coherence_number_bound (ψ : State n) (hψ : ‖ψ‖ = 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q ≤ totalHoles ψ ∧ coherenceSq ψ ≤ q * (1 - q) := by
  classical
  let u := WithLp.ofLp ψ
  let z := fun j : Fin n => expectation u (fullC j)
  let S := coherenceSq ψ
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (z j)
  by_cases hzero : S = 0
  · refine ⟨0, le_rfl, zero_le_one, Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
    change S ≤ _
    simp [hzero]
  let r := Real.sqrt S
  let w := fun j => (r : ℂ)⁻¹ * star (z j)
  have hr : r * r = S := Real.mul_self_sqrt hS
  have hr0 : (r : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hS (Ne.symm hzero)))
  have hw : ∑ j, Complex.normSq (w j) = 1 := by
    simp only [w, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
      Complex.star_def, Complex.normSq_conj, hr, ← Finset.mul_sum]
    change S⁻¹ * S = 1
    exact inv_mul_cancel₀ hzero
  have hz : expectation u (combinedJump w) = (r : ℂ) := by
    unfold expectation combinedJump
    simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (∑ j, w j * z j) = (r : ℂ)
    simp only [w, mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      ← Finset.mul_sum, ← Complex.ofReal_sum]
    change (r : ℂ)⁻¹ * (S : ℂ) = (r : ℂ)
    rw [← hr, Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
  let J := combinedJump w
  let q := ‖WithLp.toLp 2 (Jᴴ *ᵥ u)‖ ^ 2
  obtain ⟨hn, hc⟩ := combinedJump_car w hw
  obtain ⟨hq1, hcoh⟩ := single_jump_coherence J hn hc ψ hψ
  change q ≤ 1 at hq1
  change Complex.normSq (expectation u (combinedJump w)) ≤ q * (1 - q) at hcoh
  rw [hz, Complex.normSq_ofReal, hr] at hcoh
  refine ⟨q, sq_nonneg _, hq1, ?_, hcoh⟩
  have hsum := norm_sq_weighted_sum (fun j => star (w j))
    (fun j => (WithLp.toLp 2 ((fullC j)ᴴ *ᵥ u) : State n))
  simp only [Complex.star_def, Complex.normSq_conj, hw, one_mul] at hsum
  change q ≤ _
  simpa only [q, J, combinedJump, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    sum_mulVec, smul_mulVec, WithLp.toLp_sum, WithLp.toLp_smul, Complex.star_def, totalHoles]
    using hsum

/-- The universal lower bound for Wu's rank-one deficit relative to the filled
constant, after dividing out its positive energy prefactor. -/
theorem pureDeficit_lower_bound (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d)
    (ψ : State n) (hψ : ‖ψ‖ = 1) :
    -(c - d) ^ 2 / (4 * c) ≤ pureDeficit c d ψ := by
  obtain ⟨q, _, _, hholes, hcoh⟩ := coherence_number_bound ψ hψ
  calc
    _ ≤ d * q - c * (q * (1 - q)) := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * c)).2
      nlinarith [sq_nonneg (2 * c * q - (c - d))]
    _ ≤ pureDeficit c d ψ := sub_le_sub
      (mul_le_mul_of_nonneg_left hholes hd) (mul_le_mul_of_nonneg_left hcoh hc.le)

/-- The minimum lower bound with Wu's filled constant and energy prefactor
restored. -/
theorem filledDeficit_lower_bound (F K c d : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hd : 0 ≤ d)
    (ψ : State n) (hψ : ‖ψ‖ = 1) :
    n * F - K * ((c - d) ^ 2 / (4 * c)) ≤ n * F + K * pureDeficit c d ψ := by
  simpa only [neg_div, mul_neg, sub_eq_add_neg] using
    add_le_add_right (mul_le_mul_of_nonneg_left (pureDeficit_lower_bound c d hc hd ψ hψ) hK)
      (n * F)

private def filled (n : ℕ) : Assignment n := fun _ => true

private def firstHole (n : ℕ) : Assignment (n + 1) :=
  Function.update (filled (n + 1)) 0 false

/-- A superposition of the fully filled configuration and the configuration
with only the first mode empty, with hole probability `q`. -/
def filledOneHoleState (n : ℕ) (q : ℝ) : State (n + 1) :=
  WithLp.toLp 2 (Pi.single (filled (n + 1)) (Real.sqrt (1 - q) : ℂ) +
    Pi.single (firstHole n) (Real.sqrt q : ℂ))

private theorem expectation_two_basis (A : FullOperator n) (s t : Assignment n) (a b : ℂ) :
    expectation (Pi.single s a + Pi.single t b) A =
      star a * (A s s * a + A s t * b) + star b * (A t s * a + A t t * b) := by
  simp only [expectation, star_add, Pi.star_single, mulVec_add, add_dotProduct,
    single_dotProduct, Pi.add_apply, mulVec_single, Pi.smul_apply, col_apply, op_smul_eq_mul]

private theorem filled_ne_firstHole (n : ℕ) : filled (n + 1) ≠ firstHole n := by
  intro h
  have he := congrFun h (0 : Fin (n + 1))
  simp [filled, firstHole] at he

private theorem fullC_eq_zero_of_row_occupied (j : Fin n) {s t : Assignment n}
    (hs : s j = true) : fullC j s t = 0 := by
  rw [fullC_entry]
  apply ite_eq_right
  rintro ⟨_, h⟩
  simp [h] at hs

set_option maxHeartbeats 1000000 in
-- Elaborating the two occupation vectors and evaluating their moments requires
-- more than the default heartbeat limit.
/-- The literal two-configuration state saturates the bound with its hole
probability as the coherence witness. -/
theorem filledOneHoleState_moments (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ‖filledOneHoleState n q‖ = 1 ∧ totalHoles (filledOneHoleState n q) = q ∧
      coherenceSq (filledOneHoleState n q) = q * (1 - q) := by
  let ψ := filledOneHoleState n q
  let f := filled (n + 1)
  let e := firstHole n
  let a := Real.sqrt (1 - q)
  let b := Real.sqrt q
  have hfe : f ≠ e := filled_ne_firstHole n
  have ha : a * a = 1 - q := Real.mul_self_sqrt (sub_nonneg.mpr hq1)
  have hb : b * b = q := Real.mul_self_sqrt hq
  have hexp (A : FullOperator (n + 1)) :
      expectation (WithLp.ofLp ψ) A =
        (a : ℂ) * (A f f * a + A f e * b) + (b : ℂ) * (A e f * a + A e e * b) := by
    simpa only [ψ, filledOneHoleState, WithLp.ofLp_toLp, f, e, a, b,
      Complex.star_def, Complex.conj_ofReal] using
      expectation_two_basis A f e (a : ℂ) (b : ℂ)
  have hnormSq : ‖ψ‖ ^ 2 = 1 := by
    have h := norm_sq_eq_expectation (1 : FullOperator (n + 1)) (WithLp.ofLp ψ)
    rw [one_mulVec, Matrix.conjTranspose_one, one_mul, WithLp.toLp_ofLp, hexp] at h
    simpa [Matrix.one_apply, hfe, Ne.symm hfe, ← Complex.ofReal_mul, ha, hb] using h
  have hnorm : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
  refine ⟨hnorm, ?_, ?_⟩
  · change totalHoles ψ = q
    rw [totalHoles_eq_number ψ hnorm, hexp]
    have hf : occupationCount f = n + 1 := by simp [f, filled, occupationCount]
    have he : occupationCount e = n := by
      simp [e, firstHole, filled, occupationCount, Fin.sum_univ_succ, Function.update_of_ne]
    simp only [Matrix.diagonal_apply, hfe, Ne.symm hfe, ite_true, ite_false, hf, he,
      zero_mul, add_zero, zero_add]
    push_cast
    simp only [← mul_assoc, mul_comm (a : ℂ) ((n : ℂ) + 1), mul_comm (b : ℂ) (n : ℂ)]
    have ha' : (a : ℂ) * (a : ℂ) = ((1 - q : ℝ) : ℂ) := by exact_mod_cast ha
    have hb' : (b : ℂ) * (b : ℂ) = (q : ℂ) := by exact_mod_cast hb
    rw [mul_assoc (n + 1 : ℂ) (a : ℂ) (a : ℂ), mul_assoc (n : ℂ) (b : ℂ) (b : ℂ), ha', hb']
    simp
    ring
  · change coherenceSq ψ = _
    have hzero (j : Fin (n + 1)) : expectation (WithLp.ofLp ψ) (fullC j) =
        if j = 0 then (b : ℂ) * (a : ℂ) else 0 := by
      have hff := fullC_eq_zero_of_row_occupied j (s := f) (t := f) rfl
      have hfe' := fullC_eq_zero_of_row_occupied j (s := f) (t := e) rfl
      rw [hexp, hff, hfe']
      by_cases hj : j = 0
      · subst j
        have hef : fullC (0 : Fin (n + 1)) e f = 1 := by
          simp [fullC_entry, e, f, filled, firstHole, prefixCount]
        have hee : fullC (0 : Fin (n + 1)) e e = 0 := by
          simp [fullC_entry, e, firstHole]
        simp [hef, hee]
      · have he : e j = true := by simp [e, firstHole, filled, Function.update_of_ne hj]
        rw [fullC_eq_zero_of_row_occupied j (s := e) (t := f) he,
          fullC_eq_zero_of_row_occupied j (s := e) (t := e) he]
        simp [hj]
    simp only [coherenceSq, hzero]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [Complex.normSq_mul, Complex.normSq_ofReal, ha, hb]
    · intro j _ hj
      simp [hj]
    · simp

/-- For every positive number of modes, the lower bound is attained by the
filled/one-hole superposition with hole probability `(c - d) / (2 * c)`. -/
theorem pureDeficit_minimum (n : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (hdc : d < c) :
    IsLeast (pureDeficit c d '' {ψ : State (n + 1) | ‖ψ‖ = 1})
      (-(c - d) ^ 2 / (4 * c)) := by
  let q := (c - d) / (2 * c)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hdc.le) (by positivity)
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    apply (div_le_iff₀ (by positivity : 0 < 2 * c)).2
    linarith
  obtain ⟨hnorm, hholes, hcoh⟩ := filledOneHoleState_moments n q hq hq1
  refine ⟨⟨filledOneHoleState n q, hnorm, ?_⟩, ?_⟩
  · rw [pureDeficit, hholes, hcoh]
    dsimp only [q]
    field_simp
    ring
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact pureDeficit_lower_bound c d hc hd ψ hψ

/-- The sharp minimum with the filled value and energy prefactor restored. -/
theorem filledDeficit_minimum (n : ℕ) (F K c d : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (hd : 0 ≤ d) (hdc : d < c) :
    IsLeast ((fun ψ => ((n + 1 : ℕ) : ℝ) * F + K * pureDeficit c d ψ) ''
      {ψ : State (n + 1) | ‖ψ‖ = 1}) (((n + 1 : ℕ) : ℝ) * F - K * ((c - d) ^ 2 / (4 * c))) := by
  obtain ⟨⟨ψ, hψ, hvalue⟩, _⟩ := pureDeficit_minimum n c d hc hd hdc
  refine ⟨⟨ψ, hψ, ?_⟩, ?_⟩
  · change pureDeficit c d ψ = _ at hvalue
    simp only [hvalue, neg_div, mul_neg, sub_eq_add_neg]
  · rintro _ ⟨φ, hφ, rfl⟩
    exact filledDeficit_lower_bound F K c d hK hc hd φ hφ

#print axioms coherence_number_bound
#print axioms pureDeficit_minimum
#print axioms filledDeficit_minimum

end D5.S3.Quantum.Semigroups.WuCARRankOneMinimum
