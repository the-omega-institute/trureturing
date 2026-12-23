/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Improve the higher-order Hellinger guarantee for positively weighted exact qubit designs. -/

import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Moments
import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Scalar
import Mathlib.Analysis.Matrix.PosDef

/-! Exact projective qubit designs and Hellinger separation for their single-copy POVMs. -/

open Matrix
open D5.S3.TotalVariation.Hellinger (hellingerSq hellinger_sq_self)
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity)
open scoped BigOperators ComplexOrder

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

/-- Matrix of the tensor power in the basis of qubit words. -/
noncomputable def tensorPower (n : ℕ) (P : QubitMatrix) : TensorMatrix n :=
  Matrix.of fun u v => ∏ j : Fin n, P (u j) (v j)

/-- Eq. (2) in dimension two, with symmetric-subspace dimension n + 1. -/
structure ExactQubitDesign {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ)
    (ψ : ι → QubitVector) : Prop where
  positive : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  unit : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1
  moment : ∀ n, 1 ≤ n → n ≤ t →
    (∑ i, (w i : ℂ) • tensorPower n (rankOneDensity (ψ i))) =
      ((n + 1 : ℕ) : ℂ)⁻¹ • symmetricProjector n

private theorem tensorPower_four (P : QubitMatrix) (u v : FourWord) :
    tensorPower 4 P (wordFn u) (wordFn v) = fourTensor P P P P u v := by
  simp only [tensorPower, Matrix.of_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
    mul_one, wordFn, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rfl

private theorem design_four {ι : Type*} [Fintype ι] {t : ℕ} (ht : 4 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (h : ExactQubitDesign t w ψ) :
    (∑ i, (w i : ℂ) • fourTensor (rankOneDensity (ψ i)) (rankOneDensity (ψ i))
      (rankOneDensity (ψ i)) (rankOneDensity (ψ i))) = (5 : ℂ)⁻¹ • symmetricProjector4 := by
  ext u v
  have fourthMoment := h.moment 4 (by decide : 1 ≤ 4) ht
  have hentry := congrArg (fun M : TensorMatrix 4 => M (wordFn u) (wordFn v)) fourthMoment
  simpa only [Matrix.sum_apply, Matrix.smul_apply, tensorPower_four, symmetricProjector4, Matrix.of_apply,
    Nat.reduceAdd, Nat.cast_ofNat] using hentry

/-- The single-copy effect d w_i φ_i for d = 2. -/
noncomputable def effect (w : ℝ) (ψ : QubitVector) : QubitMatrix :=
  ((2 * w : ℝ) : ℂ) • rankOneDensity ψ

theorem design_effects_sum {ι : Type*} [Fintype ι] {t : ℕ} (ht : 1 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (h : ExactQubitDesign t w ψ) :
    ∑ i, effect (w i) (ψ i) = 1 := by
  have hentry (a b : Fin 2) := congrArg (fun M : TensorMatrix 1 =>
    M (fun _ => a) (fun _ => b)) (h.moment 1 le_rfl ht)
  have hone (a b : Fin 2) :
      symmetricProjector 1 (fun _ => a) (fun _ => b) = (1 : QubitMatrix) a b := by
    have heq : ((fun _ : Fin 1 => b) : Word 1) = (fun _ => a) ↔ a = b := by
      constructor
      · intro e
        exact (congrFun e 0).symm
      · intro e
        rw [e]
    by_cases hab : a = b <;> simp [symmetricProjector, Function.comp_def, heq, Matrix.one_apply, hab]
  ext a b
  have hsum : (∑ i, (w i : ℂ) * rankOneDensity (ψ i) a b) = 2⁻¹ * (1 : QubitMatrix) a b := by
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPower, Fin.prod_univ_one, hone]
      using hentry a b
  simp only [effect, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_assoc, ← Finset.mul_sum, hsum]
  norm_num [← mul_assoc]

noncomputable def born (x : QubitVector) (w : ℝ) (ψ : QubitVector) : ℝ :=
  (trace (rankOneDensity x * effect w ψ)).re

noncomputable def infidelity (x y : QubitVector) : ℝ :=
  1 - (trace (rankOneDensity x * rankOneDensity y)).re

theorem effect_posSemidef {w : ℝ} (hw : 0 ≤ w) (ψ : QubitVector) :
    (effect w ψ).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star ψ
  apply h.smul
  positivity

theorem born_eq (x : QubitVector) (w : ℝ) (ψ : QubitVector) :
    born x w ψ = w * (2 * (trace (rankOneDensity x * rankOneDensity ψ)).re) := by
  unfold born effect
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

private theorem born_nonneg (x : QubitVector) {w : ℝ} (hw : 0 ≤ w) (ψ : QubitVector) :
    0 ≤ born x w ψ := by
  unfold born
  rw [trace_mul_comm, rankOneDensity, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact (effect_posSemidef hw ψ).re_dotProduct_nonneg x

theorem born_sum {ι : Type*} [Fintype ι] {t : ℕ} (ht : 1 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (design : ExactQubitDesign t w ψ)
    (x : QubitVector) (hx : star x ⬝ᵥ x = 1) :
    ∑ i, born x (w i) (ψ i) = 1 := by
  simp only [born]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, design_effects_sum ht design,
    mul_one, density_trace x hx, Complex.one_re]

theorem overlap_moments {ι : Type*} [Fintype ι] {t : ℕ} (ht : 4 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (design : ExactQubitDesign t w ψ)
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    let X := rankOneDensity x - rankOneDensity y
    let Y := rankOneDensity x + rankOneDensity y - 1
    let B := fun i => (trace (X * rankOneDensity (ψ i))).re
    let v := fun i => (trace (Y * rankOneDensity (ψ i))).re
    let ε := infidelity x y
    (∑ i, w i * B i ^ 2 = ε / 3) ∧
    (∑ i, w i * B i ^ 2 * v i = 0) ∧
    (∑ i, w i * B i ^ 2 * v i ^ 2 = ε * (1 - ε) / 15) ∧
    (∑ i, w i * B i ^ 4 = ε ^ 2 / 5) := by
  let X := rankOneDensity x - rankOneDensity y
  let Y := rankOneDensity x + rankOneDensity y - 1
  let P := fun i => rankOneDensity (ψ i)
  let B := fun i => (trace (X * P i)).re
  let v := fun i => (trace (Y * P i)).re
  let ε := infidelity x y
  change (∑ i, w i * B i ^ 2 = ε / 3) ∧
    (∑ i, w i * B i ^ 2 * v i = 0) ∧
    (∑ i, w i * B i ^ 2 * v i ^ 2 = ε * (1 - ε) / 15) ∧
    (∑ i, w i * B i ^ 4 = ε ^ 2 / 5)
  have algebra := qubit_state_algebra x y hx hy
  change trace X = 0 ∧ trace Y = 0 ∧
    X * X = (ε : ℂ) • (1 : QubitMatrix) ∧
    Y * Y = ((1 - ε : ℝ) : ℂ) • (1 : QubitMatrix) ∧ X * Y = -(Y * X) at algebra
  obtain ⟨hX, hY, hXX, hYY, hXY⟩ := algebra
  have htx : trace (X * X) = 2 * (ε : ℂ) := by
    rw [hXX, trace_smul, trace_identity_qubit, smul_eq_mul, mul_comm]
  have hty : trace (Y * Y) = 2 * ((1 - ε : ℝ) : ℂ) := by
    rw [hYY, trace_smul, trace_identity_qubit, smul_eq_mul, mul_comm]
  have htxy : trace (X * Y) = 0 := by
    have h := congrArg Matrix.trace hXY
    rw [trace_neg, trace_mul_comm Y X] at h
    linear_combination h / 2
  have hB (i : ι) : trace (X * P i) = (B i : ℂ) := by
    simp only [X, P, B, sub_mul, trace_sub, Complex.sub_re, Complex.ofReal_sub, trace_density_real]
  have hv (i : ι) : trace (Y * P i) = (v i : ℂ) := by
    simp only [Y, P, v, add_mul, sub_mul, one_mul, trace_sub, trace_add,
      density_trace _ (design.unit i), Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, trace_density_real]
  have h1 (i : ι) : trace ((1 : QubitMatrix) * P i) = 1 := by
    simpa only [one_mul] using density_trace (ψ i) (design.unit i)
  have tensor := design_four ht design
  have m2 := contraction4 w P X X 1 1 tensor
  have m3 := contraction4 w P X X Y 1 tensor
  have m22 := contraction4 w P X X Y Y tensor
  have m4 := contraction4 w P X X X X tensor
  change _ = contract X X 1 1 at m2
  change _ = contract X X Y 1 at m3
  change _ = contract X X Y Y at m22
  change _ = contract X X X X at m4
  rw [contract_second X hX, htx] at m2
  rw [contract_third X Y hX hY] at m3
  rw [contract_mixed_fourth X Y hX hY, htx, hty, htxy] at m22
  rw [contract_fourth X hX, htx] at m4
  simp only [hB, hv, h1, mul_one] at m2 m3 m22 m4
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    push_cast
    convert m2 using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  · apply Complex.ofReal_injective
    push_cast
    convert m3 using 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · apply Complex.ofReal_injective
    push_cast
    convert m22 using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
  · apply Complex.ofReal_injective
    push_cast
    convert m4 using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

theorem equal_state_case {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → QubitVector)
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (h : rankOneDensity x = rankOneDensity y) :
    infidelity x y = 0 ∧
      hellingerSq (fun i => born x (w i) (ψ i)) (fun i => born y (w i) (ψ i)) = 0 := by
  refine ⟨equal_density_endpoint x y hx h, ?_⟩
  unfold born
  rw [h]
  exact hellinger_sq_self _

private theorem hellinger_polynomial {ι : Type*} [Fintype ι] {t : ℕ} (ht : 4 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (design : ExactQubitDesign t w ψ)
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    let ε := infidelity x y
    let H := hellingerSq (fun i => born x (w i) (ψ i)) (fun i => born y (w i) (ψ i))
    ε * (176 - 13 * ε) / 480 ≤ H := by
  by_cases heq : rankOneDensity x = rankOneDensity y
  · obtain ⟨hε, hH⟩ := equal_state_case w ψ x y hx heq
    dsimp only
    rw [hε, hH]
    norm_num
  let X := rankOneDensity x - rankOneDensity y
  let Y := rankOneDensity x + rankOneDensity y - 1
  let B := fun i => (trace (X * rankOneDensity (ψ i))).re
  let v := fun i => (trace (Y * rankOneDensity (ψ i))).re
  let ε := infidelity x y
  have coordinates (i : ι) :
      1 + v i + B i = 2 * (trace (rankOneDensity x * rankOneDensity (ψ i))).re ∧
      1 + v i - B i = 2 * (trace (rankOneDensity y * rankOneDensity (ψ i))).re :=
    born_coordinates x y (ψ i) (design.unit i)
  have hp i := (trace_density_range x (ψ i) hx (design.unit i))
  have hq i := (trace_density_range y (ψ i) hy (design.unit i))
  have hp' (i : ι) : 0 ≤ 1 + v i + B i := by
    have h := born_nonneg x (design.positive i).le (ψ i)
    rw [born_eq, ← (coordinates i).1] at h
    exact nonneg_of_mul_nonneg_right h (design.positive i)
  have hq' (i : ι) : 0 ≤ 1 + v i - B i := by
    have h := born_nonneg y (design.positive i).le (ψ i)
    rw [born_eq, ← (coordinates i).2] at h
    exact nonneg_of_mul_nonneg_right h (design.positive i)
  have ha (i : ι) : 1 + v i ≤ 2 := by
    linarith only [(coordinates i).1, (coordinates i).2, (hp i).2, (hq i).2]
  have hm := overlap_moments ht design x y hx hy
  change (∑ i, w i * B i ^ 2 = ε / 3) ∧
    (∑ i, w i * B i ^ 2 * v i = 0) ∧
    (∑ i, w i * B i ^ 2 * v i ^ 2 = ε * (1 - ε) / 15) ∧
    (∑ i, w i * B i ^ 4 = ε ^ 2 / 5) at hm
  obtain ⟨h₂, h₃, h₂₂, h₄⟩ := hm
  have eqp : (fun i => w i * (1 + v i + B i)) = fun i => born x (w i) (ψ i) := by
    funext i
    rw [(coordinates i).1, born_eq]
  have eqq : (fun i => w i * (1 + v i - B i)) = fun i => born y (w i) (ψ i) := by
    funext i
    rw [(coordinates i).2, born_eq]
  have hl := lower_of_moments ε w v B (fun i => (design.positive i).le) hp' hq' ha h₂ h₃ h₂₂ h₄
  rwa [eqp, eqq] at hl

theorem qubit_design_hellinger {ι : Type*} [Fintype ι] {t : ℕ} (ht : 4 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (design : ExactQubitDesign t w ψ)
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    let ε := infidelity x y
    let H := hellingerSq (fun i => born x (w i) (ψ i)) (fun i => born y (w i) (ψ i))
    163 / 480 * ε ≤ H ∧ ε * (176 - 13 * ε) / 480 ≤ H := by
  have hp := hellinger_polynomial ht design x y hx hy
  have hoverlap := trace_density_range x y hx hy
  have hεlo : 0 ≤ infidelity x y := sub_nonneg.mpr hoverlap.2
  have hεhi : infidelity x y ≤ 1 := sub_le_self _ hoverlap.1
  refine ⟨le_trans ?_ hp, hp⟩
  nlinarith only [mul_nonneg hεlo (sub_nonneg.mpr hεhi)]

/-- Proposition 13's higher-order qubit range lies inside the degree-four bound. -/
theorem higher_order_guarantee {ι : Type*} [Fintype ι] {k t : ℕ}
    (hk : 3 ≤ k) (ht : 2 * k - 1 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (design : ExactQubitDesign t w ψ)
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    (1 / 3 + 1 / 160 : ℝ) * infidelity x y ≤
      hellingerSq (fun i => born x (w i) (ψ i)) (fun i => born y (w i) (ψ i)) ∧
    (∑ i, born x (w i) (ψ i)) = 1 ∧ (∑ i, born y (w i) (ψ i)) = 1 := by
  have hfour : 4 ≤ t := calc
    4 ≤ 2 * k - 1 := by omega
    _ ≤ t := ht
  have hone : 1 ≤ t := le_trans (by decide : 1 ≤ 4) hfour
  have hp := hellinger_polynomial hfour design x y hx hy
  have hoverlap := trace_density_range x y hx hy
  have hεlo : 0 ≤ infidelity x y := sub_nonneg.mpr hoverlap.2
  have hεhi : infidelity x y ≤ 1 := sub_le_self _ hoverlap.1
  refine ⟨le_trans ?_ hp, born_sum hone design x hx, born_sum hone design y hy⟩
  nlinarith only [mul_nonneg hεlo (sub_nonneg.mpr hεhi)]

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
