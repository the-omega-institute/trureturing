/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Improve the higher-order Hellinger guarantee for positively weighted exact qubit designs. -/

import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Design
import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Moments
import Mathlib.Analysis.Matrix.PosDef

open Matrix
open scoped BigOperators ComplexOrder

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

noncomputable def born (x : QubitVector) (w : ℝ) (ψ : QubitVector) : ℝ :=
  (trace (density x * effect w ψ)).re

noncomputable def infidelity (x y : QubitVector) : ℝ :=
  1 - (trace (density x * density y)).re

theorem effect_posSemidef {w : ℝ} (hw : 0 ≤ w) (ψ : QubitVector) :
    (effect w ψ).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star ψ
  apply h.smul
  positivity

theorem born_eq (x : QubitVector) (w : ℝ) (ψ : QubitVector) :
    born x w ψ = w * (2 * (trace (density x * density ψ)).re) := by
  unfold born effect
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

private theorem born_nonneg (x : QubitVector) {w : ℝ} (hw : 0 ≤ w) (ψ : QubitVector) :
    0 ≤ born x w ψ := by
  unfold born
  rw [trace_mul_comm, density, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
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
    let X := density x - density y
    let Y := density x + density y - 1
    let B := fun i => (trace (X * density (ψ i))).re
    let v := fun i => (trace (Y * density (ψ i))).re
    let ε := infidelity x y
    (∑ i, w i * B i ^ 2 = ε / 3) ∧
    (∑ i, w i * B i ^ 2 * v i = 0) ∧
    (∑ i, w i * B i ^ 2 * v i ^ 2 = ε * (1 - ε) / 15) ∧
    (∑ i, w i * B i ^ 4 = ε ^ 2 / 5) := by
  let X := density x - density y
  let Y := density x + density y - 1
  let P := fun i => density (ψ i)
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
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (h : density x = density y) :
    infidelity x y = 0 ∧
      hellingerSq (fun i => born x (w i) (ψ i)) (fun i => born y (w i) (ψ i)) = 0 := by
  refine ⟨equal_density_endpoint x y hx h, ?_⟩
  unfold born
  rw [h]
  exact equal_mass _

theorem qubit_design_hellinger {ι : Type*} [Fintype ι] {t : ℕ} (ht : 4 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (design : ExactQubitDesign t w ψ)
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    let ε := infidelity x y
    let H := hellingerSq (fun i => born x (w i) (ψ i)) (fun i => born y (w i) (ψ i))
    163 / 480 * ε ≤ H ∧ ε * (176 - 13 * ε) / 480 ≤ H := by
  by_cases heq : density x = density y
  · obtain ⟨hε, hH⟩ := equal_state_case w ψ x y hx heq
    dsimp only
    rw [hε, hH]
    norm_num
  let X := density x - density y
  let Y := density x + density y - 1
  let B := fun i => (trace (X * density (ψ i))).re
  let v := fun i => (trace (Y * density (ψ i))).re
  let ε := infidelity x y
  have coordinates (i : ι) :
      1 + v i + B i = 2 * (trace (density x * density (ψ i))).re ∧
      1 + v i - B i = 2 * (trace (density y * density (ψ i))).re :=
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
  have heps := trace_density_range x y hx hy
  have hεlo : 0 ≤ ε := sub_nonneg.mpr heps.2
  have hεhi : ε ≤ 1 := sub_le_self _ heps.1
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
  have hu := improved_of_moments ε hεlo hεhi w v B
    (fun i => (design.positive i).le) hp' hq' ha h₂ h₃ h₂₂ h₄
  rw [eqp, eqq] at hl hu
  exact ⟨hu, hl⟩

theorem orthogonal_state_case {ι : Type*} [Fintype ι] {t : ℕ} (ht : 4 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (design : ExactQubitDesign t w ψ)
    (x y : QubitVector) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = 0) :
    infidelity x y = 1 ∧
      163 / 480 ≤ hellingerSq (fun i => born x (w i) (ψ i)) (fun i => born y (w i) (ψ i)) := by
  have h : infidelity x y = 1 := by
    unfold infidelity
    rw [trace_density_mul, hxy]
    simp
  have hl := (qubit_design_hellinger ht design x y hx hy).1
  change 163 / 480 * infidelity x y ≤ _ at hl
  rw [h, mul_one] at hl
  exact ⟨h, hl⟩

private theorem coefficient_gap : (163 / 480 : ℝ) = 1 / 3 + 1 / 160 := by norm_num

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
  rw [← coefficient_gap]
  have hone : 1 ≤ t := le_trans (by decide : 1 ≤ 4) hfour
  exact ⟨(qubit_design_hellinger hfour design x y hx hy).1,
    born_sum hone design x hx, born_sum hone design y hy⟩

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
