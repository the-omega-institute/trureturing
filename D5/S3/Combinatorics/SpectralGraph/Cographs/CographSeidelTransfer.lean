/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Composition and near-edge terminal values for the C-graph Seidel transfer. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The scalar Seidel transfer for C-graphs -/

namespace D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer

noncomputable section

/-- A pair of real transfer coordinates. -/
abbrev State := ℝ × ℝ
/-- The clique and independent block sizes in one transfer step. -/
abbrev BlockPair := ℕ × ℕ

/-- The coefficient of the first coordinate update. -/
def upper (μ : ℝ) (p : ℕ) : ℝ := 2 * p / (μ - 1 + 2 * p)
/-- The coefficient of the second coordinate update. -/
def lower (μ : ℝ) (q : ℕ) : ℝ := 2 * q / (μ + 1 - 2 * q)

/-- The two block equations, written before dividing by their coefficients. -/
def Step (μ : ℝ) (p q : ℕ) (s z : State) : Prop :=
  (μ - 1 + 2 * p) * (s.1 - z.1) = 2 * p * s.2 ∧
  (μ + 1 - 2 * q) * (z.2 - s.2) = 2 * q * z.1

/-- A sequence of paired block updates from an initial to a final state. -/
inductive Transfer (μ : ℝ) : List BlockPair → State → State → Prop
  | nil (s) : Transfer μ [] s s
  | cons {p q ps s m z} : Step μ p q s m → Transfer μ ps m z →
      Transfer μ ((p, q) :: ps) s z

/-- Concatenated updates factor through an intermediate state. -/
theorem transfer_append {μ : ℝ} {ps qs : List BlockPair} {s z : State} :
    Transfer μ (ps ++ qs) s z ↔ ∃ m, Transfer μ ps s m ∧ Transfer μ qs m z := by
  induction ps generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨s, .nil s, h⟩
    · rintro ⟨m, h, hz⟩
      cases h
      exact hz
  | cons pq ps ih =>
    obtain ⟨p, q⟩ := pq
    constructor
    · intro h
      cases h with
      | cons hs ht =>
        obtain ⟨m, hm, hz⟩ := ih.mp ht
        exact ⟨m, .cons hs hm, hz⟩
    · rintro ⟨m, hm, hz⟩
      cases hm with
      | cons hs ht =>
        exact .cons hs (ih.mpr ⟨m, ht, hz⟩)

private def singletonNext (μ : ℝ) (s : State) : State :=
  let w := s.1 - upper μ 1 * s.2
  (w, s.2 + lower μ 1 * w)

private theorem singleton_step {μ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1) (s : State) :
    Step μ 1 1 s (singletonNext μ s) := by
  have h₁' : μ - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have h₂' : μ + 1 ≠ 0 := by intro h; exact h₂ (by linarith)
  constructor <;> norm_num [singletonNext, upper, lower]
  · rw [show μ - 1 + 2 = μ + 1 by ring]
    field_simp [h₂']
  · rw [show μ + 1 - 2 = μ - 1 by ring, show μ - 1 + 2 = μ + 1 by ring]
    field_simp [h₁', h₂']

private def orbit (μ : ℝ) (s : State) : ℕ → State
  | 0 => s
  | k + 1 => singletonNext μ (orbit μ s k)

private theorem orbit_transfer {μ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1)
    (s : State) (k : ℕ) :
    Transfer μ (List.replicate k ((1, 1) : BlockPair)) s (orbit μ s k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_add]
    exact transfer_append.mpr ⟨_, ih, .cons (singleton_step h₁ h₂ _) (.nil _)⟩

private abbrev stateSum (s : State) : ℝ := s.1 + s.2

private theorem singleton_sum_recur (μ : ℝ) (s : State) :
    stateSum (singletonNext μ (singletonNext μ s)) =
      (2 - upper μ 1 * lower μ 1) * stateSum (singletonNext μ s) - stateSum s := by
  dsimp [singletonNext]
  ring

private theorem singleton_sum_first {μ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1) :
    stateSum (singletonNext μ (1, 1)) = 2 := by
  have h₁' : μ - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have h₂' : μ + 1 ≠ 0 := by intro h; exact h₂ (by linarith)
  norm_num [singletonNext, upper, lower]
  rw [show μ - 1 + 2 = μ + 1 by ring, show μ + 1 - 2 = μ - 1 by ring]
  field_simp [h₁', h₂']
  ring

private theorem orbit_cos {μ θ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1)
    (hcos : 2 - upper μ 1 * lower μ 1 = 2 * Real.cos θ) (hd : Real.cos (θ / 2) ≠ 0) :
    ∀ k : ℕ, stateSum (orbit μ (1, 1) k) =
      2 * Real.cos (((k : ℝ) - 1 / 2) * θ) / Real.cos (θ / 2)
  | 0 => by
    norm_num [orbit]
    rw [show (1 / 2) * θ = θ / 2 by ring]
    field_simp
  | 1 => by
    simp only [orbit, singleton_sum_first h₁ h₂, Nat.cast_one]
    rw [show (1 - 1 / 2) * θ = θ / 2 by ring]
    field_simp
  | k + 2 => by
    change stateSum (singletonNext μ (singletonNext μ (orbit μ (1, 1) k))) = _
    rw [singleton_sum_recur, hcos]
    change 2 * Real.cos θ * stateSum (orbit μ (1, 1) (k+1)) -
      stateSum (orbit μ (1, 1) k) = _
    rw [orbit_cos h₁ h₂ hcos hd (k+1), orbit_cos h₁ h₂ hcos hd k]
    push_cast
    let x := ((k : ℝ) + 1 - 1 / 2) * θ
    rw [show ((k : ℝ) - 1 / 2) * θ = x - θ by dsimp [x]; ring,
      show ((k : ℝ) + 2 - 1 / 2) * θ = x + θ by dsimp [x]; ring]
    rw [Real.cos_add, Real.cos_sub]
    ring

private def theta (k : ℕ) : ℝ := Real.pi / (2 * (k : ℝ) + 3)

private def edgeValue (k : ℕ) : ℝ :=
  Real.sqrt (1 + (Real.cos (theta k) ^ 2)⁻¹)

private theorem theta_bounds (k : ℕ) : 0 < theta k ∧ theta k < Real.pi / 2 := by
  have h : (0 : ℝ) ≤ k := by positivity
  have hden : 0 < 2 * (k : ℝ) + 3 := by positivity
  refine ⟨div_pos Real.pi_pos hden, (div_lt_iff₀ hden).2 ?_⟩
  have hp := mul_nonneg h Real.pi_pos.le
  nlinarith [Real.pi_pos]

private theorem edgeValue_gt (k : ℕ) : Real.sqrt 2 < edgeValue k := by
  obtain ⟨hθ, hθ'⟩ := theta_bounds k
  have hc := Real.cos_pos_of_mem_Ioo (x := theta k) ⟨by linarith [Real.pi_pos], hθ'⟩
  have hc' : Real.cos (theta k) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (le_refl 0)
      (by linarith [Real.pi_pos] : theta k ≤ Real.pi) hθ
  have hcs : Real.cos (theta k) ^ 2 < 1 := by nlinarith [sq_nonneg (Real.cos (theta k) - 1)]
  have hsq : 0 < Real.cos (theta k) ^ 2 := by positivity
  have hi : 1 < (Real.cos (theta k) ^ 2)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hsq).2 (by linarith)
  exact Real.sqrt_lt_sqrt (by norm_num) (show 2 < 1 + (Real.cos (theta k) ^ 2)⁻¹ by linarith)

private theorem edgeValue_terminal (k : ℕ) :
    stateSum (orbit (edgeValue k) (1, 1) (k + 2)) = 0 := by
  let μ := edgeValue k
  let θ := theta k
  have hμ : 1 < μ := Real.one_lt_sqrt_two.trans (edgeValue_gt k)
  obtain ⟨hθ, hθ'⟩ := theta_bounds k
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩
  have hsq : μ ^ 2 - 1 = (Real.cos θ ^ 2)⁻¹ := by
    dsimp [μ, edgeValue, θ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have ht : 2 - upper μ 1 * lower μ 1 = 2 * Real.cos (Real.pi - 2 * θ) := by
    have h₁ : μ + 1 ≠ 0 := by linarith
    have h₂ : μ - 1 ≠ 0 := by linarith
    have hprod : (μ + 1) * (μ - 1) = (Real.cos θ ^ 2)⁻¹ := by
      linear_combination hsq
    norm_num [upper, lower]
    rw [show μ - 1 + 2 = μ + 1 by ring, show μ + 1 - 2 = μ - 1 by ring,
      div_mul_div_comm, hprod, div_inv_eq_mul, Real.cos_two_mul]
    ring
  have hd : Real.cos ((Real.pi - 2 * θ) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  rw [orbit_cos hμ.ne' (by linarith) ht hd]
  have hden : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  have he : (2 * (k : ℝ) + 3) * θ = Real.pi := by
    dsimp [θ, theta]
    field_simp
  have hangle : (((k + 2 : ℕ) : ℝ) - 1 / 2) * (Real.pi - 2 * θ) =
      Real.pi / 2 + k * Real.pi := by
    push_cast
    linear_combination -he
  rw [hangle, Real.cos_add_nat_mul_pi]
  simp

private theorem edgeValue_limit :
    Filter.Tendsto edgeValue Filter.atTop (nhds (Real.sqrt 2)) := by
  have hinv := (tendsto_mul_add_inv_atTop_nhds_zero 2 3 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hθ : Filter.Tendsto theta Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun k : ℕ => Real.pi / (2 * (k : ℝ) + 3)) _ _
    simpa [div_eq_mul_inv, Function.comp_def] using hinv.const_mul Real.pi
  have hc : Filter.Tendsto (fun k => Real.cos (theta k) ^ 2) Filter.atTop (nhds 1) := by
    simpa using (Real.continuous_cos.continuousAt.tendsto.comp hθ).pow 2
  have hi : Filter.Tendsto (fun k => 1 + (Real.cos (theta k) ^ 2)⁻¹)
      Filter.atTop (nhds 2) := by
    convert (hc.inv₀ (by norm_num)).const_add (1 : ℝ) using 1
    norm_num
  exact hi.sqrt

/-- Parameters admitting a zero terminal sum from (1,1) after `k` singleton pairs. -/
def singletonParameters (k : ℕ) : Set ℝ :=
  {μ | ∃ z, Transfer μ (List.replicate k ((1, 1) : BlockPair)) (1, 1) z ∧ z.1 + z.2 = 0}

/-- Singleton transfers terminate at parameters arbitrarily close above √2. -/
theorem singleton_near_edge (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ μ : ℝ, Real.sqrt 2 < μ ∧ μ < Real.sqrt 2 + ε ∧
      μ ∈ singletonParameters k := by
  have h := edgeValue_limit.eventually (gt_mem_nhds (show Real.sqrt 2 < Real.sqrt 2 + ε by linarith))
  obtain ⟨k, hk⟩ := h.exists
  let μ := edgeValue k
  have hμ : 1 < μ := Real.one_lt_sqrt_two.trans (edgeValue_gt k)
  refine ⟨k + 2, by omega, μ, edgeValue_gt k, hk, orbit μ (1, 1) (k + 2), ?_, ?_⟩
  · exact orbit_transfer hμ.ne' (by linarith) _ _
  · exact edgeValue_terminal k

end

end D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer
