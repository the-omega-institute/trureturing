/- GID: D5/S3/Quantum/Recovery/Repetition/InverseCompatibility
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Repetition/InverseCompatibility
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Exact joint inverse for repetition syndrome moments and signed logical coherence. -/

import D5.S3.Quantum.Recovery.OrthogonalSyndromeDecoding

/-!
# Exact inverse compatibility for three-qubit repetition

The labelled parity moments and the signed unconditional channel share one
triple of physical angles. The singular cases are attained by explicit
quadratic roots and the two signs of the resulting sine product.
-/

noncomputable section

namespace D5.S3.Quantum.Recovery.Repetition.InverseCompatibility

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- The signed logical parameters and the labelled moments share one triple
of cosines and one triple of signed sines. -/
def Compatible (m12 m13 m23 τ κ : ℝ) : Prop :=
  ∃ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
    x₁ ∈ Set.Icc 0 1 ∧ x₂ ∈ Set.Icc 0 1 ∧ x₃ ∈ Set.Icc 0 1 ∧
    x₁ * x₂ = m12 ∧ x₁ * x₃ = m13 ∧ x₂ * x₃ = m23 ∧
    y₁ ^ 2 = 1 - x₁ ^ 2 ∧ y₂ ^ 2 = 1 - x₂ ^ 2 ∧ y₃ ^ 2 = 1 - x₃ ^ 2 ∧
    τ = (x₁ + x₂ + x₃ - x₁ * x₂ * x₃) / 2 ∧ 4 * κ = -(y₁ * y₂ * y₃)

/-- In the positive sector the three labelled products fix the three cosines. -/
def PositiveFiber (m12 m13 m23 τ κ : ℝ) : Prop :=
  0 < m12 ∧ 0 < m13 ∧ 0 < m23 ∧
    let x₁ := Real.sqrt (m12 * m13 / m23)
    let x₂ := Real.sqrt (m12 * m23 / m13)
    let x₃ := Real.sqrt (m13 * m23 / m12)
    x₁ ≤ 1 ∧ x₂ ≤ 1 ∧ x₃ ≤ 1 ∧
      τ = (x₁ + x₂ + x₃ - x₁ * x₂ * x₃) / 2 ∧
      16 * κ ^ 2 = (1 - x₁ ^ 2) * (1 - x₂ ^ 2) * (1 - x₃ ^ 2)

/-- When one cosine vanishes, the other two have product `a` and sum `2 * τ`. -/
def SingularFiber (a τ κ : ℝ) : Prop :=
  a ∈ Set.Icc 0 1 ∧ τ ∈ Set.Icc (Real.sqrt a) ((1 + a) / 2) ∧
    16 * κ ^ 2 + 4 * τ ^ 2 = (1 + a) ^ 2

/-- The inverse cases, retaining the labels of the syndrome moments. -/
def InverseCases (m12 m13 m23 τ κ : ℝ) : Prop :=
  PositiveFiber m12 m13 m23 τ κ ∨
  (0 < m12 ∧ m13 = 0 ∧ m23 = 0 ∧ SingularFiber m12 τ κ) ∨
  (0 < m13 ∧ m12 = 0 ∧ m23 = 0 ∧ SingularFiber m13 τ κ) ∨
  (0 < m23 ∧ m12 = 0 ∧ m13 = 0 ∧ SingularFiber m23 τ κ) ∨
  (m12 = 0 ∧ m13 = 0 ∧ m23 = 0 ∧ SingularFiber 0 τ κ)

private theorem one_sub_sq_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ 1 - x ^ 2 := by
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

private theorem signed_sines {x₁ x₂ x₃ κ : ℝ}
    (h₁ : x₁ ∈ Set.Icc 0 1) (h₂ : x₂ ∈ Set.Icc 0 1) (h₃ : x₃ ∈ Set.Icc 0 1)
    (hκ : 16 * κ ^ 2 = (1 - x₁ ^ 2) * (1 - x₂ ^ 2) * (1 - x₃ ^ 2)) :
    ∃ y₁ y₂ y₃ : ℝ, y₁ ^ 2 = 1 - x₁ ^ 2 ∧ y₂ ^ 2 = 1 - x₂ ^ 2 ∧
      y₃ ^ 2 = 1 - x₃ ^ 2 ∧ 4 * κ = -(y₁ * y₂ * y₃) := by
  let s₁ := Real.sqrt (1 - x₁ ^ 2)
  let s₂ := Real.sqrt (1 - x₂ ^ 2)
  let s₃ := Real.sqrt (1 - x₃ ^ 2)
  have hs₁ : s₁ ^ 2 = 1 - x₁ ^ 2 := Real.sq_sqrt (one_sub_sq_nonneg h₁)
  have hs₂ : s₂ ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (one_sub_sq_nonneg h₂)
  have hs₃ : s₃ ^ 2 = 1 - x₃ ^ 2 := Real.sq_sqrt (one_sub_sq_nonneg h₃)
  have hs : (4 * κ) ^ 2 = (s₁ * s₂ * s₃) ^ 2 := by
    rw [mul_pow, mul_pow (s₁ * s₂), mul_pow s₁, hs₁, hs₂, hs₃]
    norm_num
    exact hκ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hn
  · exact ⟨-s₁, s₂, s₃, by simpa using hs₁, hs₂, hs₃, by simpa using hp⟩
  · exact ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hn⟩

private theorem coherence_square {x₁ x₂ x₃ y₁ y₂ y₃ κ : ℝ}
    (h₁ : y₁ ^ 2 = 1 - x₁ ^ 2) (h₂ : y₂ ^ 2 = 1 - x₂ ^ 2)
    (h₃ : y₃ ^ 2 = 1 - x₃ ^ 2) (hκ : 4 * κ = -(y₁ * y₂ * y₃)) :
    16 * κ ^ 2 = (1 - x₁ ^ 2) * (1 - x₂ ^ 2) * (1 - x₃ ^ 2) := by
  calc
    16 * κ ^ 2 = (4 * κ) ^ 2 := by ring
    _ = y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2 := by rw [hκ]; ring
    _ = _ := by rw [h₁, h₂, h₃]

private theorem reconstruct {x y z : ℝ} (hx : 0 ≤ x) (hy : y ≠ 0) (hz : z ≠ 0) :
    Real.sqrt ((x * y) * (x * z) / (y * z)) = x := by
  have h : (x * y) * (x * z) / (y * z) = x ^ 2 := by
    field_simp
  rw [h, Real.sqrt_sq hx]

private theorem reconstructed_product {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sqrt (a * b / c) * Real.sqrt (a * c / b) = a := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ a * b / c)]
  have h : a * b / c * (a * c / b) = a ^ 2 := by
    field_simp
  rw [h, Real.sqrt_sq ha.le]

private theorem singular_forward {x y τ κ : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hτ : τ = (x + y) / 2) (hκ : 16 * κ ^ 2 = (1 - x ^ 2) * (1 - y ^ 2)) :
    SingularFiber (x * y) τ κ := by
  have ha : 0 ≤ x * y := mul_nonneg hx.1 hy.1
  have hτ₀ : 0 ≤ τ := by linarith [hx.1, hy.1]
  have ham : Real.sqrt (x * y) ≤ τ := by
    rw [← Real.sqrt_sq hτ₀]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - y)])
  have ha₁ : x * y ≤ 1 := (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa using hy.2)
  refine ⟨⟨ha, ha₁⟩, ⟨ham, ?_⟩, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
  · rw [hκ, hτ]
    ring

private theorem roots_in_unit {a τ : ℝ} (ha : a ∈ Set.Icc 0 1) :
    (τ - Real.sqrt (τ ^ 2 - a) ∈ Set.Icc 0 1 ∧
      τ + Real.sqrt (τ ^ 2 - a) ∈ Set.Icc 0 1 ∧ a ≤ τ ^ 2) ↔
    τ ∈ Set.Icc (Real.sqrt a) ((1 + a) / 2) := by
  let d := Real.sqrt (τ ^ 2 - a)
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  have ha₂ := Real.sq_sqrt ha.1
  constructor
  · rintro ⟨hl, hu, hdisc⟩
    have hd₂ : d ^ 2 = τ ^ 2 - a := Real.sq_sqrt (sub_nonneg.mpr hdisc)
    have ht₀ : 0 ≤ τ := by linarith [hl.1]
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq ht₀]
      exact Real.sqrt_le_sqrt hdisc
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hu.2)]
  · intro ht
    have ht₀ : 0 ≤ τ := (Real.sqrt_nonneg a).trans ht.1
    have ht₁ : τ ≤ 1 := by linarith [ht.2, ha.2]
    have hdisc : a ≤ τ ^ 2 := by
      rw [← ha₂]
      gcongr
      exact ht.1
    have hdl : d ≤ τ := by
      dsimp [d]
      exact (Real.sqrt_le_sqrt (sub_le_self _ ha.1)).trans_eq (Real.sqrt_sq ht₀)
    have hdu : d ≤ 1 - τ := by
      dsimp [d]
      exact (Real.sqrt_le_sqrt (by nlinarith [ht.2] : τ ^ 2 - a ≤ (1 - τ) ^ 2)).trans_eq
        (Real.sqrt_sq (sub_nonneg.mpr ht₁))
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hdisc⟩

private theorem singular_attained {a τ κ : ℝ} (h : SingularFiber a τ κ) :
    ∃ x y : ℝ, x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧
      x * y = a ∧ τ = (x + y) / 2 ∧ 16 * κ ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := by
  obtain ⟨ha, ht, he⟩ := h
  obtain ⟨hx, hy, hd⟩ := (roots_in_unit ha).mpr ht
  let d := Real.sqrt (τ ^ 2 - a)
  let x := τ - d
  let y := τ + d
  have hd₂ : d ^ 2 = τ ^ 2 - a := Real.sq_sqrt (sub_nonneg.mpr hd)
  have hp : x * y = a := by dsimp [x, y]; nlinarith
  have hs : x + y = 2 * τ := by dsimp [x, y]; ring
  refine ⟨x, y, hx, hy, hp, by linarith, ?_⟩
  calc
    16 * κ ^ 2 = (1 + a) ^ 2 - (2 * τ) ^ 2 := by linarith
    _ = (1 - x ^ 2) * (1 - y ^ 2) := by rw [← hp, ← hs]; ring

private theorem axis_cases {a τ κ : ℝ} (h : SingularFiber a τ κ) :
    InverseCases a 0 0 τ κ ∧ InverseCases 0 a 0 τ κ ∧ InverseCases 0 0 a τ κ := by
  rcases eq_or_lt_of_le h.1.1 with hz | hp
  · subst a
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩)))⟩
  · exact ⟨Or.inr (Or.inl ⟨hp, rfl, rfl, h⟩),
      Or.inr (Or.inr (Or.inl ⟨hp, rfl, rfl, h⟩)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, rfl, rfl, h⟩)))⟩

private theorem compatible_of_square {m12 m13 m23 τ κ x₁ x₂ x₃ : ℝ}
    (h₁ : x₁ ∈ Set.Icc 0 1) (h₂ : x₂ ∈ Set.Icc 0 1) (h₃ : x₃ ∈ Set.Icc 0 1)
    (h12 : x₁ * x₂ = m12) (h13 : x₁ * x₃ = m13) (h23 : x₂ * x₃ = m23)
    (hτ : τ = (x₁ + x₂ + x₃ - x₁ * x₂ * x₃) / 2)
    (hκ : 16 * κ ^ 2 = (1 - x₁ ^ 2) * (1 - x₂ ^ 2) * (1 - x₃ ^ 2)) :
    Compatible m12 m13 m23 τ κ := by
  obtain ⟨y₁, y₂, y₃, hs₁, hs₂, hs₃, hp⟩ := signed_sines h₁ h₂ h₃ hκ
  exact ⟨x₁, x₂, x₃, y₁, y₂, y₃, h₁, h₂, h₃, h12, h13, h23, hs₁, hs₂, hs₃, hτ, hp⟩

private theorem singular_compatible {a τ κ : ℝ} (h : SingularFiber a τ κ) :
    Compatible a 0 0 τ κ ∧ Compatible 0 a 0 τ κ ∧ Compatible 0 0 a τ κ := by
  obtain ⟨x, y, hx, hy, hp, ht, hk⟩ := singular_attained h
  have hz : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨compatible_of_square hx hy hz hp (mul_zero _) (mul_zero _)
      (by simpa using ht) (by simpa using hk),
    compatible_of_square hx hz hy (mul_zero _) hp (zero_mul _)
      (by simpa using ht) (by simpa using hk),
    compatible_of_square hz hx hy (zero_mul _) (zero_mul _) hp
      (by simpa using ht) (by simpa using hk)⟩

/-- Joint compatibility holds exactly in the positive and singular cases.
The square constraint admits either sign of the coherence, including its zero value. -/
theorem compatible_iff_inverseCases (m12 m13 m23 τ κ : ℝ) :
    Compatible m12 m13 m23 τ κ ↔ InverseCases m12 m13 m23 τ κ := by
  constructor
  · rintro ⟨x, y, z, u, v, w, hx, hy, hz, rfl, rfl, rfl, hu, hv, hw, ht, hp⟩
    have hk := coherence_square hu hv hw hp
    by_cases hx₀ : x = 0
    · subst x
      simp only [zero_mul, zero_add, sub_zero, zero_pow (by decide : 2 ≠ 0),
        one_mul] at ht hk ⊢
      exact (axis_cases (singular_forward hy hz ht hk)).2.2
    by_cases hy₀ : y = 0
    · subst y
      simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
        mul_one] at ht hk ⊢
      exact (axis_cases (singular_forward hx hz ht hk)).2.1
    by_cases hz₀ : z = 0
    · subst z
      simp only [mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
        mul_one] at ht hk ⊢
      exact (axis_cases (singular_forward hx hy ht hk)).1
    have hx_pos := lt_of_le_of_ne hx.1 (Ne.symm hx₀)
    have hy_pos := lt_of_le_of_ne hy.1 (Ne.symm hy₀)
    have hz_pos := lt_of_le_of_ne hz.1 (Ne.symm hz₀)
    refine Or.inl ⟨mul_pos hx_pos hy_pos, mul_pos hx_pos hz_pos, mul_pos hy_pos hz_pos, ?_⟩
    dsimp
    have rx := reconstruct hx.1 hy₀ hz₀
    have ry : Real.sqrt (x * y * (y * z) / (x * z)) = y := by
      simpa only [mul_comm y x] using reconstruct hy.1 hx₀ hz₀
    have rz : Real.sqrt (x * z * (y * z) / (x * y)) = z := by
      simpa only [mul_comm z x, mul_comm z y] using reconstruct hz.1 hx₀ hy₀
    rw [rx, ry, rz]
    exact ⟨hx.2, hy.2, hz.2, ht, hk⟩
  · rintro (h | ⟨_, rfl, rfl, h⟩ | ⟨_, rfl, rfl, h⟩ | ⟨_, rfl, rfl, h⟩ |
      ⟨rfl, rfl, rfl, h⟩)
    · obtain ⟨h12, h13, h23, hx, hy, hz, ht, hk⟩ := h
      exact compatible_of_square ⟨Real.sqrt_nonneg _, hx⟩ ⟨Real.sqrt_nonneg _, hy⟩
        ⟨Real.sqrt_nonneg _, hz⟩ (reconstructed_product h12 h13 h23)
        (by simpa [mul_comm m12 m13] using reconstructed_product h13 h12 h23)
        (by simpa [mul_comm m12 m23, mul_comm m13 m23] using
          reconstructed_product h23 h12 h13) ht hk
    · exact (singular_compatible h).1
    · exact (singular_compatible h).2.1
    · exact (singular_compatible h).2.2
    · exact (singular_compatible h).1

private theorem angle_of_cos_sin {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ^ 2 = 1 - x ^ 2) :
    ∃ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), Real.cos θ = x ∧ Real.sin θ = y := by
  have h₀ := Real.arccos_nonneg x
  have h₁ := Real.arccos_le_pi_div_two.mpr hx.1
  have hc := Real.cos_arccos (by linarith [hx.1]) hx.2
  have hs : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (one_sub_sq_nonneg hx), hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hn
  · exact ⟨Real.arccos x, ⟨by linarith [Real.pi_pos], h₁⟩, hc, hp⟩
  · exact ⟨-Real.arccos x, ⟨by linarith, by linarith [Real.pi_pos]⟩,
      by simpa using hc, by simp [Real.sin_neg, hn]⟩


open scoped Matrix
open OrthogonalSyndromeDecoding

/-- The cosines and signed sines of three angles in the model. -/
private theorem angle_readout_iff (m12 m13 m23 τ κ : ℝ) :
    (∃ α β γ : ℝ, α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      γ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      Real.cos α * Real.cos β = m12 ∧ Real.cos α * Real.cos γ = m13 ∧
      Real.cos β * Real.cos γ = m23 ∧
      τ = (Real.cos α + Real.cos β + Real.cos γ -
        Real.cos α * Real.cos β * Real.cos γ) / 2 ∧
      4 * κ = -(Real.sin α * Real.sin β * Real.sin γ)) ↔ Compatible m12 m13 m23 τ κ := by
  have cos_mem {θ : ℝ} (h : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      Real.cos θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc h, Real.cos_le_one θ⟩
  constructor
  · rintro ⟨α, β, γ, ha, hb, hc, h12, h13, h23, ht, hk⟩
    exact ⟨Real.cos α, Real.cos β, Real.cos γ, Real.sin α, Real.sin β, Real.sin γ,
      cos_mem ha, cos_mem hb, cos_mem hc, h12, h13, h23,
      by linarith [Real.sin_sq_add_cos_sq α], by linarith [Real.sin_sq_add_cos_sq β],
      by linarith [Real.sin_sq_add_cos_sq γ], ht, hk⟩
  · rintro ⟨x, y, z, u, v, w, hx, hy, hz, h12, h13, h23, hu, hv, hw, ht, hk⟩
    obtain ⟨α, ha, hax, hau⟩ := angle_of_cos_sin hx hu
    obtain ⟨β, hb, hby, hbv⟩ := angle_of_cos_sin hy hv
    obtain ⟨γ, hc, hcz, hcw⟩ := angle_of_cos_sin hz hw
    exact ⟨α, β, γ, ha, hb, hc, by simpa only [hax, hby] using h12,
      by simpa only [hax, hcz] using h13, by simpa only [hby, hcz] using h23,
      by simpa only [hax, hby, hcz] using ht, by simpa only [hau, hbv, hcw] using hk⟩

/-- Physical basis coordinates consist of the minimum-weight representative
(ordered zero, first, second, third) and the logical bit in its coset. -/
abbrev Physical := Fin 4 × Fin 2

/-- Isometry taking the logical basis into one of the four syndrome subspaces. -/
def frame (r : Fin 4) : Matrix Physical (Fin 2) ℂ :=
  fun i j => if i = (r, j) then 1 else 0

private theorem frame_orthogonal : OrthogonalSyndromes frame := by
  intro r s
  ext i j
  by_cases hrs : r = s <;> by_cases hij : i = j <;>
    simp [frame, Matrix.mul_apply, Matrix.one_apply, hrs, hij, eq_comm]

private def halfCos (θ : ℝ) : ℝ := Real.cos (θ / 2)
private def halfSin (θ : ℝ) : ℝ := Real.sin (θ / 2)

private def diagonalAmplitude (α β γ : ℝ) (r : Fin 4) : ℝ :=
  ![halfCos α * halfCos β * halfCos γ, halfSin α * halfCos β * halfCos γ,
    halfCos α * halfSin β * halfCos γ, halfCos α * halfCos β * halfSin γ] r

private def flipAmplitude (α β γ : ℝ) (r : Fin 4) : ℝ :=
  ![halfSin α * halfSin β * halfSin γ, halfCos α * halfSin β * halfSin γ,
    halfSin α * halfCos β * halfSin γ, halfSin α * halfSin β * halfCos γ] r

private def diagonalCoeff (α β γ : ℝ) (r : Fin 4) : ℂ :=
  (if r = 0 then 1 else -Complex.I) * diagonalAmplitude α β γ r

private def flipCoeff (α β γ : ℝ) (r : Fin 4) : ℂ :=
  (if r = 0 then Complex.I else -1) * flipAmplitude α β γ r

private def kraus (α β γ : ℝ) (r : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then diagonalCoeff α β γ r else flipCoeff α β γ r

private def rotationEntry (θ : ℝ) (sameBit : Prop) [Decidable sameBit] : ℂ :=
  if sameBit then halfCos θ else -Complex.I * halfSin θ

/-- The restriction of the product of the three X rotations to the two encoded
basis vectors. Within each row pair the codeword is the representative XOR
the repetition of the row's logical bit. -/
def rotatedEncoding (α β γ : ℝ) : Matrix Physical (Fin 2) ℂ := fun i j =>
  rotationEntry α ((i.1 = 1) ↔ i.2 ≠ j) *
    rotationEntry β ((i.1 = 2) ↔ i.2 ≠ j) *
    rotationEntry γ ((i.1 = 3) ↔ i.2 ≠ j)

private theorem rotatedEncoding_blocks (α β γ : ℝ) :
    rotatedEncoding α β γ = ∑ r, frame r * kraus α β γ r := by
  ext ⟨r, k⟩ j
  simp only [Matrix.sum_apply, Matrix.mul_apply, frame, Prod.mk.injEq,
    ite_mul, one_mul, zero_mul]
  fin_cases r <;> fin_cases k <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [rotatedEncoding, rotationEntry, kraus, diagonalCoeff, flipCoeff,
      diagonalAmplitude, flipAmplitude, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]

private theorem frame_block (α β γ : ℝ) (r : Fin 4) :
    (frame r)ᴴ * rotatedEncoding α β γ = kraus α β γ r := by
  rw [rotatedEncoding_blocks, Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc, frame_orthogonal r]
  simp [ite_mul]

/-- Ideal minimum-weight recovery, followed by discarding the syndrome. -/
def decodedRound (α β γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  syndromeDecoding frame (rotatedEncoding α β γ * ρ * (rotatedEncoding α β γ)ᴴ)

private theorem decodedRound_branches (α β γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    decodedRound α β γ ρ = ∑ r, kraus α β γ r * ρ * (kraus α β γ r)ᴴ := by
  have distribute (f : Fin 4 → Matrix Physical Physical ℂ) :
      syndromeDecoding frame (∑ r, f r) = ∑ r, syndromeDecoding frame (f r) := by
    simp only [syndromeDecoding, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm]
  simp only [decodedRound, rotatedEncoding_blocks, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul, Matrix.sum_mul, Matrix.mul_sum, distribute]
  simp_rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kraus α β γ _) ρ,
    ← Matrix.mul_assoc (kraus α β γ _ * ρ),
    ← Matrix.mul_assoc (frame _) (kraus α β γ _ * ρ * (kraus α β γ _)ᴴ),
    decoding_syndrome_block frame frame_orthogonal]
  simp

private def crossWeight (α β γ : ℝ) : ℝ :=
  halfCos α * halfSin α * (halfCos β * halfSin β) * (halfCos γ * halfSin γ)

private theorem coefficient_products (α β γ : ℝ) (r : Fin 4) :
    diagonalCoeff α β γ r * star (diagonalCoeff α β γ r) =
        ((diagonalAmplitude α β γ r) ^ 2 : ℝ) ∧
    flipCoeff α β γ r * star (flipCoeff α β γ r) =
        ((flipAmplitude α β γ r) ^ 2 : ℝ) ∧
    flipCoeff α β γ r * star (diagonalCoeff α β γ r) =
        (if r = 0 then Complex.I else -Complex.I) * crossWeight α β γ ∧
    diagonalCoeff α β γ r * star (flipCoeff α β γ r) =
        -((if r = 0 then Complex.I else -Complex.I) * crossWeight α β γ) := by
  fin_cases r <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    simp [diagonalCoeff, flipCoeff, diagonalAmplitude, flipAmplitude,
      crossWeight, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- The sum of the two squared amplitudes in a syndrome pair. -/
def syndromeWeight (α β γ : ℝ) (r : Fin 4) : ℝ :=
  diagonalAmplitude α β γ r ^ 2 + flipAmplitude α β γ r ^ 2

private theorem kraus_gram (α β γ : ℝ) (r : Fin 4) :
    (kraus α β γ r)ᴴ * kraus α β γ r = (syndromeWeight α β γ r : ℂ) • 1 := by
  obtain ⟨ha, hb, hba, hab⟩ := coefficient_products α β γ r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus, Matrix.mul_apply, Fin.sum_univ_two, syndromeWeight] <;>
    simp only [← Complex.star_def, mul_comm (star (diagonalCoeff α β γ r)),
      mul_comm (star (flipCoeff α β γ r)), ha, hb, hba, hab, Complex.ofReal_pow] <;>
    ring

private abbrev X : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1

/-- The unconditional channel with logical bias τ and coefficient κ of i[X,ρ]. -/
def normalChannel (τ κ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 + τ) / 2 : ℝ) : ℂ) • ρ + (((1 - τ) / 2 : ℝ) : ℂ) • (X * ρ * X) +
    (Complex.I * κ) • (X * ρ - ρ * X)

private theorem branch_expansion (α β γ : ℝ) (r : Fin 4)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    kraus α β γ r * ρ * (kraus α β γ r)ᴴ =
      ((diagonalAmplitude α β γ r ^ 2 : ℝ) : ℂ) • ρ +
      ((flipAmplitude α β γ r ^ 2 : ℝ) : ℂ) • (X * ρ * X) +
      ((if r = 0 then Complex.I else -Complex.I) * crossWeight α β γ) •
        (X * ρ - ρ * X) := by
  obtain ⟨ha, hb, hba, hab⟩ := coefficient_products α β γ r
  have move (a b : ℂ) (i j : Fin 2) :
      a * ρ i j * star b = a * star b * ρ i j := mul_right_comm _ _ _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kraus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    rw [add_mul, add_mul] <;>
    simp only [← Complex.star_def, move, ha, hb, hba, hab, Complex.ofReal_pow] <;>
    split_ifs <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem squared_halves (θ : ℝ) :
    halfCos θ ^ 2 = (1 + Real.cos θ) / 2 ∧
    halfSin θ ^ 2 = (1 - Real.cos θ) / 2 ∧
    halfCos θ * halfSin θ = Real.sin θ / 2 := by
  have hc := Real.cos_two_mul (θ / 2)
  have hs := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc hs
  have hunit := Real.sin_sq_add_cos_sq (θ / 2)
  unfold halfCos halfSin
  exact ⟨by linarith, by linarith, by linarith⟩

private def logicalBias (α β γ : ℝ) : ℝ :=
  (Real.cos α + Real.cos β + Real.cos γ -
    Real.cos α * Real.cos β * Real.cos γ) / 2

private def coherence (α β γ : ℝ) : ℝ :=
  -(Real.sin α * Real.sin β * Real.sin γ) / 4

private theorem decodedRound_normal (α β γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    decodedRound α β γ ρ = normalChannel (logicalBias α β γ) (coherence α β γ) ρ := by
  obtain ⟨ca, sa, pa⟩ := squared_halves α
  obtain ⟨cb, sb, pb⟩ := squared_halves β
  obtain ⟨cc, sc, pc⟩ := squared_halves γ
  have hd : ∑ r, diagonalAmplitude α β γ r ^ 2 = (1 + logicalBias α β γ) / 2 := by
    simp [Fin.sum_univ_succ, diagonalAmplitude, mul_pow, ca, sa, cb, sb, cc, sc, logicalBias]
    ring
  have hf : ∑ r, flipAmplitude α β γ r ^ 2 = (1 - logicalBias α β γ) / 2 := by
    simp [Fin.sum_univ_succ, flipAmplitude, mul_pow, ca, sa, cb, sb, cc, sc, logicalBias]
    ring
  have hc : ∑ r : Fin 4, (if r = 0 then Complex.I else -Complex.I) * crossWeight α β γ =
      Complex.I * coherence α β γ := by
    simp [Fin.sum_univ_succ, coherence, crossWeight, pa, pb, pc]
    ring
  rw [decodedRound_branches]
  simp only [branch_expansion, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Complex.ofReal_sum, hd, hf, hc, normalChannel]

/-- A normalized syndrome law has three labelled parity moments, obtained by
subtracting the two odd-parity weights from the two even-parity weights. -/
def parityMoment (p : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ r, (if r = i ∨ r = j then -1 else 1) * p r

private theorem parity_moments (α β γ : ℝ) :
    parityMoment (syndromeWeight α β γ) 1 2 = Real.cos α * Real.cos β ∧
    parityMoment (syndromeWeight α β γ) 1 3 = Real.cos α * Real.cos γ ∧
    parityMoment (syndromeWeight α β γ) 2 3 = Real.cos β * Real.cos γ := by
  obtain ⟨ca, sa, _⟩ := squared_halves α
  obtain ⟨cb, sb, _⟩ := squared_halves β
  obtain ⟨cc, sc, _⟩ := squared_halves γ
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [parityMoment, syndromeWeight, Fin.sum_univ_succ, diagonalAmplitude,
      flipAmplitude, mul_pow, ca, sa, cb, sb, cc, sc] <;> ring

private theorem normal_injective {τ κ τ' κ' : ℝ}
    (h : ∀ ρ, normalChannel τ κ ρ = normalChannel τ' κ' ρ) : τ = τ' ∧ κ = κ' := by
  have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) (h !![1, 0; 0, 0])
  have hk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).im) (h !![1, 0; 0, 0])
  norm_num [normalChannel, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im] at ht hk
  exact ⟨by linarith, by linarith⟩

/-- Exact joint inverse for the measured parity moments and the unconditional
channel of the Chapter 14.3 three-qubit round. -/
theorem decoded_round_iff_inverseCases (m12 m13 m23 τ κ : ℝ) :
    (∃ α β γ : ℝ, α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      γ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      (∀ r, let K := (frame r)ᴴ * rotatedEncoding α β γ
            Kᴴ * K = (syndromeWeight α β γ r : ℂ) • 1) ∧
      parityMoment (syndromeWeight α β γ) 1 2 = m12 ∧
      parityMoment (syndromeWeight α β γ) 1 3 = m13 ∧
      parityMoment (syndromeWeight α β γ) 2 3 = m23 ∧
      (∀ ρ, decodedRound α β γ ρ = normalChannel τ κ ρ)) ↔
    InverseCases m12 m13 m23 τ κ := by
  rw [← compatible_iff_inverseCases, ← angle_readout_iff]
  constructor
  · rintro ⟨α, β, γ, ha, hb, hc, _, h12, h13, h23, hn⟩
    obtain ⟨p12, p13, p23⟩ := parity_moments α β γ
    have ⟨ht, hk⟩ := normal_injective fun ρ =>
      (hn ρ).symm.trans (decodedRound_normal α β γ ρ)
    exact ⟨α, β, γ, ha, hb, hc, p12.symm.trans h12, p13.symm.trans h13, p23.symm.trans h23,
      ht, by rw [hk, coherence]; ring⟩
  · rintro ⟨α, β, γ, ha, hb, hc, h12, h13, h23, ht, hk⟩
    obtain ⟨p12, p13, p23⟩ := parity_moments α β γ
    exact ⟨α, β, γ, ha, hb, hc, fun r => by simpa only [frame_block] using kraus_gram α β γ r,
      p12.trans h12, p13.trans h13, p23.trans h23,
      fun ρ => by
        have hκ : κ = coherence α β γ := by unfold coherence; linarith
        rw [decodedRound_normal, hκ, ht]
        rfl⟩

#print axioms compatible_iff_inverseCases
#print axioms decoded_round_iff_inverseCases

end D5.S3.Quantum.Recovery.Repetition.InverseCompatibility
