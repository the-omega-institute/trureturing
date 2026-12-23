/- GID: D5/S3/Quantum/PureState/SingleOutcomeQuantumErasure
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/SingleOutcomeQuantumErasure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact single-outcome probabilities and maximizers at prescribed conditional visibility. -/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The pure two-path eraser of Quantum Geometry §6.3, with arbitrary positive priors. -/

noncomputable section

namespace D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure

open Complex
open scoped ComplexConjugate

/-- Conjugated coordinates of a unit vector in the orthonormal basis of the record plane. -/
abbrev Readout := {m : ℂ × ℂ // normSq m.1 + normSq m.2 = 1}

/-- Weighted left path amplitude after the marker projection. -/
def leftAmplitude (p : ℝ) (m : Readout) : ℂ := (Real.sqrt p : ℂ) * m.val.1

/-- Weighted right path amplitude with the record overlap rephased to real `g`. -/
def rightAmplitude (q g : ℝ) (m : Readout) : ℂ :=
  (Real.sqrt q : ℂ) * ((g : ℂ) * m.val.1 + (Real.sqrt (1 - g ^ 2) : ℂ) * m.val.2)

/-- Probability of the single selected projective outcome. -/
def probability (p q g : ℝ) (m : Readout) : ℝ :=
  normSq (leftAmplitude p m) + normSq (rightAmplitude q g m)

/-- Left population of the normalized conditional path state. -/
def population (p q g : ℝ) (m : Readout) : ℝ :=
  normSq (leftAmplitude p m) / probability p q g m

/-- Contrast in one balanced output port under a reference-phase scan. -/
def visibility (p q g : ℝ) (m : Readout) : ℝ :=
  2 * Real.sqrt (population p q g m * (1 - population p q g m))

private def cross (x y : ℂ) : ℝ := (conj x * y).re

/-- The two weighted amplitudes have constructive relative phase, allowing a zero amplitude. -/
def aligned (p q g : ℝ) (m : Readout) : Prop :=
  cross (leftAmplitude p m) (rightAmplitude q g m) =
    ‖leftAmplitude p m‖ * ‖rightAmplitude q g m‖

private theorem cross_bound (x y : ℂ) : |cross x y| ≤ ‖x‖ * ‖y‖ := by
  simpa [cross, norm_conj] using abs_re_le_norm (conj x * y)

private theorem gram (p q g : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hg : 0 ≤ 1 - g ^ 2)
    (a b x y : ℂ)
    (hx : x = (Real.sqrt p : ℂ) * a)
    (hy : y = (Real.sqrt q : ℂ) * ((g : ℂ) * a + (Real.sqrt (1 - g ^ 2) : ℂ) * b)) :
    q * normSq x + p * normSq y - 2 * Real.sqrt (p * q) * g * cross x y =
      p * q * (1 - g ^ 2) * (normSq a + normSq b) := by
  rw [hx, hy, Real.sqrt_mul hp]
  simp only [normSq_apply, cross, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
    conj_re, conj_im]
  ring_nf
  rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hg]
  ring

private theorem branch {t v : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    2 * Real.sqrt (t * (1 - t)) = v ↔
      t = (1 + Real.sqrt (1 - v ^ 2)) / 2 ∨ t = (1 - Real.sqrt (1 - v ^ 2)) / 2 := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hv0 := hv.1
  have hv1 := hv.2
  have hs := Real.sq_sqrt (mul_nonneg ht0 (sub_nonneg.mpr ht1))
  have hd := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - v ^ 2)
  have hs0 := Real.sqrt_nonneg (t * (1 - t))
  constructor
  · intro he
    have he' : (2 * t - 1 - Real.sqrt (1 - v ^ 2)) *
        (2 * t - 1 + Real.sqrt (1 - v ^ 2)) = 0 := by
      have hv' : v ^ 2 = 4 * (t * (1 - t)) := by rw [← he]; nlinarith
      nlinarith
    rcases mul_eq_zero.mp he' with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro he
    have he' : (2 * Real.sqrt (t * (1 - t))) ^ 2 = v ^ 2 := by
      have hp : 4 * (t * (1 - t)) = v ^ 2 := by
        rcases he with h | h <;> rw [h] <;> nlinarith only [hd]
      nlinarith only [hs, hp]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he').elim id (fun h => by linarith)

private theorem phase_data {p q g t v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : 0 ≤ g) (hg1 : g < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hv : 2 * Real.sqrt (t * (1 - t)) = v) :
    0 ≤ Real.sqrt (p * q) * g * v ∧
      0 < q * t + p * (1 - t) - Real.sqrt (p * q) * g * v := by
  have ht' := sub_nonneg.mpr ht.2
  have hq' := Real.sq_sqrt (mul_nonneg hq.le ht.1)
  have hp' := Real.sq_sqrt (mul_nonneg hp.le ht')
  have hprod : 2 * Real.sqrt (q * t) * Real.sqrt (p * (1 - t)) =
      Real.sqrt (p * q) * v := by
    calc
      2 * Real.sqrt (q * t) * Real.sqrt (p * (1 - t)) =
          2 * Real.sqrt ((p * q) * (t * (1 - t))) := by
        rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg hq.le ht.1)]
        congr 2
        ring
      _ = _ := by rw [Real.sqrt_mul (mul_nonneg hp.le hq.le), ← hv]; ring
  have hpos : 0 < q * t + p * (1 - t) := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simpa [← h] using hp
    · exact add_pos_of_pos_of_nonneg (mul_pos hq h) (mul_nonneg hp.le ht')
  have hle : Real.sqrt (p * q) * v ≤ q * t + p * (1 - t) := by
    rw [← hprod]
    nlinarith [sq_nonneg (Real.sqrt (q * t) - Real.sqrt (p * (1 - t)))]
  constructor
  · rw [← hv]
    positivity
  · calc
      0 < (1 - g) * (q * t + p * (1 - t)) := mul_pos (sub_pos.mpr hg1) hpos
      _ ≤ q * t + p * (1 - t) - Real.sqrt (p * q) * g * v := by
        nlinarith [mul_le_mul_of_nonneg_left hle hg]

private theorem readout_data {p q g : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : 0 ≤ g) (hg1 : g < 1) (m : Readout) :
    let s := probability p q g m
    let t := population p q g m
    let B := Real.sqrt (p * q) * g * visibility p q g m
    let C := 2 * Real.sqrt (p * q) * g * cross (leftAmplitude p m) (rightAmplitude q g m)
    0 < s ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧ |C| ≤ s * B ∧
      s * (q * t + p * (1 - t)) - C = p * q * (1 - g ^ 2) ∧
      (C = s * B ↔ B = 0 ∨ aligned p q g m) := by
  dsimp only
  let x := leftAmplitude p m
  let y := rightAmplitude q g m
  let s := probability p q g m
  let t := population p q g m
  have hg' : 0 < 1 - g ^ 2 := by nlinarith
  have hΔ : 0 < p * q * (1 - g ^ 2) := by positivity
  have he := gram p q g hp.le hq.le hg'.le m.val.1 m.val.2 x y rfl rfl
  rw [m.property, mul_one] at he
  have hs : 0 < s := by
    by_contra! h
    change normSq x + normSq y ≤ 0 at h
    have hx := normSq_nonneg x
    have hy := normSq_nonneg y
    have hx0 : x = 0 := normSq_eq_zero.mp (by linarith)
    have hy0 : y = 0 := normSq_eq_zero.mp (by linarith)
    simp [hx0, hy0, cross, hp.ne', hq.ne', hg'.ne'] at he
  have hst : s * t = normSq x := by
    change s * (normSq x / s) = normSq x
    field_simp
  have hs' : s * (1 - t) = normSq y := by
    have hadd : s = normSq x + normSq y := rfl
    linarith
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (normSq_nonneg _) hs.le
    · have := nonneg_of_mul_nonneg_right (hs' ▸ normSq_nonneg y) hs
      linarith
  have hab : s * Real.sqrt (t * (1 - t)) = ‖x‖ * ‖y‖ := by
    calc
      s * Real.sqrt (t * (1 - t)) = Real.sqrt ((s * t) * (s * (1 - t))) := by
        rw [show (s * t) * (s * (1 - t)) = s ^ 2 * (t * (1 - t)) by ring,
          Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
      _ = _ := by
        rw [hst, hs', Real.sqrt_mul (normSq_nonneg x), ← Complex.sq_norm,
          ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)]
  let k := 2 * Real.sqrt (p * q) * g
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hB : s * (Real.sqrt (p * q) * g * visibility p q g m) = k * (‖x‖ * ‖y‖) := by
    change s * (Real.sqrt (p * q) * g * (2 * Real.sqrt (t * (1 - t)))) = _
    rw [← hab]
    dsimp [k]
    ring
  change 0 < s ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
    |k * cross x y| ≤ s * (Real.sqrt (p * q) * g * visibility p q g m) ∧ _ ∧ _
  refine ⟨hs, ht, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hk, hB]
    exact mul_le_mul_of_nonneg_left (cross_bound x y) hk
  · change s * (q * t + p * (1 - t)) - k * cross x y = _
    rw [mul_add, show s * (q * t) = q * (s * t) by ring,
      show s * (p * (1 - t)) = p * (s * (1 - t)) by ring, hst, hs']
    exact he
  · change (k * cross x y = s * (Real.sqrt (p * q) * g * visibility p q g m)) ↔ _
    constructor
    · intro h
      rw [hB] at h
      by_cases hk0 : k = 0
      · left
        rw [hk0, zero_mul] at hB
        exact (mul_eq_zero.mp hB).resolve_left hs.ne'
      · right
        exact mul_left_cancel₀ hk0 h
    · rintro (h | h)
      · rw [h, mul_zero] at hB ⊢
        have hc := mul_le_mul_of_nonneg_left (cross_bound x y) hk
        have hc' : |k * cross x y| ≤ 0 := by
          rw [abs_mul, abs_of_nonneg hk, hB]
          exact hc
        exact abs_eq_zero.mp (le_antisymm hc' (abs_nonneg _))
      · rw [hB]
        change cross x y = ‖x‖ * ‖y‖ at h
        rw [h]

private theorem realize_probability {p q g t v s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hg : 0 ≤ g) (hg1 : g < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hv : 2 * Real.sqrt (t * (1 - t)) = v)
    (hs : 0 < s) (hc : s * (q * t + p * (1 - t) - Real.sqrt (p * q) * g * v) ≤
      p * q * (1 - g ^ 2))
    (hd : p * q * (1 - g ^ 2) ≤
      s * (q * t + p * (1 - t) + Real.sqrt (p * q) * g * v)) :
    ∃ m : Readout, probability p q g m = s ∧ population p q g m = t ∧
      visibility p q g m = v := by
  let B := Real.sqrt (p * q) * g * v
  let h := q * t + p * (1 - t)
  let Δ := p * q * (1 - g ^ 2)
  have hB := (phase_data hp hq hg hg1 ht hv).1
  have hphase : ∃ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 ∧ s * (h - B * c) = Δ := by
    rcases eq_or_lt_of_le hB with hzero | hpos
    · refine ⟨0, by norm_num, ?_⟩
      change 0 = B at hzero
      change s * (h - B) ≤ Δ at hc
      change Δ ≤ s * (h + B) at hd
      rw [← hzero] at hc hd ⊢
      linarith
    · have hprod : 0 < s * B := mul_pos hs hpos
      refine ⟨(s * h - Δ) / (s * B), ⟨?_, ?_⟩, ?_⟩
      · apply (le_div_iff₀ hprod).2
        change Δ ≤ s * (h + B) at hd
        linarith
      · apply (div_le_iff₀ hprod).2
        change s * (h - B) ≤ Δ at hc
        linarith
      · field_simp [hs.ne', (show 0 < B from hpos).ne']
        ring
  obtain ⟨c, hcr, hce⟩ := hphase
  let z : ℂ := (c : ℂ) + I * (Real.sqrt (1 - c ^ 2) : ℂ)
  have hz : normSq z = 1 :=
    normSq_ofReal_add_I_mul_sqrt_one_sub (abs_le.mpr hcr)
  have hzr : z.re = c := by simp [z, mul_re]
  let X := Real.sqrt (s * t)
  let Y := Real.sqrt (s * (1 - t))
  let x : ℂ := X
  let y : ℂ := (Y : ℂ) * z
  have hx : normSq x = s * t := by
    simp [x, X, normSq_ofReal, Real.mul_self_sqrt (mul_nonneg hs.le ht.1)]
  have hy : normSq y = s * (1 - t) := by
    simp [y, Y, normSq_mul, normSq_ofReal, hz,
      Real.mul_self_sqrt (mul_nonneg hs.le (sub_nonneg.mpr ht.2))]
  have hxy : cross x y = X * Y * c := by
    simp [cross, x, y, mul_re, hzr, mul_assoc]
  have hXY : 2 * (X * Y) = s * v := by
    dsimp [X, Y]
    rw [← Real.sqrt_mul (mul_nonneg hs.le ht.1), ← hv,
      show (s * t) * (s * (1 - t)) = s ^ 2 * (t * (1 - t)) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    ring
  have hgp : 0 < 1 - g ^ 2 := by nlinarith
  let a := x / (Real.sqrt p : ℂ)
  let b := (y / (Real.sqrt q : ℂ) - (g : ℂ) * a) / (Real.sqrt (1 - g ^ 2) : ℂ)
  have hp0 : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  have hq0 : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hg0 : (Real.sqrt (1 - g ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hgp).ne'
  have hax : x = (Real.sqrt p : ℂ) * a := by dsimp [a]; field_simp
  have hby : y = (Real.sqrt q : ℂ) * ((g : ℂ) * a + (Real.sqrt (1 - g ^ 2) : ℂ) * b) := by
    dsimp [b]
    field_simp
    ring
  have he := gram p q g hp.le hq.le hgp.le a b x y hax hby
  rw [hx, hy, hxy] at he
  have hcross : 2 * Real.sqrt (p * q) * g * (X * Y * c) = s * B * c := by
    dsimp [B]
    linear_combination Real.sqrt (p * q) * g * c * hXY
  rw [hcross] at he
  have hnorm : normSq a + normSq b = 1 := by
    have hΔ : 0 < Δ := mul_pos (mul_pos hp hq) hgp
    apply mul_left_cancel₀ hΔ.ne'
    rw [mul_one]
    change _ = Δ * (normSq a + normSq b) at he
    dsimp [h] at hce
    linear_combination hce - he
  let m : Readout := ⟨(a, b), hnorm⟩
  have hmx : leftAmplitude p m = x := hax.symm
  have hmy : rightAmplitude q g m = y := hby.symm
  have hms : probability p q g m = s := by
    rw [probability, hmx, hmy, hx, hy]
    ring
  have hmt : population p q g m = t := by
    rw [population, hmx, hx, hms]
    field_simp
  exact ⟨m, hms, hmt, by rw [visibility, hmt, hv]⟩

/-- A population branch's interval of selected-outcome probabilities. -/
def probabilityInterval (Δ h B : ℝ) : Set ℝ := Set.Icc (Δ / (h + B)) (Δ / (h - B))

private theorem branch_mem {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (1 + Real.sqrt (1 - v ^ 2)) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - Real.sqrt (1 - v ^ 2)) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hv0 := hv.1
  have hv1 := hv.2
  have hd0 := Real.sqrt_nonneg (1 - v ^ 2)
  have hd2 := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - v ^ 2)
  have hd1 : Real.sqrt (1 - v ^ 2) ≤ 1 := by
    by_contra! h
    nlinarith
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem intervals_intersect {Δ h₁ h₂ B : ℝ} (hΔ : 0 < Δ) (hB : 0 ≤ B)
    (hp₁ : 0 < h₁ - B) (hp₂ : 0 < h₂ - B) :
    (probabilityInterval Δ h₁ B ∩ probabilityInterval Δ h₂ B).Nonempty ↔
      |h₁ - h₂| ≤ 2 * B := by
  have h₁' : 0 < h₁ + B := by linarith
  have h₂' : 0 < h₂ + B := by linarith
  have swap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Δ / x ≤ Δ / y ↔ y ≤ x := by
    rw [div_le_div_iff₀ hx hy, mul_le_mul_iff_right₀ hΔ]
  simp only [probabilityInterval, Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff,
    swap _ _ h₁' hp₁, swap _ _ h₁' hp₂, swap _ _ h₂' hp₁, swap _ _ h₂' hp₂, abs_le]
  constructor <;> intro h <;> constructor
  · linarith [h.1.2]
  · linarith [h.2.1]
  · constructor <;> linarith [h.1, h.2]
  · constructor <;> linarith [h.1, h.2]

/-- Exhaustive success probabilities for one effective-span rank-one projective outcome,
including the attained optimum and all its population and phase equality conditions. -/
theorem probability_visibility (p q g v : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (hg : 0 ≤ g) (hg1 : g < 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (∀ m : Readout, 0 < probability p q g m) ∧
    (let d := Real.sqrt (1 - v ^ 2)
    let B := Real.sqrt (p * q) * g * v
    let Δ := p * q * (1 - g ^ 2)
    let h := fun t => q * t + p * (1 - t)
    let tPlus := (1 + d) / 2
    let tMinus := (1 - d) / 2
    let upper := 2 * Δ / (1 - |p - q| * d - 2 * B)
    (∀ t ∈ ({tPlus, tMinus} : Set ℝ), 0 < h t + B ∧ 0 < h t - B) ∧
    (∀ t ∈ ({tPlus, tMinus} : Set ℝ), ∀ s : ℝ,
      (∃ m : Readout, probability p q g m = s ∧ population p q g m = t ∧
        visibility p q g m = v) ↔ s ∈ probabilityInterval Δ (h t) B) ∧
    (∀ s : ℝ, (∃ m : Readout, probability p q g m = s ∧ visibility p q g m = v) ↔
      s ∈ probabilityInterval Δ (h tPlus) B ∪ probabilityInterval Δ (h tMinus) B) ∧
    ((probabilityInterval Δ (h tPlus) B ∩ probabilityInterval Δ (h tMinus) B).Nonempty ↔
      |p - q| * d ≤ 2 * B) ∧
    (Δ / (h tPlus - B) ≠ Δ / (h tMinus - B) ↔ p ≠ q ∧ v < 1) ∧
    (∃ m : Readout, probability p q g m = upper ∧ visibility p q g m = v) ∧
    (∀ m : Readout, visibility p q g m = v →
      probability p q g m ≤ upper ∧
        (probability p q g m = upper ↔
          (p - q) * (2 * population p q g m - 1) = |p - q| * d ∧
            (B = 0 ∨ aligned p q g m)))) := by
  let d := Real.sqrt (1 - v ^ 2)
  let B := Real.sqrt (p * q) * g * v
  let Δ := p * q * (1 - g ^ 2)
  let h := fun t => q * t + p * (1 - t)
  let tPlus := (1 + d) / 2
  let tMinus := (1 - d) / 2
  let U := (1 - |p - q| * d) / 2 - B
  let branches : Set ℝ := {tPlus, tMinus}
  have hΔ : 0 < Δ := mul_pos (mul_pos hp hq) (by nlinarith)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg) hv.1
  have hpop (t : ℝ) (ht : t ∈ branches) : t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases (Set.mem_insert_iff.mp ht).elim Or.inl (Or.inr ∘ Set.mem_singleton_iff.mp) with rfl | rfl
    · exact (branch_mem hv).1
    · exact (branch_mem hv).2
  have hbranch (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      2 * Real.sqrt (t * (1 - t)) = v ↔ t ∈ branches := by
    simpa [branches, tPlus, tMinus, d] using branch ht hv
  have hpos (t : ℝ) (ht : t ∈ branches) : 0 < h t + B ∧ 0 < h t - B := by
    have hmin := (phase_data hp hq hg hg1 (hpop t ht) ((hbranch t (hpop t ht)).2 ht)).2
    change 0 < h t - B at hmin
    exact ⟨by linarith, hmin⟩
  have htPlus : tPlus ∈ branches := Set.mem_insert _ _
  have htMinus : tMinus ∈ branches := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hformula (t : ℝ) : 2 * h t = 1 - (p - q) * (2 * t - 1) := by
    dsimp [h]
    linear_combination hpq
  have hmin (t : ℝ) (ht : t ∈ branches) : U ≤ h t - B := by
    have hab : (p - q) * (2 * t - 1) ≤ |p - q| * d := by
      rcases (Set.mem_insert_iff.mp ht).elim Or.inl (Or.inr ∘ Set.mem_singleton_iff.mp) with rfl | rfl
      · have := mul_le_mul_of_nonneg_right (le_abs_self (p - q)) hd
        dsimp [tPlus]
        linarith only [this]
      · have := mul_le_mul_of_nonneg_right (neg_le_abs (p - q)) hd
        dsimp [tMinus]
        linarith only [this]
    dsimp [U]
    linarith [hformula t]
  have hminAttained : ∃ t ∈ branches, U = h t - B := by
    rcases le_total q p with hqp | hpq'
    · refine ⟨tPlus, htPlus, ?_⟩
      rw [show U = (1 - (p - q) * d) / 2 - B by
        simp [U, abs_of_nonneg (sub_nonneg.mpr hqp)]]
      dsimp [h, tPlus]
      linear_combination -hpq / 2
    · refine ⟨tMinus, htMinus, ?_⟩
      rw [show U = (1 + (p - q) * d) / 2 - B by
        dsimp [U]
        rw [abs_of_nonpos (sub_nonpos.mpr hpq')]
        ring]
      dsimp [h, tMinus]
      linear_combination -hpq / 2
  obtain ⟨best, hbest, hbestEq⟩ := hminAttained
  have hU : 0 < U := hbestEq ▸ (hpos best hbest).2
  have hUpper : 2 * Δ / (1 - |p - q| * d - 2 * B) = Δ / U := by
    rw [show 1 - |p - q| * d - 2 * B = 2 * U by dsimp [U]; ring]
    field_simp
  have hlocal (t : ℝ) (ht : t ∈ branches) (s : ℝ) :
      (∃ m : Readout, probability p q g m = s ∧ population p q g m = t ∧
        visibility p q g m = v) ↔ s ∈ probabilityInterval Δ (h t) B := by
    have hp' := hpos t ht
    constructor
    · rintro ⟨m, rfl, he, he'⟩
      obtain ⟨_, _, hc, heq, _⟩ := readout_data hp hq hg hg1 m
      rw [he'] at hc
      rw [he] at heq
      obtain ⟨hcl, hcr⟩ := abs_le.mp hc
      exact ⟨(div_le_iff₀ hp'.1).2 (by dsimp [h, B, Δ]; linarith),
        (le_div_iff₀ hp'.2).2 (by dsimp [h, B, Δ]; linarith)⟩
    · intro hs
      have hs' := lt_of_lt_of_le (div_pos hΔ hp'.1) hs.1
      exact realize_probability hp hq hg hg1 (hpop t ht) ((hbranch t (hpop t ht)).2 ht) hs'
        ((le_div_iff₀ hp'.2).1 hs.2) ((div_le_iff₀ hp'.1).1 hs.1)
  change (∀ m : Readout, 0 < probability p q g m) ∧
    (∀ t ∈ branches, 0 < h t + B ∧ 0 < h t - B) ∧
    (∀ t ∈ branches, ∀ s : ℝ, _) ∧ _ ∧ _ ∧ _ ∧
    (∃ m : Readout, probability p q g m = 2 * Δ / (1 - |p - q| * d - 2 * B) ∧ _) ∧
    (∀ m : Readout, visibility p q g m = v →
      probability p q g m ≤ 2 * Δ / (1 - |p - q| * d - 2 * B) ∧ _)
  rw [hUpper]
  refine ⟨fun m => (readout_data hp hq hg hg1 m).1, hpos, hlocal, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨m, hm, hv'⟩
      have ht := (readout_data hp hq hg hg1 m).2.1
      have hb := (hbranch _ ht).1 hv'
      have hs := (hlocal _ hb s).1 ⟨m, hm, rfl, hv'⟩
      rcases (Set.mem_insert_iff.mp hb).elim Or.inl (Or.inr ∘ Set.mem_singleton_iff.mp) with hb | hb
      · exact Or.inl (by simpa only [hb] using hs)
      · exact Or.inr (by simpa only [hb] using hs)
    · rintro (hs | hs)
      · obtain ⟨m, hm, _, hv'⟩ := (hlocal _ htPlus s).2 hs
        exact ⟨m, hm, hv'⟩
      · obtain ⟨m, hm, _, hv'⟩ := (hlocal _ htMinus s).2 hs
        exact ⟨m, hm, hv'⟩
  · rw [intervals_intersect hΔ hB (hpos tPlus htPlus).2 (hpos tMinus htMinus).2]
    have he : h tPlus - h tMinus = (q - p) * d := by dsimp [h, tPlus, tMinus]; ring
    rw [he, abs_mul, abs_of_nonneg hd, abs_sub_comm q p]
  · have he : h tPlus - B - (h tMinus - B) = (q - p) * d := by
      dsimp [h, tPlus, tMinus]
      ring
    have hde : d = 0 ↔ v = 1 := by
      have hv0 := hv.1
      have hv1 := hv.2
      have hd2 : d ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by nlinarith)
      constructor
      · intro hh
        rw [hh] at hd2
        nlinarith
      · intro hh
        simp [d, hh]
    have hi : Δ / (h tPlus - B) = Δ / (h tMinus - B) ↔ (q - p) * d = 0 := by
      rw [← he, sub_eq_zero,
        div_eq_div_iff (hpos _ htPlus).2.ne' (hpos _ htMinus).2.ne']
      simp [hΔ.ne', eq_comm]
    rw [ne_eq, hi, mul_eq_zero, sub_eq_zero, hde, not_or]
    exact and_congr (by rw [eq_comm]) ⟨fun h => lt_of_le_of_ne hv.2 h, fun h => h.ne⟩
  · have hposBest := hpos best hbest
    have hstep : Δ / (h best + B) ≤ Δ / U := by
      apply (div_le_div_iff₀ hposBest.1 hU).2
      apply mul_le_mul_of_nonneg_left _ hΔ.le
      linarith
    obtain ⟨m, hm, _, hv'⟩ := (hlocal best hbest (Δ / U)).2
      ⟨hstep, by rw [← hbestEq]⟩
    exact ⟨m, hm, hv'⟩
  · intro m hv'
    obtain ⟨hs, ht, hc, he, hAlign⟩ := readout_data hp hq hg hg1 m
    rw [hv'] at hc hAlign
    let s := probability p q g m
    let t := population p q g m
    let C := 2 * Real.sqrt (p * q) * g * cross (leftAmplitude p m) (rightAmplitude q g m)
    change |C| ≤ s * B at hc
    change s * h t - C = Δ at he
    change (C = s * B ↔ B = 0 ∨ aligned p q g m) at hAlign
    have hle := hmin t ((hbranch t ht).1 hv')
    have hphase := (abs_le.mp hc).2
    have hdif : 0 ≤ s * (h t - B - U) := mul_nonneg hs.le (sub_nonneg.mpr hle)
    have hsplit : Δ - s * U = s * (h t - B - U) + (s * B - C) := by linarith
    refine ⟨(le_div_iff₀ hU).2 (by linarith), ?_⟩
    rw [eq_div_iff hU.ne', ← hAlign]
    constructor
    · intro hm
      have hzero : s * (h t - B - U) = 0 := by linarith
      have hpopEq := (mul_eq_zero.mp hzero).resolve_left hs.ne'
      refine ⟨?_, by linarith⟩
      dsimp [U] at hpopEq
      linarith [hformula t]
    · rintro ⟨hpopEq, hphaseEq⟩
      have hh : h t - B - U = 0 := by
        dsimp [U]
        linarith [hformula t]
      rw [hh, mul_zero, hphaseEq] at hsplit
      linarith

#print axioms probability_visibility

end D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure
