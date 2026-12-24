/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/Projectors
   mirror-E: none(waiver:symbolic-identities-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex]
   utility: none
   digest: Sine projectors, reversal signs, and Hadamard squares. -/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Tactic

/-! The path projector identities of Viren, arXiv:2612.12347v1, Lemma 2.4. -/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace D5.S3.Quantum.Dynamics.PathUniformMixing

noncomputable section

variable {N : ℕ}

@[expose] public def pathLabel (u : Fin N) : ℤ := (u.val : ℤ) + 1

private theorem label_bounds (u : Fin N) : 1 ≤ pathLabel u ∧ pathLabel u ≤ N := by
  unfold pathLabel
  omega

private theorem label_injective : Function.Injective (pathLabel (N := N)) := by
  intro u v h
  apply Fin.ext
  unfold pathLabel at h
  omega

private theorem label_rev (u : Fin N) : pathLabel u.rev = (N : ℤ) + 1 - pathLabel u := by
  unfold pathLabel
  simp only [Fin.val_rev]
  omega

/-- The Dirichlet sine mode at one-based mode and vertex labels. -/
@[expose] public def sine (r u : Fin N) : ℝ :=
  Real.sin ((pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1))

/-- The outer product of the sine mode with normalization factor `2 / (N + 1)`. -/
@[expose] public def projector (r : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  fun u v => (2 / ((N : ℝ) + 1)) * (sine r u * sine r v)

/-- The reversal permutation, sending one-based vertex `u` to `N + 1 - u`. -/
@[expose] public def reversal (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun u v => if u = v.rev then 1 else 0

/-- The matrix with every entry equal to one. -/
@[expose] public def allOnes (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun _ _ => 1

/-- Reversal sign of the mode with one-based label `r.val + 1`. -/
@[expose] public def modeSign (r : Fin N) : ℝ := (-1) ^ r.val

private def cosine (k : ℤ) (r : Fin N) : ℝ :=
  Real.cos ((k : ℝ) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1))

private theorem sum_cosine (N : ℕ) (k : ℤ) :
    (∑ r : Fin N, cosine k r) =
      if 2 * ((N : ℤ) + 1) ∣ k then (N : ℝ) else if 2 ∣ k then -1 else 0 := by
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  by_cases hk : 2 * ((N : ℤ) + 1) ∣ k
  · rw [ite_eq_left hk]
    obtain ⟨m, hm⟩ := hk
    have hc (r : Fin N) : cosine k r = 1 := by
      rw [cosine, hm, show (((2 * ((N : ℤ) + 1) * m : ℤ) : ℝ) *
          (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1)) =
          ((m * pathLabel r : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp]
      exact Real.cos_int_mul_two_pi _
    simp [hc]
  rw [ite_eq_right hk]
  let x : ℝ := (k : ℝ) * Real.pi / ((N : ℝ) + 1)
  have hs : Real.sin (x / 2) ≠ 0 := by
    intro hz
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
    have he : (k : ℝ) = ((2 * ((N : ℤ) + 1) * m : ℤ) : ℝ) := by
      push_cast
      dsimp [x] at hm
      field_simp at hm
      linear_combination -hm
    exact hk ⟨m, by exact_mod_cast he⟩
  have hsum : Real.sin (x / 2) * (∑ r : Fin N, cosine k r) =
      Real.sin ((N : ℝ) * x / 2) * Real.cos (((N : ℝ) - 1) * x / 2 + x) := by
    have h := Real.sin_mul_sum_cos N x x
    rw [← Fin.sum_univ_eq_sum_range] at h
    convert h using 2
    apply Finset.sum_congr rfl
    intro r _
    unfold cosine pathLabel x
    push_cast
    congr 1
    ring
  have ha : ((N : ℝ) - 1) * x / 2 + x = (k : ℝ) * Real.pi / 2 := by
    dsimp [x]
    field_simp
    <;> ring
  have hb : (N : ℝ) * x / 2 = (k : ℝ) * Real.pi / 2 - x / 2 := by
    dsimp [x]
    field_simp
    <;> ring
  have hz : Real.sin ((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi / 2) = 0 := by
    have h := Real.sin_two_mul ((k : ℝ) * Real.pi / 2)
    rw [show 2 * ((k : ℝ) * Real.pi / 2) = (k : ℝ) * Real.pi by ring,
      Real.sin_int_mul_pi] at h
    linarith
  have he : (∑ r : Fin N, cosine k r) = -Real.cos ((k : ℝ) * Real.pi / 2) ^ 2 := by
    apply mul_left_cancel₀ hs
    rw [hsum, ha, hb, Real.sin_sub]
    linear_combination Real.cos (x / 2) * hz
  rw [he]
  by_cases hp : 2 ∣ k
  · rw [ite_eq_left hp]
    obtain ⟨m, hm⟩ := hp
    rw [hm, show (((2 * m : ℤ) : ℝ) * Real.pi / 2) = (m : ℝ) * Real.pi by push_cast; ring]
    nlinarith [Real.sin_sq_add_cos_sq ((m : ℝ) * Real.pi), Real.sin_int_mul_pi m]
  · rw [ite_eq_right hp]
    have hm : k = 2 * (k / 2) + 1 := by omega
    rw [show (k : ℝ) * Real.pi / 2 = Real.pi / 2 + ((k / 2 : ℤ) : ℝ) * Real.pi by
      have hc : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hm
      conv_lhs => rw [hc]
      ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
    simp

private theorem eq_zero_of_dvd_in_interval {q k : ℤ} (hlo : -q < k) (hhi : k < q)
    (hd : q ∣ k) : k = 0 := by
  by_cases hk : 0 ≤ k
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hk hhi hd
  · have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (m := -k) (n := q)
      (by omega) (by omega) (dvd_neg.mpr hd)
    omega

private theorem sine_product_sum (u v : Fin N) :
    (∑ r : Fin N, sine r u * sine r v) = if u = v then ((N : ℝ) + 1) / 2 else 0 := by
  have h : (∑ r : Fin N, sine r u * sine r v) =
      ((∑ r : Fin N, cosine (pathLabel u - pathLabel v) r) -
        (∑ r : Fin N, cosine (pathLabel u + pathLabel v) r)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    unfold sine cosine
    push_cast
    rw [show ((pathLabel u : ℝ) - (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
        (pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1) -
        (pathLabel r : ℝ) * (pathLabel v : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
      show ((pathLabel u : ℝ) + (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
        (pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1) +
        (pathLabel r : ℝ) * (pathLabel v : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [h, sum_cosine, sum_cosine]
  have hu := label_bounds u
  have hv := label_bounds v
  have ha : ¬ 2 * ((N : ℤ) + 1) ∣ pathLabel u + pathLabel v := by
    intro hd
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  rw [ite_eq_right ha]
  by_cases huv : u = v
  · subst v
    have hp : 2 ∣ pathLabel u + pathLabel u := by omega
    simp [hp]
  · have hd : ¬ 2 * ((N : ℤ) + 1) ∣ pathLabel u - pathLabel v := by
      intro hd
      apply huv
      apply label_injective
      have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
      omega
    rw [ite_eq_right hd, ite_eq_right huv]
    have hp : 2 ∣ pathLabel u - pathLabel v ↔ 2 ∣ pathLabel u + pathLabel v := by omega
    simp [hp]

/-- The normalized sine projectors sum to the identity. -/
public theorem sum_projectors (N : ℕ) : (∑ r : Fin N, projector r) = 1 := by
  ext u v
  simp only [Matrix.sum_apply, projector, Matrix.one_apply, ← Finset.mul_sum, sine_product_sum]
  by_cases h : u = v <;> simp [h, show (N : ℝ) + 1 ≠ 0 by positivity]

private theorem sine_rev (r u : Fin N) : sine r u.rev = modeSign r * sine r u := by
  unfold sine
  rw [label_rev]
  push_cast
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show (pathLabel r : ℝ) * ((N : ℝ) + 1 - (pathLabel u : ℝ)) * Real.pi / ((N : ℝ) + 1) =
      ((r.val + 1 : ℕ) : ℝ) * Real.pi -
        (pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1) by
    unfold pathLabel
    push_cast
    field_simp, Real.sin_nat_mul_pi_sub]
  simp only [modeSign, pow_succ]
  ring

private theorem projector_rev (r u v : Fin N) : projector r u v.rev = modeSign r * projector r u v := by
  unfold projector
  rw [sine_rev]
  ring

/-- The projectors weighted by their reversal signs sum to the path reversal. -/
public theorem sum_signed_projectors (N : ℕ) :
    (∑ r : Fin N, modeSign r • projector r) = reversal N := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← projector_rev, reversal]
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v.rev) (sum_projectors N)
  change (∑ r : Fin N, projector r) u v.rev = _ at h
  simpa only [Matrix.sum_apply, Matrix.one_apply] using h

private theorem sum_cosine_double (N : ℕ) (k : ℤ) :
    (∑ r : Fin N, cosine (2 * k) r) = if (N : ℤ) + 1 ∣ k then (N : ℝ) else -1 := by
  have he : 2 * ((N : ℤ) + 1) ∣ 2 * k ↔ (N : ℤ) + 1 ∣ k :=
    mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)
  rw [sum_cosine]
  simp [he]

private theorem cos_double (r u : Fin N) :
    cosine (2 * pathLabel u) r = 1 - 2 * (sine r u) ^ 2 := by
  unfold cosine sine
  push_cast
  rw [show (2 * (pathLabel u : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
      2 * ((pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1)) by ring,
    Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq ((pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1))]

private theorem cos_double_product (r u v : Fin N) :
    cosine (2 * pathLabel u) r * cosine (2 * pathLabel v) r =
      (cosine (2 * (pathLabel u - pathLabel v)) r + cosine (2 * (pathLabel u + pathLabel v)) r) / 2 := by
  unfold cosine
  push_cast
  rw [show (2 * ((pathLabel u : ℝ) - (pathLabel v : ℝ))) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
      (2 * (pathLabel u : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) -
      (2 * (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
    show (2 * ((pathLabel u : ℝ) + (pathLabel v : ℝ))) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
      (2 * (pathLabel u : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) +
      (2 * (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
      Real.cos_sub, Real.cos_add]
  ring

private theorem projector_sq_scaled (r u v : Fin N) :
    ((N : ℝ) + 1) ^ 2 * (projector r u v) ^ 2 =
      1 - cosine (2 * pathLabel u) r - cosine (2 * pathLabel v) r +
        (cosine (2 * (pathLabel u - pathLabel v)) r + cosine (2 * (pathLabel u + pathLabel v)) r) / 2 := by
  rw [← cos_double_product, cos_double, cos_double]
  unfold projector
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem dvd_label_diff (u v : Fin N) :
    (N : ℤ) + 1 ∣ pathLabel u - pathLabel v ↔ u = v := by
  have hu := label_bounds u
  have hv := label_bounds v
  constructor
  · intro hd
    apply label_injective
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  · rintro rfl
    simp

private theorem dvd_label_sum (u v : Fin N) :
    (N : ℤ) + 1 ∣ pathLabel u + pathLabel v ↔ u = v.rev := by
  have hu := label_bounds u
  have hv := label_bounds v
  constructor
  · intro hd
    have hd' : (N : ℤ) + 1 ∣ pathLabel u + pathLabel v - ((N : ℤ) + 1) := dvd_sub hd (dvd_refl _)
    have hz := eq_zero_of_dvd_in_interval (by omega) (by omega) hd'
    apply label_injective
    rw [label_rev]
    omega
  · intro huv
    rw [huv, label_rev, sub_add_cancel]

/-- The diagonal part of the path mixing expansion is `(J + (I + R) / 2) / (N + 1)`. -/
public theorem sum_hadamard_sq_projectors (N : ℕ) :
    (∑ r : Fin N, projector r ⊙ projector r) =
      (1 / ((N : ℝ) + 1)) • (allOnes N + (1 / 2 : ℝ) • (1 + reversal N)) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.hadamard_apply, ← pow_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, allOnes, Matrix.one_apply, reversal]
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
    (fun r _ => projector_sq_scaled r u v)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp only [sum_cosine_double, dvd_label_diff, dvd_label_sum] at h
  have hu := label_bounds u
  have hv := label_bounds v
  have hn : ¬ (N : ℤ) + 1 ∣ pathLabel u := by
    intro hd
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  have hn' : ¬ (N : ℤ) + 1 ∣ pathLabel v := by
    intro hd
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  rw [ite_eq_right hn, ite_eq_right hn'] at h
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  rw [h]
  split_ifs <;> field_simp <;> ring

end

end D5.S3.Quantum.Dynamics.PathUniformMixing
