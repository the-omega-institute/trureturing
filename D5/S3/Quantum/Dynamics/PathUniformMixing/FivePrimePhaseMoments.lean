/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.Analysis.Fourier.ZMod]
   utility: none
   digest: The finite ambient moments and stretch bound for the intersecting phase law. -/

module

public import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
import Mathlib.Tactic

/-! Moments of independent eleventh roots, with the recurrence obtained by adding one root. -/

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments

open FivePrimePhaseRelations

@[expose] public noncomputable def root (a : ZMod 11) : ℂ := ZMod.stdAddChar a

private theorem norm_root (a : ZMod 11) : ‖root a‖ = 1 := by
  rw [root, ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem conj_root (a : ZMod 11) : conj (root a) = root (-a) := by
  have h : root a * root (-a) = 1 := by
    rw [root, root, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hc : root a * conj (root a) = 1 := by
    simp [Complex.mul_conj', norm_root]
  have hn : root a ≠ 0 := by
    intro hz
    simp [hz] at hc
  exact mul_left_cancel₀ hn (hc.trans h.symm)

private theorem average_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : B → ℂ) : average (fun a => f (e a)) = average f := by
  simp only [average, e.sum_comp, Fintype.card_congr e]

private theorem average_const {A : Type*} [Fintype A] [Nonempty A] (c : ℂ) :
    average (fun _ : A => c) = c := by
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem average_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℂ) :
    average f = average (fun b => average (fun a => f (a, b))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type_right,
    ← Finset.sum_div, div_div]

private theorem average_mul_const {A : Type*} [Fintype A] (f : A → ℂ) (c : ℂ) :
    average (fun a => f a * c) = average f * c := by
  rw [average, ← Finset.sum_mul, average, mul_div_right_comm]

private theorem average_const_mul {A : Type*} [Fintype A] (c : ℂ) (f : A → ℂ) :
    average (fun a => c * f a) = c * average f := by
  simpa only [mul_comm] using average_mul_const f c

private theorem average_sum {A B : Type*} [Fintype A] (s : Finset B) (f : B → A → ℂ) :
    average (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, average (f j) := by
  simp only [average, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem root_power_mean (u v : ℕ) (hu : u ≤ 5) (hv : v ≤ 5) :
    average (fun a => root a ^ u * conj (root a) ^ v) = if u = v then 1 else 0 := by
  have h (a : ZMod 11) : root a ^ u * conj (root a) ^ v =
      root (((u : ZMod 11) - (v : ZMod 11)) * a) := by
    rw [conj_root]
    simp only [root, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul,
      nsmul_eq_mul, mul_neg, sub_eq_add_neg, add_mul, neg_mul]
  simp_rw [h]
  by_cases he : u = v
  · simp only [he, sub_self, zero_mul, root, AddChar.map_zero_eq_one]
    exact average_const 1
  · rw [ite_eq_right he, average]
    have hn : (u : ZMod 11) - (v : ZMod 11) ≠ 0 := by
      intro hz
      have hz' : (((u : ℤ) - (v : ℤ) : ℤ) : ZMod 11) = 0 := by exact_mod_cast hz
      obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hz'
      norm_num at hj
      omega
    have hs (t : ZMod 11) (ht : t ≠ 0) : (∑ a : ZMod 11, root (t * a)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 11 ht)
    rw [hs _ hn, zero_div]

/-- The squared norm of the coordinate sum, expressed in complex arithmetic. -/
@[expose] public noncomputable def energy {I : Type*} [Fintype I] (z : I → ℂ) : ℂ :=
  (∑ i, z i) * conj (∑ i, z i)

/-- The moment on the full torus of independent eleventh roots. -/
private noncomputable def moment (n k : ℕ) : ℂ :=
  average (fun a : Fin n → ZMod 11 => energy (root ∘ a) ^ k)

private theorem moment_step (n k : ℕ) (hk : k ≤ 5) :
    moment (n + 1) k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) ^ 2 * moment n j := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 11)
  rw [moment, ← average_equiv e, average_prod]
  have he (a : ZMod 11) (x : Fin n → ZMod 11) :
      (∑ i, root (e (a, x) i)) = (∑ i, root (x i)) + root a := by
    rw [Fin.sum_univ_succ]
    exact add_comm _ _
  have hmoment (x : Fin n → ZMod 11) :
      average (fun a : ZMod 11 => energy (root ∘ e (a, x)) ^ k) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) ^ 2 * energy (root ∘ x) ^ j := by
    let s := ∑ i, root (x i)
    simp only [energy, Function.comp_apply, he, map_add, mul_pow]
    change average (fun a => (s + root a)^k * (conj s + conj (root a))^k) = _
    simp_rw [add_pow, Finset.sum_mul_sum, average_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hterm (l : ℕ) :
        average (fun a : ZMod 11 =>
          s ^ j * root a ^ (k - j) * ↑(k.choose j) *
            (conj s ^ l * conj (root a) ^ (k - l) * ↑(k.choose l))) =
          (s ^ j * conj s ^ l * ↑(k.choose j) * ↑(k.choose l)) *
            (if k - j = k - l then 1 else 0) := by
      rw [← root_power_mean _ _ (by omega) (by omega), ← average_const_mul]
      congr 1
      funext a
      ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp only [eq_self, ite_true, mul_one, s]
      ring
    · intro l hl hlj
      have hj' := Finset.mem_range.mp hj
      have hl' := Finset.mem_range.mp hl
      have hne : k - j ≠ k - l := by omega
      simp only [ite_eq_right hne, mul_zero]
  simp_rw [hmoment, average_sum, average_const_mul, moment]

private theorem moment_zero (k : ℕ) : moment 0 k = if k = 0 then 1 else 0 := by
  simp only [moment, energy, Finset.univ_eq_empty, Finset.sum_empty, map_zero, mul_zero]
  rw [average_const]
  split_ifs with h
  · simp [h]
  · simp [zero_pow h]

private theorem moment_0 (n : ℕ) : moment n 0 = 1 := by
  simpa only [moment, pow_zero] using (average_const (A := Fin n → ZMod 11) 1)

private theorem moment_1 (n : ℕ) : moment n 1 = n := by
  induction n with
  | zero => norm_num [moment_zero]
  | succ n ih =>
    rw [moment_step n 1 (by decide)]
    norm_num [Finset.sum_range_succ, moment_0, ih]
    ring

private theorem moment_2 (n : ℕ) : moment n 2 = 2 * (n : ℂ)^2 - n := by
  induction n with
  | zero => norm_num [moment_zero]
  | succ n ih =>
    rw [moment_step n 2 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, moment_0, moment_1, ih]
    ring

private theorem moment_3 (n : ℕ) : moment n 3 = 6 * (n : ℂ)^3 - 9 * (n : ℂ)^2 + 4 * n := by
  induction n with
  | zero => norm_num [moment_zero]
  | succ n ih =>
    rw [moment_step n 3 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, moment_0, moment_1, moment_2, ih]
    ring

private theorem moment_4 (n : ℕ) : moment n 4 =
    24 * (n : ℂ)^4 - 72 * (n : ℂ)^3 + 82 * (n : ℂ)^2 - 33 * n := by
  induction n with
  | zero => norm_num [moment_zero]
  | succ n ih =>
    rw [moment_step n 4 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, moment_0, moment_1, moment_2, moment_3, ih]
    ring

private theorem moment_5 (n : ℕ) : moment n 5 =
    120 * (n : ℂ)^5 - 600 * (n : ℂ)^4 + 1250 * (n : ℂ)^3 - 1225 * (n : ℂ)^2 + 456 * n := by
  induction n with
  | zero => norm_num [moment_zero]
  | succ n ih =>
    rw [moment_step n 5 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, moment_0, moment_1, moment_2, moment_3,
      moment_4, ih]
    ring

@[expose] public def F0 (m : ℝ) : ℝ := 93*m^4 - 21*m^3 + 10*m^2 - 33*m
@[expose] public def F1 (m : ℝ) : ℝ := 39*m^5 - 33*m^4 + 218*m^3 - 631*m^2 + 456*m
@[expose] public def correction (m : ℝ) : ℝ := 576 * (m - 2) * (m - 7)
@[expose] public def normalizer (m : ℝ) : ℝ := F0 m + correction m
@[expose] public noncomputable def stretch (m : ℝ) : ℝ :=
  2 * (m * F0 m - F1 m) / ((m - 1) * normalizer m)

@[expose] public noncomputable def densityPolynomial (m x : ℂ) : ℂ := (x^2 - 9*m*x + 15*m^2)^2

private theorem average_add {A : Type*} [Fintype A] (f g : A → ℂ) :
    average (fun a => f a + g a) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, add_div]

private theorem average_sub {A : Type*} [Fintype A] (f g : A → ℂ) :
    average (fun a => f a - g a) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

private theorem density_expand (m x : ℂ) :
    densityPolynomial m x = x^4 - (18*m)*x^3 + (111*m^2)*x^2 -
      (270*m^3)*x + 225*m^4 := by unfold densityPolynomial; ring

/-- Exact ambient density and energy-weighted density means. -/
public theorem ambient_density_moments (n : ℕ) :
    (average (fun a : Fin n → ZMod 11 => densityPolynomial n (energy (root ∘ a))) =
      (F0 n : ℝ)) ∧
    (average (fun a : Fin n → ZMod 11 =>
      energy (root ∘ a) * densityPolynomial n (energy (root ∘ a))) = (F1 n : ℝ)) := by
  let X (a : Fin n → ZMod 11) := energy (root ∘ a)
  change average (fun a => densityPolynomial n (X a)) = _ ∧
    average (fun a => X a * densityPolynomial n (X a)) = _
  have h1 : average X = moment n 1 := by simp only [moment, pow_one, X]
  constructor
  · simp only [density_expand, average_add, average_sub, average_const_mul, average_const]
    change moment n 4 - _ * moment n 3 + _ * moment n 2 - _ * average X + _ = _
    rw [h1, moment_4, moment_3, moment_2, moment_1]
    simp only [F0]
    push_cast
    ring
  · have h (x : ℂ) : x * densityPolynomial n x =
        x^5 - (18*(n : ℂ))*x^4 + (111*(n : ℂ)^2)*x^3 -
          (270*(n : ℂ)^3)*x^2 + (225*(n : ℂ)^4)*x := by rw [density_expand]; ring
    simp only [h, average_add, average_sub, average_const_mul]
    change moment n 5 - _ * moment n 4 + _ * moment n 3 - _ * moment n 2 +
      _ * average X = _
    rw [h1, moment_5, moment_4, moment_3, moment_2, moment_1]
    simp only [F1]
    push_cast
    ring

/-- The proposed normalizer is positive and gives strict stretch greater than 36/31. -/
public theorem normalizer_and_stretch {m : ℝ} (hm : 32 ≤ m) :
    0 < normalizer m ∧ normalizer m < 93*m^4 ∧ 36/31 < stretch m := by
  have hm0 : 0 < m := by linarith
  have hF : 0 < F0 m := by
    unfold F0
    have h1 : 0 < (93*m - 21)*m^3 := mul_pos (by linarith) (by positivity)
    have h2 : 0 < (10*m - 33)*m := mul_pos (by linarith) hm0
    linarith only [h1, h2]
  have hC : 0 < correction m := by
    unfold correction
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hZ : 0 < normalizer m := add_pos hF hC
  have hZm : normalizer m < 93*m^4 := by
    unfold normalizer F0 correction
    have h1 : 0 < (21*m - 586)*m^2 := mul_pos (by linarith) (by positivity)
    have h2 : 0 < 5217*m - 8064 := by linarith
    linarith only [h1, h2]
  have hgap : 15*m^5 < (m+1)*F0 m - 2*F1 m - (m-1)*correction m := by
    have hid : (m+1)*F0 m - 2*F1 m - (m-1)*correction m =
        15*m^5 + (138*m-1023)*m^3 + (6999*m-14193)*m + 8064 := by
      unfold F0 F1 correction
      ring
    rw [hid]
    have h1 : 0 < (138*m-1023)*m^3 := mul_pos (by linarith) (by positivity)
    have h2 : 0 < (6999*m-14193)*m := mul_pos (by linarith) hm0
    linarith only [h1, h2]
  have hm1 : 0 < m - 1 := by linarith
  have hden : 0 < (m-1)*normalizer m := mul_pos hm1 hZ
  have hupper : (m-1)*normalizer m < 93*m^5 := by
    calc
      _ < m * normalizer m := mul_lt_mul_of_pos_right (by linarith) hZ
      _ < m * (93*m^4) := mul_lt_mul_of_pos_left hZm hm0
      _ = _ := by ring
  refine ⟨hZ, hZm, ?_⟩
  apply (lt_div_iff₀ hden).2
  change 36 / 31 * ((m - 1) * normalizer m) < 2 * (m * F0 m - F1 m)
  simp only [normalizer] at hupper ⊢
  linarith only [hgap, hupper]

end D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments
