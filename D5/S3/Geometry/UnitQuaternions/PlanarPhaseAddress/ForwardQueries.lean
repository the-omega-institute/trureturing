/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ForwardQueries
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ForwardQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four forward queries cannot identify positive fixed-marginal tables, and a balanced Ramsey readout extracts each measured harmonic. -/

import Mathlib.Algebra.Order.Field.Pi
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics
import Mathlib.Algebra.Polynomial.Eval.Degree

open Matrix
open scoped BigOperators ComplexConjugate

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

noncomputable section

inductive ForwardCircuit (I : Type*) : ℕ → Type _
  | prepare (state : I → ℂ) : ForwardCircuit I 0
  | step {q : ℕ} (previous : ForwardCircuit I q) (sensitive : I → Bool)
      (control : Matrix I I ℂ) : ForwardCircuit I (q+1)

variable {I : Type*} [Fintype I]

def ForwardCircuit.amplitudes (z : ℂ) : {q : ℕ} → ForwardCircuit I q → I → ℂ
  | 0, .prepare ψ, i => ψ i
  | _q+1, .step previous sensitive control, i =>
    ∑ j : I, control i j * (if sensitive j then z else 1) * previous.amplitudes z j

def ForwardCircuit.amplitudePolynomial : {q : ℕ} → ForwardCircuit I q → I → Polynomial ℂ
  | 0, .prepare ψ, i => Polynomial.C (ψ i)
  | _q+1, .step previous sensitive control, i =>
    ∑ j : I, Polynomial.C (control i j) * (if sensitive j then Polynomial.X else 1) *
      previous.amplitudePolynomial j

theorem ForwardCircuit.amplitude_eval (z : ℂ) {q : ℕ} (c : ForwardCircuit I q) (i : I) :
    (c.amplitudePolynomial i).eval z = c.amplitudes z i := by
  induction c generalizing i with
  | prepare => simp [ForwardCircuit.amplitudePolynomial, ForwardCircuit.amplitudes]
  | step previous sensitive control ih =>
    simp only [ForwardCircuit.amplitudePolynomial, ForwardCircuit.amplitudes,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, ih]
    apply Finset.sum_congr rfl
    intro j _
    cases sensitive j <;> simp

theorem ForwardCircuit.amplitude_degree {q : ℕ} (c : ForwardCircuit I q) (i : I) :
    (c.amplitudePolynomial i).natDegree ≤ q := by
  induction c generalizing i with
  | prepare => simp [ForwardCircuit.amplitudePolynomial]
  | step previous sensitive control ih =>
    simp only [ForwardCircuit.amplitudePolynomial]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro j _
    have bound : (Polynomial.C (control i j) * (if sensitive j then Polynomial.X else 1)).natDegree ≤ 1 := by
      apply Polynomial.natDegree_mul_le.trans
      simp only [Polynomial.natDegree_C, zero_add]
      cases sensitive j <;> simp
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add bound (ih j))).trans (by omega)

def ForwardCircuit.signedOutput {q : ℕ} (c : ForwardCircuit I q)
    (difference : Phase → ℝ) (i j : I) : ℂ :=
  ∑ p : Phase, (difference p : ℂ) * c.amplitudes (node p) i * conj (c.amplitudes (node p) j)

private theorem signed_moment_zero (x : Phase → ℝ) {q : ℕ}
    (h : ∀ j : ℕ, j ≤ q → moment x j = 0) (a b : ℕ) (ha : a ≤ q) (hb : b ≤ q) :
    moment x ((a : ℤ) - b) = 0 := by
  by_cases order : b ≤ a
  · rw [show ((a:ℤ)-b) = ((a-b:ℕ):ℤ) by omega]
    exact h _ (by omega)
  · rw [show ((a:ℤ)-b) = -((b-a:ℕ):ℤ) by omega, opposite_moment, h _ (by omega), map_zero]

private theorem phase_cancel (x : Phase → ℝ) (a b : ℕ) (u v : ℂ) :
    (∑ p : Phase, (x p : ℂ) * ((node p) ^ a * u * (v * (conj (node p)) ^ b))) =
      (u*v) * moment x ((a:ℤ)-b) := by
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← node_inv]
  simp only [← zpow_natCast, inv_zpow, ← zpow_neg]
  have eq : (node p)^((a:ℤ)-b) = (node p)^(a:ℤ) * (node p)^(-(b:ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (node_nonzero p)]
  rw [eq]
  ring

theorem ForwardCircuit.signed_output_depends_on_moments {q : ℕ} (c : ForwardCircuit I q)
    (x : Phase → ℝ) (h : ∀ k : ℕ, k ≤ q → moment x k = 0) (i j : I) :
    c.signedOutput x i j = 0 := by
  let ui := c.amplitudePolynomial i
  let uj := c.amplitudePolynomial j
  have ei (p : Phase) : c.amplitudes (node p) i =
      ∑ a ∈ Finset.range (q+1), (node p)^a * ui.coeff a := by
    rw [← c.amplitude_eval]
    simpa [ui, mul_comm] using Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (c.amplitude_degree i)) (node p)
  have ej (p : Phase) : c.amplitudes (node p) j =
      ∑ b ∈ Finset.range (q+1), (node p)^b * uj.coeff b := by
    rw [← c.amplitude_eval]
    simpa [uj, mul_comm] using Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (c.amplitude_degree j)) (node p)
  unfold ForwardCircuit.signedOutput
  simp_rw [ei, ej, map_sum, map_mul, map_pow]
  have distribute (p : Phase) :
      (x p : ℂ) * (∑ a ∈ Finset.range (q+1), node p ^ a * ui.coeff a) *
        (∑ b ∈ Finset.range (q+1), conj (node p) ^ b * conj (uj.coeff b)) =
      ∑ a ∈ Finset.range (q+1), ∑ b ∈ Finset.range (q+1),
        (x p : ℂ) * (node p ^ a * ui.coeff a * (conj (uj.coeff b) * conj (node p) ^ b)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [distribute]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Phase)) (t := Finset.range (q+1)),
    phase_cancel]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rw [signed_moment_zero x h a b (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hb)), mul_zero]

end
end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability

open scoped BigOperators ComplexConjugate

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

noncomputable section

private def equalArm : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private def ramseyCircuit : (j : ℕ) → ForwardCircuit (Fin 2) j
  | 0 => .prepare (fun _ => equalArm)
  | j+1 => .step (ramseyCircuit j) (fun i => decide (i = 1)) 1

private theorem ramsey_amplitudes (z : ℂ) (j : ℕ) (i : Fin 2) :
    (ramseyCircuit j).amplitudes z i = (if i = 1 then z ^ j else 1) * equalArm := by
  induction j with
  | zero => simp [ramseyCircuit, ForwardCircuit.amplitudes]
  | succ j ih =>
    simp only [ramseyCircuit, ForwardCircuit.amplitudes, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, decide_eq_true_eq]
    by_cases hi : i = 1
    · subst i
      simp [ih, pow_succ, mul_assoc, mul_left_comm]
    · simp [hi, ih]

private theorem arm_norm : equalArm * conj equalArm = (2 : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [equalArm, map_inv₀, Complex.conj_ofReal, ← pow_two, inv_pow, h]

/-- The real and imaginary quadratures of the output coherence recover the
order `j` complex harmonic using exactly `j` shared forward calls. -/
theorem ramsey_coherence (p : Phase → ℝ) (j : ℕ) :
    (ramseyCircuit j).signedOutput p 1 0 = moment p j / 2 := by
  unfold ForwardCircuit.signedOutput moment
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro label _
  rw [ramsey_amplitudes, ramsey_amplitudes]
  simp only [ite_true, Fin.zero_ne_one, ite_false, one_mul, zpow_natCast]
  rw [show (p label : ℂ) * (node label ^ j * equalArm) * conj equalArm =
      (p label : ℂ) * node label ^ j * (equalArm * conj equalArm) by ring, arm_norm]

private theorem small_step (p d : Row → Column → ℝ) (positive : ∀ g h, 0 < p g h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g h, 0 < p g h + ε * d g h := by
  let bound (gh : Row × Column) := p gh.1 gh.2 / (|d gh.1 gh.2| + 1)
  have bound_pos (gh : Row × Column) : (0 : ℝ) < bound gh :=
    div_pos (positive _ _) (by positivity)
  obtain ⟨ε, hε, hsmall⟩ := Pi.exists_forall_pos_add_lt bound_pos
  refine ⟨ε, hε, fun g h => ?_⟩
  have hs : ε < p g h / (|d g h| + 1) := by simpa [bound] using hsmall (g,h)
  have hbound := (lt_div_iff₀ (show 0 < |d g h| + 1 by positivity)).mp hs
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (d g h)) hε.le
  linarith

private theorem label_mass_add_step (p d : Row → Column → ℝ) (ε : ℝ) (i : Phase) :
    labelMass (fun g h => p g h + ε * d g h) i =
      labelMass p i + ε * labelMass d i := by
  unfold labelMass
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  ring

private theorem moment_add_step (p d : Phase → ℝ) (ε : ℝ) (j : ℤ) :
    moment (fun i => p i + ε * d i) j = moment p j + (ε : ℂ) * moment d j := by
  unfold moment
  simp [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

set_option maxRecDepth 8000 in
/-- Every strictly positive table has a distinct strictly positive table with the
same marginals and four observations, but with different actual label masses. -/
theorem four_queries_cannot_identify_positive_tables
    (p : Row → Column → ℝ) (positive : ∀ g h, 0 < p g h) :
    ∃ q : Row → Column → ℝ,
      (∀ g h, 0 < q g h) ∧
      (∀ g, ∑ h : Column, q g h = ∑ h : Column, p g h) ∧
      (∀ h, ∑ g : Row, q g h = ∑ g : Row, p g h) ∧
      labelMass q ≠ labelMass p ∧
      (∀ j : ℕ, j ≤ 4 → moment (labelMass q) j = moment (labelMass p) j) ∧
      ∀ (I : Type) [Fintype I] {n : ℕ} (c : ForwardCircuit I n) (_hn : n ≤ 4) (i j : I),
        c.signedOutput (labelMass q - labelMass p) i j = 0 := by
  obtain ⟨v, v_nonzero, v_zero_moments⟩ := four_harmonics_have_nonzero_kernel
  have v_zero_sum : ∑ i : Phase, v i = 0 := by
    have h0 := v_zero_moments 0 (by decide)
    simp [moment] at h0
    exact_mod_cast h0
  obtain ⟨x, hx⟩ := label_surjective_onto_zero_sum v v_zero_sum
  have d_mass : labelMass (cellChange x) = v := by
    funext i
    rw [← observables_eq_label_mass, hx]
  obtain ⟨ε, ε_pos, q_pos⟩ := small_step p (cellChange x) positive
  let q g h := p g h + ε * cellChange x g h
  have qm (i : Phase) : labelMass q i = labelMass p i + ε * v i := by
    rw [label_mass_add_step, d_mass]
  have diff_moment (j : ℕ) (hj : j ≤ 4) : moment (labelMass q - labelMass p) j = 0 := by
    have hdiff : labelMass q - labelMass p = fun i => 0 + ε * v i := by
      funext i
      simp [qm]
    rw [hdiff, moment_add_step, v_zero_moments j hj]
    simp [moment]
  refine ⟨q, q_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    simp [q, Finset.sum_add_distrib, ← Finset.mul_sum, (fixed_marginals x).1 g]
  · intro h
    simp [q, Finset.sum_add_distrib, ← Finset.mul_sum, (fixed_marginals x).2 h]
  · intro same
    apply v_nonzero
    funext i
    have e := (congrFun same i).symm.trans (qm i)
    have prod_zero : ε * v i = 0 := by linarith
    exact (mul_eq_zero.mp prod_zero).resolve_left ε_pos.ne'
  · intro j hj
    have eq : labelMass q = fun i => labelMass p i + ε * v i := funext qm
    rw [eq, moment_add_step, v_zero_moments j hj, mul_zero, add_zero]
  · intro I _ n c hn i j
    exact c.signed_output_depends_on_moments _ (fun k hk => diff_moment k (hk.trans hn)) i j

end
end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
