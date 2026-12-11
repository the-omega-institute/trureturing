/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Four complete graph factors admit a split recurrence and bounded reduction. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.Classification

/-! Spectral reduction for four complete graph factors. -/

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator Classical
open D5.S3.Quantum.Dynamics.ProjectionProbabilityFlow (hamiltonianPropagator)

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

def fourGraph (a b c d : ℕ) := tensorGraph (tripleGraph a b c) (complete d)

def fourBox (a b c d : ℕ) := (boxTriple a b c).boxProd (complete d)

/-- Add a complete factor to a normalized direct-product spectrum. -/
def spectralStep (a : ℕ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  (F ((a : ℝ) * t) + (a : ℂ) * F (-t)) / ((a : ℂ) + 1)

def fourSpectrum (a b c d : ℕ) : ℝ → ℂ :=
  spectralStep d (tripleSpectrum a b c)

private theorem diag_from_projections {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]
    (A : Matrix V V ℂ) (P : S → Matrix V V ℂ) (e : S → ℂ)
    (hs : ∑ s, P s = 1) (hp : ∀ s, A * P s = e s • P s) (u : V) (t : ℝ) :
    hamiltonianPropagator A (-t) u u = ∑ s, phase t (e s) * P s u u := by
  have he : (Pi.single u 1 : V → ℂ) = ∑ s, (P s).col u := by
    funext v
    have h := congrArg (fun M : Matrix V V ℂ => M v u) hs
    simpa [Matrix.sum_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm
  have h := congrFun (congrArg ((hamiltonianPropagator A (-t)).mulVec) he) u
  simpa only [Matrix.mulVec_single_one, Matrix.mulVec_sum, exp_col_of_eigenmatrix _ _ _ (hp _),
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using h

private theorem tensor_sum {V W S T : Type} [DecidableEq V] [DecidableEq W]
    [Fintype S] [Fintype T] (P : S → Matrix V V ℂ) (Q : T → Matrix W W ℂ)
    (hP : ∑ s, P s = 1) (hQ : ∑ r, Q r = 1) :
    ∑ sr : S × T, P sr.1 ⊗ₖ Q sr.2 = 1 := by
  let B : Matrix V V ℂ →ₗ[ℂ] Matrix W W ℂ →ₗ[ℂ] Matrix (V × W) (V × W) ℂ :=
    Matrix.kroneckerBilinear
  rw [Fintype.sum_prod_type]
  have h (s : S) : ∑ r, P s ⊗ₖ Q r = P s ⊗ₖ (∑ r, Q r) := by
    classical
    exact (map_sum (B (P s)) _ _).symm
  simp_rw [h, hQ]
  have hk : ∑ s, P s ⊗ₖ (1 : Matrix W W ℂ) =
      (∑ s, P s) ⊗ₖ (1 : Matrix W W ℂ) := by
    classical
    exact (map_sum (B.flip (1 : Matrix W W ℂ)) _ _).symm
  rw [hk, hP, Matrix.one_kronecker_one]

private theorem tensor_eigen {V W : Type} [Fintype V] [Fintype W]
    (A P : Matrix V V ℂ) (B Q : Matrix W W ℂ) (e f : ℂ)
    (hP : A * P = e • P) (hQ : B * Q = f • Q) :
    (A ⊗ₖ B) * (P ⊗ₖ Q) = (e * f) • (P ⊗ₖ Q) := by
  rw [← Matrix.mul_kronecker_mul, hP, hQ,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]


private theorem phase_scale_time (t r : ℝ) (e : ℂ) :
    phase (r * t) e = phase t ((r : ℂ) * e) := by
  unfold phase
  push_cast
  ring_nf

private theorem tensor_complete_step {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]
    (G : SimpleGraph V) (P : S → Matrix V V ℂ) (e : S → ℂ)
    (hs : ∑ s, P s = 1) (he : ∀ s, G.adjMatrix ℂ * P s = e s • P s)
    (d : ℕ) (u : V × Fin (d + 1)) (t : ℝ) :
    amplitude (tensorGraph G (complete d)) u t =
      spectralStep d (amplitude G u.1) t := by
  unfold amplitude spectralStep
  dsimp only
  rw [tensorGraph_adjMatrix, complete_adjMatrix,
    diag_from_projections _ _ (fun sr : S × Bool => e sr.1 * eig d sr.2)
      (tensor_sum P _ hs (projector_sum d))
      (fun sr => tensor_eigen _ _ _ _ _ _ (he sr.1) (clique_mul_proj d sr.2)),
    diag_from_projections _ _ _ hs he, diag_from_projections _ _ _ hs he]
  rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fintype.sum_bool, Matrix.kroneckerMap_apply, proj_diag, eig, wt,
    Bool.false_eq_true, ite_false, ite_true, phase_scale_time, Complex.ofReal_natCast]
  have hn : phase (-t) (e s) = phase t (-(e s)) := by
    simpa using phase_scale_time t (-1) (e s)
  rw [hn, mul_neg_one, mul_comm (d : ℂ) (e s)]
  ring

private theorem pairStep (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    amplitude (pairGraph a b) u t = spectralStep b (amplitude (complete a) u.1) t :=
  tensor_complete_step (complete a) (proj a) (eig a) (projector_sum a)
    (by simpa only [complete_adjMatrix] using clique_mul_proj a) b u t

private theorem tripleStep (a b c : ℕ) (u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) (t : ℝ) :
    amplitude (tripleGraph a b c) u t = spectralStep c (amplitude (pairGraph a b) u.1) t := by
  let P (s : Bool × Bool) := proj a s.1 ⊗ₖ proj b s.2
  have hs : ∑ s, P s = 1 := tensor_sum _ _ (projector_sum a) (projector_sum b)
  have he (s : Bool × Bool) : (pairGraph a b).adjMatrix ℂ * P s =
      (eig a s.1 * eig b s.2) • P s := by
    rw [pairGraph, tensorGraph_adjMatrix, complete_adjMatrix, complete_adjMatrix]
    exact tensor_eigen _ _ _ _ _ _ (clique_mul_proj a s.1) (clique_mul_proj b s.2)
  exact tensor_complete_step (pairGraph a b) P _ hs he c u t

/-- The direct four-factor graph has the normalized split recurrence. -/
theorem four_amplitude_eq_step (a b c d : ℕ)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ) :
    amplitude (fourGraph a b c d) u t =
      spectralStep d (amplitude (tripleGraph a b c) u.1) t := by
  let P (s : Bool × Bool) := proj a s.1 ⊗ₖ proj b s.2
  let Q (s : (Bool × Bool) × Bool) := P s.1 ⊗ₖ proj c s.2
  have hs : ∑ s, P s = 1 := tensor_sum _ _ (projector_sum a) (projector_sum b)
  have hp (s : Bool × Bool) :=
    tensor_eigen _ _ _ _ _ _ (clique_mul_proj a s.1) (clique_mul_proj b s.2)
  have hq : ∑ s, Q s = 1 := tensor_sum P _ hs (projector_sum c)
  have he (s : (Bool × Bool) × Bool) : (tripleGraph a b c).adjMatrix ℂ * Q s =
      ((eig a s.1.1 * eig b s.1.2) * eig c s.2) • Q s := by
    rw [tripleGraph, pairGraph, tensorGraph_adjMatrix, tensorGraph_adjMatrix,
      complete_adjMatrix, complete_adjMatrix, complete_adjMatrix]
    exact tensor_eigen _ _ _ _ _ _ (hp s.1) (clique_mul_proj c s.2)
  exact tensor_complete_step (tripleGraph a b c) Q _ hq he d u t

theorem four_amplitude_eq_spectrum (a b c d : ℕ)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ) :
    amplitude (fourGraph a b c d) u t = fourSpectrum a b c d t := by
  rw [four_amplitude_eq_step, fourSpectrum, spectralStep, spectralStep,
    triple_amplitude_eq_spectrum, triple_amplitude_eq_spectrum]


private theorem norm_nat_succ (a : ℕ) : ‖(a : ℂ) + 1‖ = (a : ℝ) + 1 := by
  simpa only [Nat.cast_succ] using Complex.norm_natCast (n := a + 1)

private theorem spectralStep_upper (a : ℕ) (F : ℝ → ℂ)
    (hF : ∀ t, ‖F t‖ ≤ 1) (t : ℝ) : ‖spectralStep a F t‖ ≤ 1 := by
  rw [spectralStep, norm_div, norm_nat_succ, div_le_iff₀ (by positivity), one_mul]
  have h := norm_add_le (F ((a : ℝ) * t)) ((a : ℂ) * F (-t))
  rw [norm_mul, Complex.norm_natCast] at h
  calc
    _ ≤ ‖F ((a : ℝ) * t)‖ + (a : ℝ) * ‖F (-t)‖ := h
    _ ≤ 1 + (a : ℝ) * 1 := add_le_add (hF _) (mul_le_mul_of_nonneg_left (hF _) (by positivity))
    _ = _ := by ring

/-- Reverse triangle estimate for any uniform real lower bound on the preceding spectrum. -/
private theorem spectralStep_lower (a : ℕ) (F : ℝ → ℂ) (L : ℝ)
    (hF : ∀ t, ‖F t‖ ≤ 1) (hL : ∀ t, L ≤ ‖F t‖) (t : ℝ) :
    ((a : ℝ) * L - 1) / ((a : ℝ) + 1) ≤ ‖spectralStep a F t‖ := by
  rw [spectralStep, norm_div, norm_nat_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := norm_sub_norm_le ((a : ℂ) * F (-t)) (-(F ((a : ℝ) * t)))
  rw [norm_mul, Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm] at h
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (hL _) (by positivity)) (hF _)) h

private theorem complete_upper (a : ℕ) (u : Fin (a + 1)) (t : ℝ) :
    ‖amplitude (complete a) u t‖ ≤ 1 := by
  rw [complete_amplitude, norm_div, norm_nat_succ, div_le_iff₀ (by positivity), one_mul]
  have h := norm_add_le (phase t a) ((a : ℂ) * phase t (-1))
  rw [norm_mul, Complex.norm_natCast,
    show ‖phase t a‖ = 1 by exact_mod_cast phase_norm t (a : ℝ),
    show ‖phase t (-1)‖ = 1 by exact_mod_cast phase_norm t (-1), mul_one] at h
  simpa only [add_comm (1 : ℝ) (a : ℝ)] using h

private theorem pair_upper' (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    ‖amplitude (pairGraph a b) u t‖ ≤ 1 := by
  rw [pairStep]
  exact spectralStep_upper b _ (complete_upper a u.1) t

theorem triple_amplitude_upper (a b c : ℕ) (u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1))
    (t : ℝ) : ‖amplitude (tripleGraph a b c) u t‖ ≤ 1 := by
  rw [tripleStep]
  exact spectralStep_upper c _ (pair_upper' a b u.1) t

/-- Fraction of the single-factor spectral weight at eigenvalue −1. -/
def negativeWeight (a : ℕ) : ℝ := (a : ℝ) / ((a : ℝ) + 1)

private theorem negativeWeight_nonneg (a : ℕ) : 0 ≤ negativeWeight a := by
  unfold negativeWeight
  positivity

private theorem negativeWeight_mono : Monotone negativeWeight := by
  intro a b hab
  have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  unfold negativeWeight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

private theorem pair_dominance (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    2 * (negativeWeight a * negativeWeight b) - 1 ≤ ‖amplitude (pairGraph a b) u t‖ := by
  have h := (direct_product_sedentariness a b ha hb u).2.1 t
  have he : amplitude (pairGraph a b) u t = hamiltonianPropagator (direct a b) (-t) u u := by
    unfold amplitude pairGraph
    rw [tensorGraph_adjMatrix, complete_adjMatrix, complete_adjMatrix]
    rfl
  rw [he]
  convert h using 1
  unfold negativeWeight
  field_simp
  ring

private theorem step_dominance_identity (a : ℕ) (w : ℝ) :
    ((a : ℝ) * (2 * w - 1) - 1) / ((a : ℝ) + 1) =
      2 * (w * negativeWeight a) - 1 := by
  unfold negativeWeight
  have h : (a : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem triple_dominance_floor (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) (t : ℝ) :
    2 * (negativeWeight a * negativeWeight b * negativeWeight c) - 1 ≤
      ‖amplitude (tripleGraph a b c) u t‖ := by
  rw [tripleStep, ← step_dominance_identity]
  exact spectralStep_lower c _ _ (pair_upper' a b u.1) (pair_dominance a b ha hb u.1) t

theorem four_dominance_floor (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ) :
    2 * (negativeWeight a * negativeWeight b * negativeWeight c * negativeWeight d) - 1 ≤
      ‖amplitude (fourGraph a b c d) u t‖ := by
  rw [four_amplitude_eq_step, ← step_dominance_identity]
  exact spectralStep_lower d _ _ (triple_amplitude_upper a b c u.1)
    (triple_dominance_floor a b c ha hb u.1) t

/-- The degree-nine mixed-pair Sturm result needed for the sharper cutoff. -/
def MixedPairFloor : Prop :=
  ∀ (u : Fin 3 × Fin 4) (t : ℝ), (1 : ℝ) / 9 ≤ ‖amplitude (pairGraph 2 3) u t‖

private theorem equal_pair_floor (u : Fin 3 × Fin 3) (t : ℝ) :
    (1 : ℝ) / 9 ≤ ‖amplitude (pairGraph 2 2) u t‖ := by
  unfold amplitude pairGraph
  simp only [tensorGraph_adjMatrix, complete_adjMatrix]
  exact ((direct_product_sedentariness 2 2 (by decide) (by decide) u).2.2.1 rfl rfl).1 t

/-- A zero with sorted shifted orders must satisfy the signed dominance bound. -/
theorem four_zero_dominance (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ)
    (hz : amplitude (fourGraph a b c d) u t = 0) :
    negativeWeight a * negativeWeight b * negativeWeight c * negativeWeight d ≤ 1 / 2 := by
  have h := four_dominance_floor a b c d (by omega) (by omega) u t
  rw [hz, norm_zero] at h
  linarith

private theorem weight_product_mono (a b c d a' b' c' d' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    negativeWeight a * negativeWeight b * negativeWeight c * negativeWeight d ≤
      negativeWeight a' * negativeWeight b' * negativeWeight c' * negativeWeight d' := by
  have h : negativeWeight a * negativeWeight b ≤ negativeWeight a' * negativeWeight b' :=
    mul_le_mul (negativeWeight_mono ha) (negativeWeight_mono hb)
      (negativeWeight_nonneg _) (negativeWeight_nonneg _)
  have h' := mul_le_mul h (negativeWeight_mono hc) (negativeWeight_nonneg _)
    (mul_nonneg (negativeWeight_nonneg _) (negativeWeight_nonneg _))
  exact mul_le_mul h' (negativeWeight_mono hd) (negativeWeight_nonneg _)
    (mul_nonneg (mul_nonneg (negativeWeight_nonneg _) (negativeWeight_nonneg _))
      (negativeWeight_nonneg _))

/-- Sorted cutoff for four factors, conditional only on the stronger mixed-pair floor.
The equal pair uses its independently proved exact floor. -/
theorem four_zero_sorted_cutoff (h23 : MixedPairFloor) (a b c d : ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ)
    (hz : amplitude (fourGraph a b c d) u t = 0) :
    a ≤ 5 ∧ b ≤ 9 ∧ c ≤ 30 := by
  have hdom := four_zero_dominance a b c d ha hab u t hz
  unfold negativeWeight at hdom
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hn
    have h := weight_product_mono 6 6 6 6 a b c d (by omega) (by omega) (by omega) (by omega)
    norm_num [negativeWeight] at h
    linarith
  · by_contra! hn
    have h := weight_product_mono 2 10 10 10 a b c d ha (by omega) (by omega) (by omega)
    norm_num [negativeWeight] at h
    linarith
  · by_contra! hn
    by_cases hex : a = 2 ∧ (b = 2 ∨ b = 3)
    · have hp : ∀ s, (1 : ℝ) / 9 ≤ ‖amplitude (pairGraph a b) u.1.1 s‖ := by
        rcases hex with ⟨rfl, rfl | rfl⟩
        · exact equal_pair_floor u.1.1
        · exact h23 u.1.1
      have hc : ∀ s, (1 : ℝ) / 18 ≤ ‖amplitude (tripleGraph a b c) u.1 s‖ := by
        intro s
        rw [tripleStep]
        refine le_trans ?_ (spectralStep_lower c _ _ (pair_upper' a b u.1.1) hp s)
        apply (le_div_iff₀ (by positivity)).2
        have hcR : (19 : ℝ) ≤ c := by exact_mod_cast (show 19 ≤ c by omega)
        linarith
      have h := spectralStep_lower d _ _ (triple_amplitude_upper a b c u.1) hc t
      rw [← four_amplitude_eq_step, hz, norm_zero] at h
      have h' := (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).1 h
      have hdR : (19 : ℝ) ≤ d := by exact_mod_cast (show 19 ≤ d by omega)
      linarith
    · rcases (show (a = 2 ∧ 4 ≤ b) ∨ (3 ≤ a ∧ 3 ≤ b) by omega) with h | h
      · have h' := weight_product_mono 2 4 31 31 a b c d ha h.2 (by omega) (by omega)
        norm_num [negativeWeight] at h'
        linarith
      · have h' := weight_product_mono 3 3 31 31 a b c d h.1 h.2 (by omega) (by omega)
        norm_num [negativeWeight] at h'
        linarith

/-- Any uniform rational triple floor provides an exact fourth-factor bound. -/
theorem four_zero_of_floor (a b c d : ℕ) (L : ℚ)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ)
    (hL : ∀ s, (L : ℝ) ≤ ‖tripleSpectrum a b c s‖)
    (hz : amplitude (fourGraph a b c d) u t = 0) :
    (d : ℚ) * L ≤ 1 := by
  have h := spectralStep_lower d (amplitude (tripleGraph a b c) u.1) (L : ℝ)
    (triple_amplitude_upper a b c u.1)
    (fun s => by rw [triple_amplitude_eq_spectrum]; exact hL s) t
  rw [← four_amplitude_eq_step, hz, norm_zero] at h
  have h' := (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).1 h
  exact_mod_cast (show (d : ℝ) * (L : ℝ) ≤ 1 by linarith)


/-- Rational form of the negative-eigenvalue weight. -/
def rationalWeight (a : ℕ) : ℚ := (a : ℚ) / ((a : ℚ) + 1)

private theorem cast_rationalWeight (a : ℕ) :
    (rationalWeight a : ℝ) = negativeWeight a := by
  simp [rationalWeight, negativeWeight]

/-- The pair floor used by the four-factor reduction, including both exceptional pairs. -/
def selectedPairFloor (a b : ℕ) : ℚ :=
  if a = 2 ∧ (b = 2 ∨ b = 3) then 1 / 9
  else 2 * (rationalWeight a * rationalWeight b) - 1

private theorem selectedPairFloor_valid (h23 : MixedPairFloor) (a b : ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    (selectedPairFloor a b : ℝ) ≤ ‖amplitude (pairGraph a b) u t‖ := by
  unfold selectedPairFloor
  split
  · next he =>
    rcases he with ⟨rfl, rfl | rfl⟩
    · simpa using equal_pair_floor u t
    · simpa using h23 u t
  · push_cast
    simp only [cast_rationalWeight]
    exact pair_dominance a b (by omega) (by omega) u t

/-- The maximum of the dominance floor and the split pair floor. -/
def tripleAnalyticFloor (a b c : ℕ) : ℚ :=
  max (2 * (rationalWeight a * rationalWeight b * rationalWeight c) - 1)
    (((c : ℚ) * selectedPairFloor a b - 1) / ((c : ℚ) + 1))

theorem tripleAnalyticFloor_valid (h23 : MixedPairFloor) (a b c : ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (t : ℝ) :
    (tripleAnalyticFloor a b c : ℝ) ≤ ‖tripleSpectrum a b c t‖ := by
  let u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1) := default
  rw [← triple_amplitude_eq_spectrum a b c u t, tripleAnalyticFloor]
  have h₁ := triple_dominance_floor a b c (by omega) (by omega) u t
  have h₂ := spectralStep_lower c _ (selectedPairFloor a b : ℝ)
    (pair_upper' a b u.1) (selectedPairFloor_valid h23 a b ha hab u.1) t
  rw [← tripleStep] at h₂
  rw [Rat.cast_max]
  push_cast
  simp only [cast_rationalWeight]
  exact max_le h₁ h₂

/-- Numeric dominance condition, using only natural numbers. -/
def FourDominanceAdmissible (a b c d : ℕ) : Prop :=
  2 * (a * b * c * d) ≤ (a + 1) * (b + 1) * (c + 1) * (d + 1)

instance (a b c d : ℕ) : Decidable (FourDominanceAdmissible a b c d) :=
  inferInstanceAs (Decidable (_ ≤ _))

private theorem weight_product_eq (a b c d : ℕ) :
    negativeWeight a * negativeWeight b * negativeWeight c * negativeWeight d =
      ((a : ℝ) * b * c * d) /
        (((a : ℝ) + 1) * (b + 1) * (c + 1) * (d + 1)) := by
  unfold negativeWeight
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]

theorem four_zero_numeric_dominance (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ)
    (hz : amplitude (fourGraph a b c d) u t = 0) :
    FourDominanceAdmissible a b c d := by
  have h := four_zero_dominance a b c d ha hab u t hz
  rw [weight_product_eq] at h
  have h' := (div_le_iff₀ (by positivity : 0 <
    ((a : ℝ) + 1) * (b + 1) * (c + 1) * (d + 1))).1 h
  unfold FourDominanceAdmissible
  exact_mod_cast (show 2 * ((a : ℝ) * b * c * d) ≤
    ((a : ℝ) + 1) * (b + 1) * (c + 1) * (d + 1) by linarith)

private theorem dominance_at_c (a b c d : ℕ) (hcd : c ≤ d)
    (h : FourDominanceAdmissible a b c d) : FourDominanceAdmissible a b c c := by
  have hm := weight_product_mono a b c c a b c d le_rfl le_rfl le_rfl hcd
  rw [weight_product_eq, weight_product_eq] at hm
  have hR : 2 * ((a : ℝ) * b * c * d) ≤
      ((a : ℝ) + 1) * (b + 1) * (c + 1) * (d + 1) := by
    exact_mod_cast h
  have hd : ((a : ℝ) * b * c * d) /
      (((a : ℝ) + 1) * (b + 1) * (c + 1) * (d + 1)) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hc := (div_le_iff₀ (by positivity : 0 <
    ((a : ℝ) + 1) * (b + 1) * (c + 1) * (c + 1))).1 (hm.trans hd)
  unfold FourDominanceAdmissible
  exact_mod_cast (show 2 * ((a : ℝ) * b * c * c) ≤
    ((a : ℝ) + 1) * (b + 1) * (c + 1) * (c + 1) by linarith)

/-- The 62 rational-floor inputs from issue #39690, comment 7608674028.
The row (a,b,c,q) asks for the uniform bound 1/q.
Zero indicates absence of an additional floor. -/
def tripleFloorQ : ℕ → ℕ → ℕ → ℕ
  | 2, 2, 2 => 6
  | 2, 2, 3 => 131
  | 2, 2, 4 => 1010
  | 2, 2, 5 => 133
  | 2, 2, 6 => 34
  | 2, 2, 7 => 129
  | 2, 2, 8 => 11
  | 2, 2, 9 => 39
  | 2, 2, 10 => 19
  | 2, 2, 11 => 27
  | 2, 3, 3 => 568
  | 2, 3, 4 => 22
  | 2, 3, 5 => 9
  | 2, 3, 6 => 9
  | 2, 3, 7 => 8
  | 2, 3, 8 => 22
  | 2, 3, 9 => 17
  | 2, 3, 10 => 13
  | 2, 3, 11 => 11
  | 2, 4, 4 => 17
  | 2, 4, 5 => 19
  | 2, 4, 6 => 27
  | 2, 4, 7 => 19
  | 2, 4, 8 => 38
  | 2, 4, 9 => 19
  | 2, 4, 10 => 57
  | 2, 4, 11 => 19
  | 2, 4, 12 => 89
  | 2, 4, 13 => 19
  | 2, 4, 14 => 282
  | 2, 4, 15 => 19
  | 2, 4, 16 => 319
  | 2, 4, 17 => 19
  | 2, 4, 18 => 119
  | 2, 4, 19 => 19
  | 2, 4, 20 => 79
  | 2, 4, 21 => 19
  | 2, 4, 22 => 62
  | 2, 4, 23 => 19
  | 2, 4, 24 => 53
  | 2, 5, 5 => 4
  | 2, 5, 6 => 9
  | 2, 5, 7 => 7
  | 2, 5, 8 => 7
  | 2, 5, 9 => 6
  | 2, 5, 10 => 6
  | 2, 5, 11 => 5
  | 2, 6, 6 => 66
  | 2, 6, 7 => 9
  | 2, 6, 8 => 79
  | 2, 7, 7 => 12
  | 3, 3, 3 => 11
  | 3, 3, 4 => 14
  | 3, 3, 5 => 9
  | 3, 3, 6 => 10
  | 3, 3, 7 => 6
  | 3, 3, 8 => 9
  | 3, 3, 9 => 8
  | 3, 3, 10 => 8
  | 3, 4, 4 => 11
  | 3, 4, 5 => 8
  | 4, 4, 4 => 53
  | _, _, _ => 0

/-- The analytic certificate obligation for every nonzero input in the floor table. -/
def TripleFloorEvidence : Prop :=
  ∀ a b c : ℕ, tripleFloorQ a b c ≠ 0 →
    ∀ t : ℝ, ((1 / (tripleFloorQ a b c : ℚ) : ℚ) : ℝ) ≤ ‖tripleSpectrum a b c t‖

def selectedTripleFloor (a b c : ℕ) : ℚ :=
  max (tripleAnalyticFloor a b c) (1 / (tripleFloorQ a b c : ℚ))

theorem selectedTripleFloor_valid (h23 : MixedPairFloor) (hf : TripleFloorEvidence)
    (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (t : ℝ) :
    (selectedTripleFloor a b c : ℝ) ≤ ‖tripleSpectrum a b c t‖ := by
  unfold selectedTripleFloor
  rw [Rat.cast_max]
  apply max_le (tripleAnalyticFloor_valid h23 a b c ha hab t)
  by_cases hq : tripleFloorQ a b c = 0
  · simp [hq]
  · exact hf a b c hq t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Pure rational check of the fourth-factor cap on the sorted triple box.
Only triples passing the necessary dominance test at d = c matter. -/
private theorem finite_floor_cap :
    ∀ (a : Fin 6) (b : Fin 10) (c : Fin 31),
      2 ≤ a.val → a.val ≤ b.val → b.val ≤ c.val →
      FourDominanceAdmissible a.val b.val c.val c.val →
      (1 : ℚ) / 1010 ≤ selectedTripleFloor a.val b.val c.val := by
  decide +kernel

/-- Finite admissibility before the common-divisor and prime-divisor sieves. -/
def IsAdmissibleFour (a b c d : ℕ) : Prop :=
  2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
  a ≤ 5 ∧ b ≤ 9 ∧ c ≤ 30 ∧ d ≤ 1010 ∧
  FourDominanceAdmissible a b c d ∧ (d : ℚ) * selectedTripleFloor a b c ≤ 1

/-- Every zero belongs to the finite pre-sieve domain, conditional on the stated
analytic floor certificates. -/
theorem four_zero_admissible (h23 : MixedPairFloor) (hf : TripleFloorEvidence)
    (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ)
    (hz : amplitude (fourGraph a b c d) u t = 0) : IsAdmissibleFour a b c d := by
  obtain ⟨ha5, hb9, hc30⟩ := four_zero_sorted_cutoff h23 a b c d ha hab hbc hcd u t hz
  have hd := four_zero_numeric_dominance a b c d ha hab u t hz
  have hl := four_zero_of_floor a b c d (selectedTripleFloor a b c) u t
    (selectedTripleFloor_valid h23 hf a b c ha hab) hz
  have hcap := finite_floor_cap ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
    ha hab hbc (dominance_at_c a b c d hcd hd)
  have hmul := (mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ (d : ℚ))).trans hl
  have hbound : (d : ℚ) ≤ 1010 := by linarith
  exact ⟨ha, hab, hbc, hcd, ha5, hb9, hc30, by exact_mod_cast hbound, hd, hl⟩

/-- Suffices to exclude zeros in the finite admissible domain. -/
theorem four_nonzero_sorted_of_certificates (h23 : MixedPairFloor) (hf : TripleFloorEvidence)
    (hfinite : ∀ a b c d : ℕ, IsAdmissibleFour a b c d →
      ∀ t : ℝ, fourSpectrum a b c d t ≠ 0)
    (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ) :
    amplitude (fourGraph a b c d) u t ≠ 0 := by
  intro hz
  apply hfinite a b c d (four_zero_admissible h23 hf a b c d ha hab hbc hcd u t hz) t
  rw [← four_amplitude_eq_spectrum a b c d u t, hz]


/-- Normalized direct spectrum of a list of complete graphs, including the
empty product at the single eigenvalue one. -/
def listSpectrum : List ℕ → ℝ → ℂ
  | [] => fun t => phase t 1
  | a :: as => spectralStep a (listSpectrum as)

private theorem spectralStep_comm (a b : ℕ) (f : ℝ → ℂ) :
    spectralStep a (spectralStep b f) = spectralStep b (spectralStep a f) := by
  funext t
  unfold spectralStep
  have h : (b : ℝ) * ((a : ℝ) * t) = (a : ℝ) * ((b : ℝ) * t) := by ring
  simp only [h, mul_neg, neg_neg]
  have ha : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have hb : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  field_simp
  ring

theorem listSpectrum_perm {as bs : List ℕ} (h : as.Perm bs) :
    listSpectrum as = listSpectrum bs := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [listSpectrum, ih]
  | swap a b l => exact spectralStep_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem complete_eq_listSpectrum (a : ℕ) (u : Fin (a + 1)) :
    amplitude (complete a) u = listSpectrum [a] := by
  funext t
  rw [complete_amplitude]
  simp only [listSpectrum, spectralStep, phase_scale_time, Complex.ofReal_natCast, mul_one]
  have hn : phase (-t) 1 = phase t (-1) := by
    simpa using phase_scale_time t (-1) 1
  rw [hn]

theorem fourSpectrum_eq_listSpectrum (a b c d : ℕ) :
    fourSpectrum a b c d = listSpectrum [d, c, b, a] := by
  funext t
  let u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1) := default
  rw [← four_amplitude_eq_spectrum a b c d u, four_amplitude_eq_step]
  have htriple : amplitude (tripleGraph a b c) u.1 = listSpectrum [c, b, a] := by
    funext s
    rw [tripleStep]
    have hpair : amplitude (pairGraph a b) u.1.1 = listSpectrum [b, a] := by
      funext r
      rw [pairStep, complete_eq_listSpectrum]
      rfl
    rw [hpair]
    rfl
  rw [htriple]
  rfl

/- The Cartesian product has the ordinary product formula for four factors. -/
private theorem box_eigen {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (A P : Matrix V V ℂ) (B Q : Matrix W W ℂ) (e f : ℂ)
    (hP : A * P = e • P) (hQ : B * Q = f • Q) :
    (A ⊗ₖ (1 : Matrix W W ℂ) + (1 : Matrix V V ℂ) ⊗ₖ B) * (P ⊗ₖ Q) =
      (e + f) • (P ⊗ₖ Q) := by
  rw [add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
    one_mul, hP, hQ, Matrix.smul_kronecker, Matrix.kronecker_smul, add_smul]

theorem fourBox_amplitude (a b c d : ℕ)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) (t : ℝ) :
    amplitude (fourBox a b c d) u t =
      amplitude (boxTriple a b c) u.1 t * amplitude (complete d) u.2 t := by
  let P (s : Bool × Bool) := proj a s.1 ⊗ₖ proj b s.2
  let Q (s : (Bool × Bool) × Bool) := P s.1 ⊗ₖ proj c s.2
  have hs : ∑ s, P s = 1 := tensor_sum _ _ (projector_sum a) (projector_sum b)
  have hp (s : Bool × Bool) :
      (boxPair a b).adjMatrix ℂ * P s = (eig a s.1 + eig b s.2) • P s := by
    rw [boxPair, boxProd_adjMatrix, complete_adjMatrix, complete_adjMatrix]
    exact box_eigen _ _ _ _ _ _ (clique_mul_proj a s.1) (clique_mul_proj b s.2)
  have hq : ∑ s, Q s = 1 := tensor_sum P _ hs (projector_sum c)
  have he (s : (Bool × Bool) × Bool) :
      (boxTriple a b c).adjMatrix ℂ * Q s =
        (eig a s.1.1 + eig b s.1.2 + eig c s.2) • Q s := by
    rw [boxTriple, boxProd_adjMatrix, complete_adjMatrix]
    exact box_eigen _ _ _ _ _ _ (hp s.1) (clique_mul_proj c s.2)
  exact box_amplitude (boxTriple a b c) (complete d) u t Q (proj d) _ (eig d)
    hq (projector_sum d) he (by simpa only [complete_adjMatrix] using clique_mul_proj d)

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
