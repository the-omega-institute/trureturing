/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: An order two factor is the exact obstruction to sedentariness for up to three factors. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.TripleNonvanishing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
open Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator Classical
open D5.S3.Quantum.Dynamics.ProjectionProbabilityFlow
  (hamiltonianPropagator hamiltonianGenerator)
namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

def boxPair (a b : ℕ) := (complete a).boxProd (complete b)
def boxTriple (a b c : ℕ) := (boxPair a b).boxProd (complete c)

private theorem not_sedentary_of_zero {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u : V} {t : ℝ} (ht : 0 < t) (hz : amplitude G u t = 0) :
    ¬SedentaryAt G u := by
  rintro ⟨C, hC, h⟩
  have hle := h t ht
  rw [hz, norm_zero] at hle
  exact hC.not_ge hle

theorem complete_two_zero (u : Fin 2) :
    amplitude (complete 1) u (Real.pi / 2) = 0 := by
  rw [complete_amplitude]
  have hp := phase_pair (Real.pi / 2) 1
  norm_num [Real.cos_pi_div_two] at hp ⊢
  rw [hp]

private theorem complete_floor (a : ℕ) (u : Fin (a+1)) (t : ℝ) :
    ((a : ℝ) - 1) / ((a : ℝ) + 1) ≤ ‖amplitude (complete a) u t‖ := by
  rw [complete_amplitude, norm_div]
  have hcast : ‖(a : ℂ) + 1‖ = (a : ℝ) + 1 := by
    simpa only [Nat.cast_succ] using Complex.norm_natCast (n := a + 1)
  rw [hcast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := norm_sub_norm_le ((a : ℂ) * phase t (-1)) (-(phase t (a : ℂ)))
  have h₁ : ‖phase t (-1)‖ = 1 := by simpa using phase_norm t (-1)
  have h₂ : ‖phase t (a : ℂ)‖ = 1 := by exact_mod_cast phase_norm t (a : ℝ)
  simpa only [norm_mul, Complex.norm_natCast, h₁, mul_one, norm_neg, h₂, sub_neg_eq_add,
    add_comm] using h

private theorem complete_floor_pos (a : ℕ) (ha : 2 ≤ a) :
    0 < ((a : ℝ) - 1) / ((a : ℝ) + 1) := by
  have h : (2 : ℝ) ≤ a := by exact_mod_cast ha
  exact div_pos (by linarith) (by positivity)

theorem complete_sedentary_iff (a : ℕ) (ha : 1 ≤ a) (u : Fin (a+1)) :
    SedentaryAt (complete a) u ↔ 2 ≤ a := by
  constructor
  · intro h
    by_contra! hn
    have he : a = 1 := by omega
    subst a
    exact not_sedentary_of_zero (show 0 < Real.pi / 2 by positivity) (complete_two_zero u) h
  · intro h
    exact ⟨_, complete_floor_pos a h, fun t _ => complete_floor a u t⟩

theorem tensor_pair_sedentary_iff (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : Fin (a+1) × Fin (b+1)) :
    SedentaryAt (pairGraph a b) u ↔ 2 ≤ a ∧ 2 ≤ b := by
  unfold SedentaryAt amplitude pairGraph
  rw [tensorGraph_adjMatrix, complete_adjMatrix, complete_adjMatrix]
  exact (direct_product_sedentariness a b ha hb u).1

theorem box_pair_sedentary_iff (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : Fin (a+1) × Fin (b+1)) :
    SedentaryAt (boxPair a b) u ↔ 2 ≤ a ∧ 2 ≤ b := by
  constructor
  · intro h
    have ht : 0 < Real.pi / 2 := by positivity
    constructor
    · by_contra! hn
      have he : a = 1 := by omega
      subst a
      apply not_sedentary_of_zero ht _ h
      rw [boxPair, box_pair_amplitude, complete_two_zero, zero_mul]
    · by_contra! hn
      have he : b = 1 := by omega
      subst b
      apply not_sedentary_of_zero ht _ h
      rw [boxPair, box_pair_amplitude, complete_two_zero, mul_zero]
  · rintro ⟨h₁, h₂⟩
    refine ⟨_, mul_pos (complete_floor_pos a h₁) (complete_floor_pos b h₂), fun t _ => ?_⟩
    rw [boxPair, box_pair_amplitude, norm_mul]
    exact mul_le_mul (complete_floor a u.1 t) (complete_floor b u.2 t)
      (complete_floor_pos b h₂).le (norm_nonneg _)

theorem box_triple_sedentary_iff (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (u : (Fin (a+1) × Fin (b+1)) × Fin (c+1)) :
    SedentaryAt (boxTriple a b c) u ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c := by
  constructor
  · intro h
    have ht : 0 < Real.pi / 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · by_contra! hn
      have he : a = 1 := by omega
      subst a
      apply not_sedentary_of_zero ht _ h
      rw [boxTriple, boxPair, box_triple_amplitude, complete_two_zero, zero_mul, zero_mul]
    · by_contra! hn
      have he : b = 1 := by omega
      subst b
      apply not_sedentary_of_zero ht _ h
      rw [boxTriple, boxPair, box_triple_amplitude, complete_two_zero, mul_zero, zero_mul]
    · by_contra! hn
      have he : c = 1 := by omega
      subst c
      apply not_sedentary_of_zero ht _ h
      rw [boxTriple, boxPair, box_triple_amplitude, complete_two_zero, mul_zero]
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨_, mul_pos (mul_pos (complete_floor_pos a h₁) (complete_floor_pos b h₂))
      (complete_floor_pos c h₃), fun t _ => ?_⟩
    rw [boxTriple, boxPair, box_triple_amplitude, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (complete_floor a u.1.1 t) (complete_floor b u.1.2 t)
      (complete_floor_pos b h₂).le (norm_nonneg _)) (complete_floor c u.2 t)
      (complete_floor_pos c h₃).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem integral_integer_cos (n : ℕ) (hn : 0 < n) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos ((n : ℝ) * t)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [intervalIntegral.integral_comp_mul_left Real.cos hn', integral_cos, mul_zero,
    Real.sin_zero, sub_zero]
  have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    convert Real.sin_nat_mul_pi (n * 2) using 2
    push_cast
    ring
  rw [hsin, smul_zero]

/-- In a direct triple containing K₂ the spectral terms pair at
opposite nonzero integer frequencies, giving a real zero-mean cosine sum. -/
private theorem first_two_zero (b c : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ t : ℝ, 0 < t ∧ tripleSpectrum 1 b c t = 0 := by
  let f (t : ℝ) := Real.cos ((b : ℝ) * c * t) + (b : ℝ) * Real.cos ((c : ℝ) * t) +
    (c : ℝ) * Real.cos ((b : ℝ) * t) + (b : ℝ) * c * Real.cos t
  have hf : Continuous f := by fun_prop
  have h0 : 0 < f 0 := by
    dsimp [f]
    simp only [mul_zero, Real.cos_zero, mul_one]
    positivity
  have hperiod : 0 < 2 * Real.pi := by positivity
  have hi : (∫ t in (0 : ℝ)..2 * Real.pi, f t) = 0 := by
    dsimp only [f]
    repeat' first
      | rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      | rw [intervalIntegral.integral_const_mul]
    have hbc := integral_integer_cos (b*c) (Nat.mul_pos hb hc)
    push_cast at hbc
    have h1 : (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t) = 0 :=
      integral_cos.trans (by rw [Real.sin_two_pi, Real.sin_zero, sub_zero])
    simp only [hbc, integral_integer_cos c hc, integral_integer_cos b hb, h1, mul_zero, add_zero]
  obtain ⟨s, hs, hfs⟩ : ∃ s ∈ Set.Ioc 0 (2 * Real.pi), f s < 0 := by
    by_contra! he
    have hp := intervalIntegral.integral_pos hperiod hf.continuousOn he
      ⟨0, ⟨le_rfl, hperiod.le⟩, h0⟩
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hs.1.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f s) (f 0) from ⟨hfs.le, h0.le⟩)
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro he
    rw [← he] at hft
    exact h0.ne' hft
  refine ⟨t, htpos, ?_⟩
  rw [← triple_amplitude_eq_spectrum 1 b c
    ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩) t, tripleGraph, pairGraph, triple_amplitude]
  push_cast
  simp only [one_mul]
  have hbc : phase t ((b : ℂ) * c) + phase t (-((b : ℂ) * c)) =
      2 * (Real.cos ((b : ℝ) * c * t) : ℂ) := by
    exact_mod_cast phase_pair t ((b : ℝ) * c)
  have hb' : phase t (b : ℂ) + phase t (-(b : ℂ)) =
      2 * (Real.cos ((b : ℝ) * t) : ℂ) := by exact_mod_cast phase_pair t (b : ℝ)
  have hc' : phase t (c : ℂ) + phase t (-(c : ℂ)) =
      2 * (Real.cos ((c : ℝ) * t) : ℂ) := by exact_mod_cast phase_pair t (c : ℝ)
  have h1 : phase t 1 + phase t (-1) = 2 * (Real.cos t : ℂ) := by
    simpa using phase_pair t 1
  apply div_eq_zero_iff.mpr
  left
  have hcast : (f t : ℂ) = 0 := by exact_mod_cast hft
  dsimp [f] at hcast
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] at hcast
  linear_combination hbc + (b : ℂ) * hc' + (c : ℂ) * hb' + (b : ℂ) * c * h1 + 2 * hcast

theorem triple_zero_of_two (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : a = 1 ∨ b = 1 ∨ c = 1) (u : (Fin (a+1) × Fin (b+1)) × Fin (c+1)) :
    ∃ t : ℝ, 0 < t ∧ amplitude (tripleGraph a b c) u t = 0 := by
  simp_rw [triple_amplitude_eq_spectrum]
  rcases h with rfl | rfl | rfl
  · exact first_two_zero b c hb hc
  · simp_rw [tripleSpectrum_swap_first a 1 c]
    exact first_two_zero a c ha hc
  · simp_rw [tripleSpectrum_swap_last a b 1, tripleSpectrum_swap_first a 1 b]
    exact first_two_zero a b ha hb

private theorem phase_one_periodic : Function.Periodic (fun t => phase t 1) (2 * Real.pi) := by
  intro t
  change phase (t + 2 * Real.pi) 1 = phase t 1
  unfold phase
  have he : Complex.I * (↑(t + 2 * Real.pi) : ℂ) * 1 =
      Complex.I * (t : ℂ) * 1 + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem phase_one_continuous : Continuous (fun t => phase t 1) := by
  unfold phase
  fun_prop

private theorem tripleSpectrum_continuous (a b c : ℕ) : Continuous (tripleSpectrum a b c) := by
  have hn (t : ℝ) : phase t 1 ≠ 0 := by
    unfold phase
    exact Complex.exp_ne_zero _
  have hp (n : ℤ) : Continuous (fun t => phase t 1 ^ n) :=
    phase_one_continuous.zpow₀ n (fun t => Or.inl (hn t))
  unfold tripleSpectrum tripleLaurentNumerator
  fun_prop

private theorem tripleSpectrum_periodic (a b c : ℕ) :
    Function.Periodic (tripleSpectrum a b c) (2 * Real.pi) := by
  intro t
  unfold tripleSpectrum tripleLaurentNumerator
  have h : phase (t + 2 * Real.pi) 1 = phase t 1 := phase_one_periodic t
  rw [h]

private theorem positive_floor_of_periodic_nonzero (f : ℝ → ℂ) {p : ℝ}
    (hp : 0 < p) (hc : Continuous f) (hperiod : Function.Periodic f p)
    (hn : ∀ t, f t ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ t, C ≤ ‖f t‖ := by
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0 : ℝ) p).Nonempty from ⟨0, le_rfl, hp.le⟩) hc.norm.continuousOn
  refine ⟨‖f s‖, norm_pos_iff.mpr (hn s), fun t => ?_⟩
  obtain ⟨y, hy, he⟩ := hperiod.exists_mem_Ico₀ hp t
  rw [he]
  exact hs ⟨hy.1, hy.2.le⟩

theorem tensor_triple_sedentary_iff (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (u : (Fin (a+1) × Fin (b+1)) × Fin (c+1)) :
    SedentaryAt (tripleGraph a b c) u ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨t, ht, hz⟩ := triple_zero_of_two a b c ha hb hc
      (by omega) u
    exact not_sedentary_of_zero ht hz h
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨C, hC, hfloor⟩ := positive_floor_of_periodic_nonzero (tripleSpectrum a b c)
      (show 0 < 2 * Real.pi by positivity) (tripleSpectrum_continuous a b c)
      (tripleSpectrum_periodic a b c) (fun t => by
        rw [← triple_amplitude_eq_spectrum a b c u t]
        exact triple_nonzero a b c h₁ h₂ h₃ u t)
    exact ⟨C, hC, fun t _ => by rw [triple_amplitude_eq_spectrum]; exact hfloor t⟩

/-- The Cartesian and direct products of two complete graphs are
sedentary at the same vertices. The shifted orders are at least one. -/
private theorem empty_adjMatrix [DecidableRel (⊥ : SimpleGraph Unit).Adj] :
    (⊥ : SimpleGraph Unit).adjMatrix ℂ = 0 := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  simp

/-- With the singleton empty product, the return amplitude is one. -/
theorem empty_product_amplitude (u : Unit) (t : ℝ) :
    amplitude (⊥ : SimpleGraph Unit) u t = 1 := by
  unfold amplitude
  have h := @empty_adjMatrix (fun _ _ => Classical.propDecidable _)
  rw [h]
  simp [hamiltonianPropagator, hamiltonianGenerator]


end D5.S3.Quantum.Dynamics.CompleteGraphProducts
