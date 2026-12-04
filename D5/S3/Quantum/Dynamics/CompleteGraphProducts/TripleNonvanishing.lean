/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Direct triple return amplitudes are nonzero when every order exceeds two. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.GraphSpectra
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.CommonDivisor
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FiniteCertificate

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator Classical
open D5.S3.Quantum.Dynamics.ProjectionProbabilityFlow (hamiltonianPropagator)
namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

def pairGraph (a b : ℕ) := tensorGraph (complete a) (complete b)
def tripleGraph (a b c : ℕ) := tensorGraph (pairGraph a b) (complete c)

theorem pair_floor_of_orders (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (u : Fin (a+1) × Fin (b+1)) (t : ℝ) :
    (1 : ℝ) / 59 ≤ ‖amplitude (pairGraph a b) u t‖ := by
  have h := direct_product_sedentariness a b
    (by omega) (by omega) u
  have hmatrix : ((pairGraph a b).adjMatrix ℂ) = direct a b := by
    rw [pairGraph, tensorGraph_adjMatrix, complete_adjMatrix, complete_adjMatrix]
    rfl
  unfold amplitude
  rw [hmatrix]
  by_cases h33 : a = 2 ∧ b = 2
  · exact (by norm_num : (1 : ℝ) / 59 ≤ 1 / 9) |>.trans ((h.2.2.1 h33.1 h33.2).1 t)
  by_cases h34 : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  · exact h.2.2.2 h34 t
  apply le_trans _ (h.2.1 t)
  apply (le_div_iff₀ (by positivity)).2
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rcases (show (a = 2 ∧ 4 ≤ b) ∨ (b = 2 ∧ 4 ≤ a) ∨ (3 ≤ a ∧ 3 ≤ b) by omega)
    with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · subst a
    have h₂R : (4 : ℝ) ≤ b := by exact_mod_cast h₂
    norm_num
    linarith
  · subst b
    have h₂R : (4 : ℝ) ≤ a := by exact_mod_cast h₂
    norm_num
    linarith
  · have h₁R : (3 : ℝ) ≤ a := by exact_mod_cast h₁
    have h₂R : (3 : ℝ) ≤ b := by exact_mod_cast h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁R) (sub_nonneg.mpr h₂R)]

private theorem pair_upper (a b : ℕ) (u : Fin (a+1) × Fin (b+1)) (t : ℝ) :
    ‖amplitude (pairGraph a b) u t‖ ≤ 1 := by
  rw [pairGraph, pair_amplitude, norm_div]
  have hcast (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    simpa only [Nat.cast_succ] using Complex.norm_natCast (n := k + 1)
  rw [norm_mul, hcast, hcast, div_le_iff₀ (by positivity), one_mul]
  let x := phase t ((a : ℂ) * b)
  let y := (b : ℂ) * phase t (-(a : ℂ))
  let z := (a : ℂ) * phase t (-(b : ℂ))
  let w := (a : ℂ) * b * phase t 1
  have hx : ‖x‖ = 1 := by
    dsimp [x]
    exact_mod_cast phase_norm t ((a : ℝ) * b)
  have hy : ‖y‖ = b := by
    simp [y, show ‖phase t (-(a : ℂ))‖ = 1 by exact_mod_cast phase_norm t (-(a : ℝ))]
  have hz : ‖z‖ = a := by
    simp [z, show ‖phase t (-(b : ℂ))‖ = 1 by exact_mod_cast phase_norm t (-(b : ℝ))]
  have hw : ‖w‖ = (a : ℝ) * b := by simp [w, show ‖phase t 1‖ = 1 by simpa using phase_norm t 1]
  change ‖x + y + z + w‖ ≤ _
  linarith [norm_add_le x y, norm_add_le (x+y) z, norm_add_le (x+y+z) w]

private theorem phase_scale (t r : ℝ) (e : ℂ) :
    phase (r * t) e = phase t ((r : ℂ) * e) := by
  unfold phase
  push_cast
  ring_nf

private theorem triple_recursion (a b c : ℕ)
    (u : (Fin (a+1) × Fin (b+1)) × Fin (c+1)) (t : ℝ) :
    amplitude (tripleGraph a b c) u t =
      (amplitude (pairGraph a b) u.1 ((c : ℝ) * t) +
        (c : ℂ) * amplitude (pairGraph a b) u.1 (-t)) / ((c : ℂ) + 1) := by
  have hneg (e : ℂ) : phase (-t) e = phase t (-e) := by
    simpa using phase_scale t (-1) e
  have hpos (e : ℂ) : phase ((c : ℝ) * t) e = phase t ((c : ℂ) * e) := by
    simpa using phase_scale t (c : ℝ) e
  have he₃ : phase t ((c : ℂ) * ((a : ℂ) * b)) = phase t ((a : ℂ) * b * c) := by
    rw [mul_comm]
  unfold tripleGraph pairGraph
  rw [triple_amplitude, pair_amplitude, pair_amplitude]
  simp only [hneg, hpos, mul_neg, neg_neg, mul_one, he₃]
  rw [mul_comm (c : ℂ) (a : ℂ), mul_comm (c : ℂ) (b : ℂ)]
  have ha : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have hb : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  have hc : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
  field_simp
  ring

theorem triple_nonzero_of_large (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 60 ≤ c)
    (u : (Fin (a+1) × Fin (b+1)) × Fin (c+1)) (t : ℝ) :
    amplitude (tripleGraph a b c) u t ≠ 0 := by
  rw [triple_recursion]
  apply div_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero c)
  intro hz
  have hEq := eq_neg_of_add_eq_zero_left hz
  have h := congrArg norm hEq
  rw [norm_neg, norm_mul, Complex.norm_natCast] at h
  have hlow := pair_floor_of_orders a b ha hb u.1 (-t)
  have hu := pair_upper a b u.1 ((c : ℝ) * t)
  have hcR : (60 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ c by positivity)
    (sub_nonneg.mpr hlow)]

private theorem phase_int (t : ℝ) (k : ℤ) : (phase t 1) ^ k = phase t (k : ℂ) := by
  unfold phase
  rw [← Complex.exp_int_mul]
  ring_nf

def tripleSpectrum (a b c : ℕ) (t : ℝ) : ℂ :=
  tripleLaurentNumerator a b c (phase t 1) / (((a : ℂ) + 1) * (b + 1) * (c + 1))

theorem triple_amplitude_eq_spectrum (a b c : ℕ)
    (u : (Fin (a+1) × Fin (b+1)) × Fin (c+1)) (t : ℝ) :
    amplitude (tripleGraph a b c) u t = tripleSpectrum a b c t := by
  unfold tripleGraph pairGraph
  rw [triple_amplitude, tripleSpectrum, tripleLaurentNumerator]
  simp only [phase_int, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Int.cast_one, Int.cast_mul]

theorem tripleSpectrum_swap_first (a b c : ℕ) (t : ℝ) :
    tripleSpectrum a b c t = tripleSpectrum b a c t := by
  unfold tripleSpectrum tripleLaurentNumerator
  simp only [Nat.mul_comm, Nat.mul_left_comm]
  ring

theorem tripleSpectrum_swap_last (a b c : ℕ) (t : ℝ) :
    tripleSpectrum a b c t = tripleSpectrum a c b t := by
  unfold tripleSpectrum tripleLaurentNumerator
  simp only [Nat.mul_comm, Nat.mul_left_comm]
  ring

theorem triple_laurent_nonzero_of_dominance (a b c : ℕ)
    (hdom : (a+1)*(b+1)*(c+1) < 2*(a*b*c)) {z : ℂ} (hz : ‖z‖ = 1) :
    tripleLaurentNumerator a b c z ≠ 0 := by
  let x₁ := z ^ ((a*b*c : ℕ) : ℤ)
  let x₂ := (a : ℂ) * z ^ (-((b*c : ℕ) : ℤ))
  let x₃ := (b : ℂ) * z ^ (-((a*c : ℕ) : ℤ))
  let x₄ := (c : ℂ) * z ^ (-((a*b : ℕ) : ℤ))
  let x₅ := (a : ℂ) * b * z ^ (c : ℤ)
  let x₆ := (a : ℂ) * c * z ^ (b : ℤ)
  let x₇ := (b : ℂ) * c * z ^ (a : ℤ)
  let w := (a : ℂ) * b * c * z ^ (-1 : ℤ)
  have hu (n : ℤ) : ‖z ^ n‖ = 1 := by rw [Complex.norm_zpow, hz, _root_.one_zpow]
  have h₁ : ‖x₁‖ = 1 := hu _
  have h₂ : ‖x₂‖ = a := by simp [x₂, hu]
  have h₃ : ‖x₃‖ = b := by simp [x₃, hu]
  have h₄ : ‖x₄‖ = c := by simp [x₄, hu]
  have h₅ : ‖x₅‖ = (a : ℝ)*b := by simp [x₅, hz]
  have h₆ : ‖x₆‖ = (a : ℝ)*c := by simp [x₆, hz]
  have h₇ : ‖x₇‖ = (b : ℝ)*c := by simp [x₇, hz]
  have hw : ‖w‖ = (a : ℝ)*b*c := by simp [w, hz]
  intro he
  change x₁+x₂+x₃+x₄+x₅+x₆+x₇+w = 0 at he
  have heN := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg] at heN
  have hd : ((a : ℝ)+1)*(b+1)*(c+1) < 2*((a : ℝ)*b*c) := by exact_mod_cast hdom
  linarith [norm_add_le x₁ x₂, norm_add_le (x₁+x₂) x₃, norm_add_le (x₁+x₂+x₃) x₄,
    norm_add_le (x₁+x₂+x₃+x₄) x₅, norm_add_le (x₁+x₂+x₃+x₄+x₅) x₆,
    norm_add_le (x₁+x₂+x₃+x₄+x₅+x₆) x₇]

private theorem complex_succ_ne_zero (a : ℕ) : (a : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero a

private theorem phase_one_unit (t : ℝ) : ‖phase t 1‖ = 1 := by
  simpa using phase_norm t 1

theorem triple_nonzero_sorted (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (t : ℝ) : tripleSpectrum a b c t ≠ 0 := by
  by_cases hc : 60 ≤ c
  · rw [← triple_amplitude_eq_spectrum a b c
      ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩) t]
    exact triple_nonzero_of_large a b c ha (ha.trans hab) hc _ t
  unfold tripleSpectrum
  apply div_ne_zero _ (mul_ne_zero (mul_ne_zero (complex_succ_ne_zero a)
    (complex_succ_ne_zero b)) (complex_succ_ne_zero c))
  by_cases hd : (a+1)*(b+1)*(c+1) < 2*(a*b*c)
  · exact triple_laurent_nonzero_of_dominance a b c hd (phase_one_unit t)
  by_cases hg : (a.gcd b).gcd c = 1
  · exact exceptional_triples_laurent_nonzero a b c
      ⟨ha, hab, hbc, by omega, by omega, hg⟩ _ (phase_one_unit t)
  · exact triple_laurent_nonzero_of_common_gcd ha hab hbc hg (phase_one_unit t)

theorem triple_nonzero (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (u : (Fin (a+1) × Fin (b+1)) × Fin (c+1)) (t : ℝ) :
    amplitude (tripleGraph a b c) u t ≠ 0 := by
  rw [triple_amplitude_eq_spectrum]
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact triple_nonzero_sorted a b c ha hab hbc t
    · rw [tripleSpectrum_swap_last]
      by_cases hac : a ≤ c
      · exact triple_nonzero_sorted a c b ha hac (by omega) t
      · rw [tripleSpectrum_swap_first]
        exact triple_nonzero_sorted c a b hc (by omega) hab t
  · rw [tripleSpectrum_swap_first]
    by_cases hac : a ≤ c
    · exact triple_nonzero_sorted b a c hb (by omega) hac t
    · rw [tripleSpectrum_swap_last]
      by_cases hbc : b ≤ c
      · exact triple_nonzero_sorted b c a hb hbc (by omega) t
      · rw [tripleSpectrum_swap_first]
        exact triple_nonzero_sorted c b a hc (by omega) (by omega) t


end D5.S3.Quantum.Dynamics.CompleteGraphProducts
