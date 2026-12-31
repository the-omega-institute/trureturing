/- GID: D5/S3/Arith/Additive/GoldbachIntervals
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/GoldbachIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit short intervals of sums of two odd primes with a common summand. -/

import D5.S3.Zeros.GRH
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld
import D5.S3.Arith.Robin.OriginalEndpointFirstLayerBand

/-! Two successive prime windows shrink the distance to a sum of odd primes.
The first prime stays fixed as the width of the second window varies. -/

set_option autoImplicit false
namespace D5.S3.Arith.Additive.GoldbachIntervals

open Real Finset ConjectureMachines.Semantics.Riemann
open D5.S3.Arith.Robin.OriginalEndpointFirstLayerBand (theta_sub_eq_prime_band_sum)

/-- The two endpoint errors for ψ together with the loss to higher prime powers. -/
noncomputable def radius (t : ℝ) : ℝ :=
  √t * (7 / 4 * log t ^ 2 + 2 * log t)

private lemma radius_strict {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    radius a < radius b := by
  have ha₀ : 0 < a := by linarith
  have hl := log_nonneg ha
  have hl' := log_lt_log ha₀ hab
  have hb := log_pos (ha.trans_lt hab)
  unfold radius
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt ha₀.le hab)
    (show 0 < 7 / 4 * log b ^ 2 + 2 * log b by positivity))
  gcongr

private lemma radius_small {t : ℝ} (ht : 2 ≤ t) (ht' : t ≤ 5041) : t < radius t := by
  have hblock (k : ℕ) (u : ℝ) (hl : (2 : ℝ) ^ k ≤ t) (hu : t ≤ u ^ 2)
      (hu₀ : 0 ≤ u) (hc : u < 7 / 4 * (k * (0.69 : ℝ)) ^ 2 + 2 * (k * (0.69 : ℝ))) :
      t < radius t := by
    have hlog : k * (0.69 : ℝ) ≤ log t := by
      apply le_trans _ (log_le_log (by positivity) hl)
      rw [log_pow]
      exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
    have hs : √t ≤ u := Real.sqrt_le_iff.mpr ⟨hu₀, hu⟩
    have ht₀ : 0 < t := by linarith
    calc
      t = √t * √t := (Real.mul_self_sqrt ht₀.le).symm
      _ < radius t := by
        unfold radius
        exact mul_lt_mul_of_pos_left ((hs.trans_lt hc).trans_le (by gcongr)) (by positivity)
  by_cases h : t ≤ 4
  · apply hblock 1 2 <;> norm_num <;> linarith
  by_cases h' : t ≤ 36
  · apply hblock 2 6 <;> norm_num <;> linarith
  by_cases h'' : t ≤ 625
  · apply hblock 5 25 <;> norm_num <;> linarith
  apply hblock 9 71 <;> norm_num <;> linarith

private lemma theta_window {a b : ℝ} (ha : 0 ≤ a) (hb : 2 ≤ b) (hab : a ≤ b) :
    b - a < radius b + (Chebyshev.theta b - Chebyshev.theta a) := by
  rcases lt_or_eq_of_le hab with hab | rfl
  swap
  · have hl := log_pos (show 1 < a by linarith)
    rw [sub_self, sub_self, add_zero]
    unfold radius
    positivity
  by_cases hb' : b ≤ 5041
  · linarith [radius_small hb hb', Chebyshev.theta_mono hab.le]
  have hlarge : 5000 ≤ b := by linarith
  have hu : Chebyshev.theta a - a < 7 / 8 * √b * log b ^ 2 := by
    by_cases ha' : 5000 ≤ a
    · have h := abs_psi_sub_self_le_seven_eighths_of_five_thousand_le riemannHypothesis ha'
      have hla := log_pos (show 1 < a by linarith)
      have ha₀ : 0 < a := by linarith
      calc
        _ ≤ Chebyshev.psi a - a := by linarith only [Chebyshev.theta_le_psi a]
        _ ≤ 7 / 8 * √a * log a ^ 2 := (abs_le.mp h).2
        _ < _ := by
          have hlog := log_lt_log ha₀ hab
          gcongr
    · have h4 : log 4 < 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
        norm_num
        linarith [log_two_lt_d9]
      have hθ := Chebyshev.theta_le_log4_mul_x ha
      have hs := ExplicitLarge.sqrt_ge_seventy hlarge
      have hl := ExplicitLarge.log_ge_851_div_100 hlarge
      calc
        _ < 2000 := by linarith only [ha', hθ, mul_le_mul_of_nonneg_right h4.le ha]
        _ < 7 / 8 * (70 : ℝ) * (851 / 100) ^ 2 := by norm_num
        _ ≤ _ := by gcongr
  have hv := abs_psi_sub_self_le_seven_eighths_of_five_thousand_le riemannHypothesis hlarge
  have hd := Chebyshev.psi_sub_theta_le (show 1 ≤ b by linarith)
  unfold radius
  linarith only [hu, hd, (abs_le.mp hv).1]

/-- Truncate the lower endpoint at two to count only odd primes. -/
private lemma odd_prime_window {b : ℝ} (hb : 3 ≤ b) (h : ℝ) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, Nat.Prime q ∧ Odd q ∧ b - h < q ∧ (q : ℝ) ≤ b) ∧
      min h (b - 2) < radius b + ∑ q ∈ Q, log q ∧
      (radius b ≤ h → Q.Nonempty) := by
  have hl := log_pos (show 1 < b by linarith)
  have hr : 0 < radius b := by unfold radius; positivity
  by_cases hh : h < 0
  · refine ⟨∅, by simp, ?_, fun he => False.elim (by linarith)⟩
    rw [sum_empty, add_zero]
    exact (min_le_left _ _).trans_lt (hh.trans hr)
  let a := max 2 (b - h)
  have ha : 2 ≤ a := le_max_left _ _
  have hab : a ≤ b := max_le (by linarith) (by linarith)
  let Q := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊
  have hm := theta_window (by linarith : 0 ≤ a) (by linarith : 2 ≤ b) hab
  rw [theta_sub_eq_prime_band_sum hab] at hm
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hq
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hu
    have hlow : a < q := Nat.lt_of_floor_lt (lt_of_not_ge fun he =>
      hn (Nat.mem_primesLE.mpr ⟨he, hp⟩))
    have h2 : (2 : ℝ) < q := ha.trans_lt hlow
    have hne : q ≠ 2 := by exact_mod_cast (ne_of_gt h2)
    exact ⟨hp, hp.odd_of_ne_two hne, (le_max_right _ _).trans_lt hlow,
      (Nat.le_floor_iff (by linarith : 0 ≤ b)).mp hle⟩
  · refine lt_of_le_of_lt ?_ hm
    unfold a
    rcases le_total 2 (b - h) with ht | ht
    · rw [max_eq_right ht]
      linarith [min_le_left h (b - 2)]
    · rw [max_eq_left ht]
      exact min_le_right _ _
  · intro he
    rcases le_or_gt 2 (b - h) with ht | ht
    · by_contra hn
      have hQ : Q = ∅ := not_nonempty_iff_eq_empty.mp hn
      change b - a < radius b + ∑ q ∈ Q, log q at hm
      rw [hQ, sum_empty, add_zero] at hm
      have heq : a = b - h := max_eq_right (by linarith)
      linarith
    · have h3 : a < 3 := max_lt (by norm_num) (by linarith)
      refine ⟨3, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, by decide⟩, ?_⟩⟩
      · exact Nat.le_floor (by simpa using hb)
      · intro h3'
        have h' := (Nat.le_floor_iff (show 0 ≤ a by linarith)).mp (Nat.mem_primesLE.mp h3').1
        norm_num at h'
        linarith

/-- A common odd prime for every width at a prescribed split of the target.
Distinct second primes give distinct even sums. -/
theorem goldbach_intervals {x y : ℝ} (hy : 3 ≤ y) (hx : 3 ≤ x - y) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ x - y - radius (x - y) < p ∧ (p : ℝ) ≤ x - y ∧
      radius (x - p) < radius (y + radius (x - y)) ∧
      ∀ h : ℝ, ∃ Q : Finset ℕ,
        (∀ q ∈ Q, q.Prime ∧ Odd q ∧ Even (p + q) ∧ x - h < ↑(p + q) ∧ (↑(p + q) : ℝ) ≤ x) ∧
        min h (x - p - 2) < radius (x - p) + ∑ q ∈ Q, log q ∧
        (radius (x - p) ≤ h → Q.Nonempty) := by
  obtain ⟨P, hP, _, hne⟩ := odd_prime_window hx (radius (x - y))
  obtain ⟨p, hp⟩ := hne le_rfl
  obtain ⟨hp', hodd, hlo, hhi⟩ := hP p hp
  have hr : 3 ≤ x - (p : ℝ) := by linarith
  refine ⟨p, hp', hodd, hlo, hhi, radius_strict (by linarith) (by linarith), ?_⟩
  intro h
  obtain ⟨Q, hQ, hm, hn⟩ := odd_prime_window hr h
  refine ⟨Q, ?_, hm, hn⟩
  intro q hq
  obtain ⟨hprime, ho, hl, hu⟩ := hQ q hq
  exact ⟨hprime, ho, hodd.add_odd ho, by push_cast; linarith, by push_cast; linarith⟩

example : ∃ x y : ℝ, 3 ≤ y ∧ 3 ≤ x - y := ⟨6, 3, le_rfl, by norm_num⟩

example (x : ℝ) (hx : 6 ≤ x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Even (p + q) ∧
      x - radius (3 + radius (x - 3)) < ↑(p + q) ∧ (↑(p + q) : ℝ) ≤ x := by
  obtain ⟨p, hp, _, _, _, hr, h⟩ := goldbach_intervals (x := x) (y := 3) le_rfl (by linarith)
  obtain ⟨Q, hQ, _, hn⟩ := h (radius (3 + radius (x - 3)))
  obtain ⟨q, hq⟩ := hn hr.le
  obtain ⟨hq', _, he, hl, hu⟩ := hQ q hq
  exact ⟨p, q, hp, hq', he, hl, hu⟩

#print axioms goldbach_intervals

end D5.S3.Arith.Additive.GoldbachIntervals
