/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational Sturm variations classify sedentariness for every proper-divisor mask. -/

import D5.S3.Combinatorics.Graph.IntegralCirculant.DivisorGrid
import D5.S3.Geometry.AlgebraicBoundary.RationalUnitCircleSturm
import D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Polynomial

/-! # An exact rational test for sedentariness of integral circulants

Theorem 5.7 of Meagher, Monterde and Nguyen (arXiv:2611.00567v1) characterizes
sedentariness by the necklace polynomial on the unit circle. The proper-divisor
mask determines that polynomial through integer Ramanujan sums and totients.
-/

noncomputable section
open Polynomial Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.IntegralCirculant

open D5.S3.Analytic.Certified.FiniteRamanujanDivisorIdentity (ramanujanSum)
open D5.S3.Arith.RoldanCirculantEnergyP2Q3 (ramanujan_gcd_of_dvd)
open D5.S3.Geometry.AlgebraicBoundary.RationalUnitCircleSturm
  (halfAngleNorm unitCircle_root_free_iff)
open D5.S3.Quantum.Dynamics.CompleteGraphProducts (amplitude SedentaryAt phase phase_add)
open PowerTwoSedentariness (gcdGraph return_fourier)
open SoSpectral (intValue intRam_cast)

private theorem intValue_complex {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.divisors) (j : ℕ) :
    (intValue n D j : ℂ) = ∑ d ∈ D, ramanujanSum (n / d) j := by
  rw [intValue, Int.cast_sum]
  apply sum_congr rfl
  intro d hd
  exact intRam_cast (Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_divisors (hD hd)))
    (Nat.pos_of_mem_divisors (hD hd))) j

private theorem sum_gcd_classes {A : Type*} [AddCommMonoid A] (n : ℕ) [NeZero n]
    (f : ℕ → A) :
    ∑ j : ZMod n, f (n.gcd j.val) = ∑ g ∈ n.divisors, (n / g).totient • f g := by
  calc
    _ = ∑ j : Fin n, f (n.gcd j.val) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv n).toEquiv
      intro j
      change f (n.gcd j.val) = f (n.gcd (ZMod.finEquiv n j).val)
      rw [D5.S3.ConceptDynamics.Coding.CountedOrderTypeGyration.finEquiv_eq_natCast,
        ZMod.val_natCast_of_lt j.isLt]
    _ = ∑ k ∈ range n, f (n.gcd k) := Fin.sum_univ_eq_sum_range (fun k => f (n.gcd k)) n
    _ = _ := by
      have hg (k : ℕ) (_ : k ∈ range n) : n.gcd k ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne n⟩
      rw [← sum_fiberwise_of_maps_to hg (fun k => f (n.gcd k))]
      apply sum_congr rfl
      intro g hg
      rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hg), ← sum_const]
      apply sum_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2]

private theorem amplitude_eq_weighted_sum {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (u : ZMod n) (t : ℝ) :
    amplitude (gcdGraph n D hD) u t =
      (n : ℂ)⁻¹ * ∑ g ∈ n.divisors, ((n / g).totient : ℂ) * phase t (intValue n D g) := by
  rw [return_fourier n D hD u t, div_eq_mul_inv, mul_comm _ ((n : ℂ)⁻¹)]
  have hdiv := hD.trans Nat.properDivisors_subset_divisors
  have hphase (j : ZMod n) :
      phase t (∑ d ∈ D, ramanujanSum (n / d) j.val) =
        phase t (intValue n D (n.gcd j.val)) := by
    congr 1
    rw [intValue_complex hdiv]
    apply sum_congr rfl
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors (hdiv hd)
    exact ramanujan_gcd_of_dvd (n / d) n j.val (Nat.div_pos
      (Nat.le_of_dvd (NeZero.pos n) hdn) (Nat.pos_of_mem_divisors (hdiv hd)))
      (Nat.div_dvd_of_dvd hdn)
  simp_rw [hphase]
  rw [sum_gcd_classes n (fun g => phase t (intValue n D g))]
  simp only [nsmul_eq_mul]

private theorem eigenvalues_nonempty (n : ℕ) [NeZero n] (D : Finset ℕ) :
    (n.divisors.image (intValue n D)).Nonempty :=
  ⟨_, mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne n⟩)⟩

/-- The common shift of the exponents, given by the least integer eigenvalue. -/
def leastEigenvalue (n : ℕ) [NeZero n] (D : Finset ℕ) : ℤ :=
  (n.divisors.image (intValue n D)).min' (eigenvalues_nonempty n D)

private theorem leastEigenvalue_le {n : ℕ} [NeZero n] (D : Finset ℕ) {g : ℕ}
    (hg : g ∈ n.divisors) : leastEigenvalue n D ≤ intValue n D g :=
  min'_le _ _ (mem_image_of_mem _ hg)

/-- The necklace polynomial of the mask, with every gcd class counted with its totient. -/
def necklace (n : ℕ) [NeZero n] (D : Finset ℕ) : ℚ[X] :=
  ∑ g ∈ n.divisors,
    C ((n / g).totient : ℚ) * X ^ (intValue n D g - leastEigenvalue n D).toNat

private theorem necklace_eval_one (n : ℕ) [NeZero n] (D : Finset ℕ) :
    (necklace n D).eval 1 = n := by
  simp only [necklace, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  have h := sum_gcd_classes n (fun _ => (1 : ℚ))
  simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] using h.symm

private def unitPhase (t : ℝ) : ℂ := Complex.exp (Complex.ofReal t * Complex.I)

private theorem norm_unitPhase (t : ℝ) : ‖unitPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem phase_split {n : ℕ} [NeZero n] (D : Finset ℕ) {g : ℕ}
    (hg : g ∈ n.divisors) (t : ℝ) :
    phase t (intValue n D g) =
      phase t (leastEigenvalue n D) *
        unitPhase t ^ (intValue n D g - leastEigenvalue n D).toNat := by
  let k := (intValue n D g - leastEigenvalue n D).toNat
  have hk : unitPhase t ^ k = phase t (k : ℂ) := by
    rw [unitPhase, ← Complex.exp_nat_mul, phase]
    congr 1
    ring
  rw [hk, ← phase_add]
  congr 1
  have hk' : (k : ℤ) = intValue n D g - leastEigenvalue n D :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (leastEigenvalue_le D hg))
  rw [← Int.cast_natCast, hk', Int.cast_sub]
  ring

/-- The normalized necklace value gives the exact return norm for every real time. -/
theorem amplitude_norm_eq_necklace {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (u : ZMod n) (t : ℝ) :
    ‖amplitude (gcdGraph n D hD) u t‖ =
      ‖(necklace n D).eval₂ (Rat.castHom ℂ) (Complex.exp (Complex.ofReal t * Complex.I))‖ / n := by
  rw [amplitude_eq_weighted_sum hD, necklace]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Rat.coe_castHom,
    Rat.cast_natCast]
  suffices h :
      (∑ g ∈ n.divisors, ((n / g).totient : ℂ) * phase t (intValue n D g)) =
      phase t (leastEigenvalue n D) * ∑ g ∈ n.divisors,
        ((n / g).totient : ℂ) * unitPhase t ^ (intValue n D g - leastEigenvalue n D).toNat by
    rw [h, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hn : ‖phase t (leastEigenvalue n D)‖ = 1 := by
      exact_mod_cast D5.S3.Quantum.Dynamics.CompleteGraphProducts.phase_norm t
        (leastEigenvalue n D : ℝ)
    rw [hn, one_mul, div_eq_mul_inv, mul_comm]
    rfl
  rw [mul_sum]
  apply sum_congr rfl
  intro g hg
  rw [phase_split D hg]
  ring

private theorem exists_pos_unitPhase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, 0 < t ∧ unitPhase t = z := by
  refine ⟨z.arg + 2 * Real.pi, by linarith [Real.pi_pos, Complex.neg_pi_lt_arg z], ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  have hperiod : Complex.ofReal (z.arg + 2 * Real.pi) * Complex.I =
      (z.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [unitPhase, hperiod, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  exact h

private theorem exists_minimum_return {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (u : ZMod n) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ,
      ‖amplitude (gcdGraph n D hD) u t₀‖ ≤ ‖amplitude (gcdGraph n D hD) u t‖ := by
  have hf : Continuous (fun z : ℂ => ‖(necklace n D).eval₂ (Rat.castHom ℂ) z‖) :=
    ((necklace n D).continuous_eval₂ (Rat.castHom ℂ)).norm
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    ⟨1, by simp⟩ hf.continuousOn
  have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  obtain ⟨t₀, ht₀, hphase⟩ := exists_pos_unitPhase hz'
  refine ⟨t₀, ht₀, fun t => ?_⟩
  rw [amplitude_norm_eq_necklace hD, amplitude_norm_eq_necklace hD]
  change ‖(necklace n D).eval₂ (Rat.castHom ℂ) (unitPhase t₀)‖ / n ≤
    ‖(necklace n D).eval₂ (Rat.castHom ℂ) (unitPhase t)‖ / n
  rw [hphase]
  exact div_le_div_of_nonneg_right
    (hmin (Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact norm_unitPhase t)))
    (Nat.cast_nonneg n)

private theorem sedentary_iff_root_free {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (u : ZMod n) :
    SedentaryAt (gcdGraph n D hD) u ↔
      ∀ z : ℂ, ‖z‖ = 1 → (necklace n D).eval₂ (Rat.castHom ℂ) z ≠ 0 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  constructor
  · rintro ⟨c, hc, hbound⟩ z hz hp
    obtain ⟨t, ht, hphase⟩ := exists_pos_unitPhase hz
    have h := hbound t ht
    rw [amplitude_norm_eq_necklace hD] at h
    change c ≤ ‖(necklace n D).eval₂ (Rat.castHom ℂ) (unitPhase t)‖ / n at h
    rw [hphase, hp, norm_zero, zero_div] at h
    exact hc.not_ge h
  · intro h
    obtain ⟨t₀, _, hmin⟩ := exists_minimum_return hD u
    refine ⟨_, ?_, fun t _ => hmin t⟩
    rw [amplitude_norm_eq_necklace hD]
    exact div_pos (norm_pos_iff.mpr (h (unitPhase t₀) (norm_unitPhase t₀))) hn

/-- Every vertex is sedentary exactly when the rational Sturm test succeeds. -/
theorem sedentary_iff_rational_sturm {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (u : ZMod n) :
    SedentaryAt (gcdGraph n D hD) u ↔
      (necklace n D).eval (-1) ≠ 0 ∧
        let H := halfAngleNorm (necklace n D)
        let cs := H.sturmSeq H.derivative
        List.signVariations (cs.map (fun q => q.leadingCoeff * (-1) ^ q.natDegree)) =
          List.signVariations (cs.map Polynomial.leadingCoeff) := by
  rw [sedentary_iff_root_free hD]
  apply unitCircle_root_free_iff
  simpa only [necklace_eval_one, Nat.cast_ne_zero] using (NeZero.ne n)

end D5.S3.Combinatorics.Graph.IntegralCirculant
