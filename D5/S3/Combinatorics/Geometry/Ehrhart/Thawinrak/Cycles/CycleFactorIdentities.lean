/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/CycleFactorIdentities
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cycle Factor Identities for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.FactorCoefficients

set_option autoImplicit false
namespace ThawinrakCycles
open PowerSeries Finset
open scoped BigOperators

private noncomputable abbrev G : PowerSeries ℚ := PowerSeries.mk 1
private noncomputable abbrev Z : PowerSeries ℚ := G * X

private theorem coeff_subst_range (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (F.subst Z) = ∑ b ∈ range (n + 1), coeff b F * coeff n (Z ^ b) := by
  have hz : constantCoeff Z = 0 := by simp
  rw [coeff_subst' (.of_constantCoeff_zero hz)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro b hb
  by_contra hn
  have hlt : n < b := by simpa using hn
  have hz' := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) b) n hlt
  exact hb (by simp [hz'])

theorem auxiliary_source_coeff (v n : ℕ) (w : ℚ) :
    (sourceS n v).eval w = coeff n ((PowerSeries.exp ℚ).subst
      (PowerSeries.mk fun r => ((v : ℚ) * ∑ j ∈ range r, w ^ (j + 1)) / r)) := by
  rw [← auxiliary_series_identity, coeff_subst_range]
  cases n with
  | zero => simp [sourceS, psi]
  | succ n =>
    rw [sum_range_succ']
    have hzero :
        coeff 0 (PowerSeries.mk fun n => (psi n v).eval w) *
          coeff (n + 1) (Z ^ 0) = 0 := by simp
    rw [hzero, add_zero]
    change Polynomial.evalRingHom w (∑ b ∈ range (n + 1),
      Polynomial.C (n.choose b : ℚ) * psi (b + 1) v) = _
    simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, coeff_mk]
    apply sum_congr rfl
    intro b hb
    have hbn : b ≤ n := Nat.le_of_lt_succ (mem_range.mp hb)
    have he : coeff (n + 1) (Z ^ (b + 1)) = (n.choose b : ℚ) := by
      rw [mul_pow, coeff_mul_X_pow', ite_eq_left (by omega),
        mk_one_pow_eq_mk_choose_add, coeff_mk]
      rw [show b + (n + 1 - (b + 1)) = n by omega]
    rw [he, mul_comm]

private theorem alpha_eval (b : ℕ) (w : ℚ) :
    ((b : ℚ) + 1) * (phi (b + 1)).eval w = (psi b 1).eval w := by
  change ((b : ℚ) + 1) * Polynomial.evalRingHom w (phi (b + 1)) =
    Polynomial.evalRingHom w (psi b 1)
  simp only [phi, psi, map_mul, map_prod, map_sub, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, Nat.cast_one, one_mul]
  rw [prod_range_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simp only [Nat.cast_zero, zero_mul, sub_zero, mul_one, Nat.cast_succ]
  have hpre : ((b : ℚ) + 1) * (((b : ℚ) + 1) * (b.factorial : ℚ))⁻¹ =
      (b.factorial : ℚ)⁻¹ := by
    have hb : (b : ℚ) + 1 ≠ 0 := by positivity
    have hz : (b.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [← mul_assoc, hpre]
  congr 1
  exact prod_congr rfl fun i _ => by ring

private theorem coeff_geometric_mul_succ (F : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) (G * F) = coeff n (G * F) + coeff (n + 1) F := by
  have h : G * F = G * F * X + F := by
    calc
      G * F = G * F * X + (G * (1 - X)) * F := by ring
      _ = _ := by rw [mk_one_mul_one_sub_eq_one ℚ, one_mul]
  have hc := congrArg (coeff (n + 1)) h
  simpa only [map_add, coeff_succ_mul_X] using hc

theorem principal_sourceR_coeff (n : ℕ) (w : ℚ) :
    (sourceR n).eval w = coeff n ((PowerSeries.exp ℚ).subst (PowerSeries.mk fun r =>
      (∑ j ∈ range (r + 1), w ^ j) / r)) := by
  rw [← principal_series_identity]
  let F : PowerSeries ℚ := (PowerSeries.mk fun b => (psi b 1).eval w).subst Z
  change _ = coeff n (G * F)
  have hR (r : ℕ) : (sourceR r).eval w =
      ∑ b ∈ range (r + 1), (r.choose b : ℚ) * (psi b 1).eval w := by
    change Polynomial.evalRingHom w (sourceR r) = _
    simp only [sourceR, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, alpha_eval]
  induction n with
  | zero =>
    rw [hR, coeff_zero_eq_constantCoeff, map_mul]
    have hz : constantCoeff Z = 0 := by simp
    change _ = constantCoeff G * MvPowerSeries.constantCoeff _
    rw [constantCoeff_subst_of_constantCoeff_zero hz]
    simp [psi]
  | succ n ih =>
    rw [coeff_geometric_mul_succ, ← ih]
    have hf : coeff (n + 1) F = (sourceS (n + 1) 1).eval w := by
      rw [show F = _ from auxiliary_series_identity 1 w, auxiliary_source_coeff]
    rw [hf, hR, hR]
    change _ = _ + Polynomial.evalRingHom w
      (∑ b ∈ range (n + 1), Polynomial.C (n.choose b : ℚ) * psi (b + 1) 1)
    simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    let a (b : ℕ) := (psi b 1).eval w
    change (∑ b ∈ range (n + 2), ↑((n + 1).choose b) * a b) =
      (∑ b ∈ range (n + 1), ↑(n.choose b) * a b) +
        ∑ b ∈ range (n + 1), ↑(n.choose b) * a (b + 1)
    have he : (∑ b ∈ range (n + 1), ↑(n.choose b) * a b) =
        (∑ b ∈ range (n + 1), ↑(n.choose (b + 1)) * a (b + 1)) + a 0 := by
      rw [sum_range_succ', sum_range_succ (fun b => ↑(n.choose (b + 1)) * a (b + 1))]
      simp
    rw [he, sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ,
      Nat.cast_add, add_mul, sum_add_distrib]
    ring

theorem principal_sourceT_coeff (n : ℕ) (w : ℚ) :
    (sourceT n).eval w = w / ((n : ℚ) + 2) *
      coeff n ((PowerSeries.exp ℚ).subst (PowerSeries.mk fun r =>
        (∑ j ∈ range (r + 1), w ^ j) / r)) := by
  have h := congrArg (Polynomial.evalRingHom w) (sourceT_mul n)
  simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [← principal_sourceR_coeff]
  have hn : (n : ℚ) + 2 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hn).mpr (by simpa only [mul_comm (Polynomial.eval w (sourceT n))] using h)

theorem auxiliarySum_sourceS (n v : ℕ) :
    auxiliarySum n v = Polynomial.C (n.factorial : ℚ) * sourceS n v := by
  apply Polynomial.funext
  intro w
  simp only [Polynomial.eval_mul, Polynomial.eval_C, auxiliary_cycle_egf, auxiliary_source_coeff]

theorem assembledSum_source_unconditional {P A : Type*} [Fintype P] [DecidableEq P]
    [Fintype A] [DecidableEq A] (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ)
    (hn : (∑ l, blockSize r k ell l) = n) :
    assembledSum r k v ell n =
      Polynomial.C (n.factorial : ℚ) * (∏ x, sourceT (r x)) * ∏ j, sourceS (k j) (v j) := by
  apply Polynomial.funext
  intro w
  rw [assembledSum_egf _ _ _ _ _ hn]
  have hf (l : BlockLabel P A) :
      seriesFactor r k v w l = (sourceFactor r k v l).eval w := by
    rcases l with _ | (x | j)
    · simp [seriesFactor, sourceFactor]
    · exact (principal_sourceT_coeff (r x) w).symm
    · exact (auxiliary_source_coeff (v j) (k j) w).symm
  simp_rw [hf]
  rw [Fintype.prod_option, Fintype.prod_sum_type]
  change _ = Polynomial.evalRingHom w _
  simp only [sourceFactor, map_mul, map_prod, Polynomial.coe_evalRingHom,
    Polynomial.eval_one, Polynomial.eval_C, one_mul, mul_assoc]


end ThawinrakCycles
