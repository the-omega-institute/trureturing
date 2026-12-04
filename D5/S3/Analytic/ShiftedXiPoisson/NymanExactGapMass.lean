/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass
   mirror-E: none(waiver:noncomputational-analytic-identity)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Evaluate the finite gap mass by residues, diagonal moments and reduction of an unequal pair. -/

import D5.S3.Analytic.Interpolation.PortSpacingReciprocal
import D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError

/-! The exact mass can be evaluated by residues at distinct squared gaps. When all gaps
have the same magnitude, reciprocal substitution reduces the mass to a finite sum of moments. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass

open Polynomial MeasureTheory Set Filter
open Finset (univ mem_univ prod_ne_zero_iff prod_div_distrib prod_const card_fin)
open NymanQuantitativeGapError (gapDefect gapDefectMass gap_defect_mass_properties)
open NymanMultipleGapCompensation (nodeFactor)
open NymanZeroDepthResolventCorrection (profile profile_moment)

private theorem numerator_degree {L : ℕ} (x : Fin L → ℝ) :
    ((∏ i, (X + C (x i))) - (X : ℝ[X]) ^ L).degree ≤ ↑(L - 1) := by
  let p : ℝ[X] := ∏ i, (X - C (- x i))
  have hpM : p.Monic := monic_prod_X_sub_C (fun i => - x i) univ
  have hpN : p.natDegree = L := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (- x i))]
    simp
  have hpD : p.degree = (L : WithBot ℕ) := by
    rw [degree_eq_natDegree hpM.ne_zero, hpN]
  have hX : ((X : ℝ[X]) ^ L).degree = (L : WithBot ℕ) := degree_X_pow L
  have hQ := degree_sub_lt_left (hpD.trans hX.symm) hpM.ne_zero
    (hpM.trans (monic_X_pow L).symm)
  have hp' : p = ∏ i, (X + C (x i)) := by
    unfold p
    exact Finset.prod_congr rfl fun i _ => by rw [map_neg, sub_neg_eq_add]
  rw [← hp']
  by_cases h : p - (X : ℝ[X]) ^ L = 0
  · simp [h]
  · rw [hpD, degree_eq_natDegree h] at hQ
    rw [degree_eq_natDegree h]
    exact WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hQ))

private theorem residue {L : ℕ} (hL : 0 < L) (x : Fin L → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hi : Function.Injective x) (t : ℝ) (ht : 0 < t) :
    1 - (∏ i, t / (t + x i)) = ∑ i, Lagrange.nodalWeight univ x i * x i ^ L / (t + x i) := by
  let p : ℝ[X] := ∏ i, (X + C (x i))
  let Q : ℝ[X] := p - X ^ L
  have hs : (univ : Finset (Fin L)).Nonempty := ⟨⟨0,hL⟩, mem_univ _⟩
  have hd : Q.degree ≤ ↑((univ : Finset (Fin L)).card - 1) := by
    simpa only [card_fin] using numerator_degree x
  have hden (i : Fin L) : 0 < t + x i := add_pos_of_pos_of_nonneg ht (hx i)
  have hprod : (∏ i, (t + x i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => (hden i).ne'
  have h := PortSpacingReciprocal.sum_nodalWeight_mul_eval_div_affine
    univ x hi.injOn hs t 1 Q hd (by simpa using fun i (_ : i ∈ univ) => (hden i).ne')
  have hval : Q.eval t = (∏ i, (t + x i)) - t ^ L := by
    simp [Q, p, Polynomial.eval_prod]
  have hroot (i : Fin L) : Q.eval (- x i) = (-1 : ℝ) ^ (L - 1) * x i ^ L := by
    have hp0 : p.eval (- x i) = 0 := by
      simp only [p, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      exact Finset.prod_eq_zero (mem_univ i) (neg_add_cancel _)
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hp0, zero_sub]
    have hdim : L = L - 1 + 1 := (Nat.sub_add_cancel hL).symm
    calc
      -(- x i) ^ L = -(((-1 : ℝ) * x i) ^ L) := by rw [neg_one_mul]
      _ = -((-1 : ℝ) ^ L * x i ^ L) := by rw [mul_pow]
      _ = _ := by
        rw [show (-1 : ℝ) ^ L = (-1) ^ (L - 1) * (-1) by nth_rw 1 [hdim]; exact pow_succ _ _]
        ring
  simp only [one_mul, neg_one_mul, card_fin, hval, hroot] at h
  have hsign : (-1 : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsum : (∑ i, Lagrange.nodalWeight univ x i * ((-1 : ℝ) ^ (L - 1) * x i ^ L) /
      (t + x i)) = (-1 : ℝ) ^ (L - 1) *
      (∑ i, Lagrange.nodalWeight univ x i * x i ^ L / (t + x i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum, mul_div_assoc] at h
  rw [prod_div_distrib, prod_const, card_fin, ← div_self hprod, ← sub_div]
  exact (mul_left_cancel₀ hsign h).symm

private theorem mass_integral_formula {L : ℕ} (hL : 0 < L) (p : Fin L → ℝ)
    (hi : Function.Injective (fun i => (p i) ^ 2))
    (hIntegrable : ∀ a : ℝ, IntegrableOn (fun u : ℝ => a ^ 2 / (u ^ 2 + a ^ 2)) (Ioi 0))
    (hMass : ∀ a : ℝ, (∫ u : ℝ in Ioi 0, a ^ 2 / (u ^ 2 + a ^ 2)) = (Real.pi / 2) * |a|) :
    (2 / Real.pi) * (∫ u : ℝ in Ioi 0, 1 - ∏ i, u ^ 2 / (u ^ 2 + (p i) ^ 2)) =
      ∑ i, Lagrange.nodalWeight univ (fun j => (p j) ^ 2) i * ((p i) ^ 2) ^ (L - 1) * |p i| := by
  let x (i : Fin L) := (p i) ^ 2
  let c (i : Fin L) := Lagrange.nodalWeight univ x i * (x i) ^ (L - 1)
  have hpoint (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      1 - (∏ i, u ^ 2 / (u ^ 2 + (p i) ^ 2)) =
        ∑ i, c i * ((p i) ^ 2 / (u ^ 2 + (p i) ^ 2)) := by
    rw [residue hL x (fun i => sq_nonneg _) hi (u ^ 2) (pow_pos hu 2)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c]
    have hL' : L - 1 + 1 = L := Nat.sub_add_cancel hL
    have hpowers : x i ^ L = x i ^ (L - 1) * x i := by
      rw [← pow_succ, hL']
    rw [hpowers]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint]
  rw [integral_finsetSum Finset.univ (fun i _ => (hIntegrable (p i)).const_mul (c i))]
  simp_rw [integral_const_mul, hMass]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (2 / Real.pi) * (c i * (Real.pi / 2 * |p i|)) = c i * |p i|
  field_simp [Real.pi_ne_zero]

private theorem singleton_cauchy_moment (a : ℝ) :
    IntegrableOn (fun u : ℝ => a ^ 2 / (u ^ 2 + a ^ 2)) (Ioi 0) ∧
    (∫ u : ℝ in Ioi 0, a ^ 2 / (u ^ 2 + a ^ 2)) = (Real.pi / 2) * |a| := by
  let p : Fin 1 → ℝ := fun _ => a
  have hp := gap_defect_mass_properties 0 p
  have hM : gapDefectMass p = |a| :=
    le_antisymm (by simpa [p] using hp.2.2.1) (by simpa [p] using hp.2.1 0)
  have hpoint (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      gapDefect p u = a ^ 2 / (u ^ 2 + a ^ 2) := by
    change 0 < u at hu
    have hden : u ^ 2 + a ^ 2 ≠ 0 := (by positivity : 0 < u ^ 2 + a ^ 2).ne'
    simp only [gapDefect, nodeFactor, Fin.prod_univ_one, p]
    field_simp [hden]
    ring
  refine ⟨hp.1.congr_fun hpoint measurableSet_Ioi, ?_⟩
  unfold gapDefectMass at hM
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint] at hM
  apply (mul_left_cancel₀ (a := (2 / Real.pi : ℝ)) (by positivity : 2 / Real.pi ≠ 0))
  rw [hM]
  field_simp [Real.pi_ne_zero]

/-- For distinct squared gaps, the half-line mass is a barycentric sum. -/
theorem mass_eq_barycentric_sum (r : ℕ) :
    let M := gapDefectMass (L := r + 1)
    ∀ (p : Fin (r + 1) → ℝ), Function.Injective (fun i => (p i) ^ 2) →
      M p = ∑ i, Lagrange.nodalWeight univ (fun j => (p j) ^ 2) i * ((p i) ^ 2) ^ r * |p i| := by
  dsimp only
  intro p hi
  have h := mass_integral_formula (Nat.zero_lt_succ r) p hi
    (fun a => (singleton_cauchy_moment a).1) (fun a => (singleton_cauchy_moment a).2)
  simpa [gapDefectMass, gapDefect, nodeFactor] using h

private theorem inverseMoment (n : ℕ) :
    (∫ u : ℝ in Ioi 0, ((u ^ 2 / (1 + u ^ 2)) ^ n) * (1 + u ^ 2)⁻¹) =
      ∫ u : ℝ in Ioi 0, profile u ^ (n + 1) := by
  have hmap : (fun u : ℝ => u⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hu))
    · intro hy
      exact ⟨y⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hy)), inv_inv y⟩
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Ioi 0) u :=
    (hasDerivAt_inv (ne_of_gt hu)).hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inv_injective.injOn
    (fun u : ℝ => (profile u) ^ (n+1))
  rw [hmap] at h
  refine Eq.trans ?_ h.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hsq : 0 < u ^ 2 := pow_pos hu 2
  have hcoeff : profile u⁻¹ = u ^ 2 / (1 + u ^ 2) := by
    unfold profile
    rw [inv_pow]
    field_simp [ne_of_gt (mem_Ioi.mp hu)]
    ring
  have hmul : (u ^ 2)⁻¹ * (u ^ 2 / (1 + u ^ 2)) = (1 + u ^ 2)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
  dsimp only
  rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr hsq.le), smul_eq_mul, hcoeff,
    pow_succ (u ^ 2 / (1 + u ^ 2)) n]
  rw [mul_left_comm, hmul, mul_comm]



private theorem unitEqualMoment (L : ℕ) :
    (2 / Real.pi) * (∫ u : ℝ in Ioi 0, 1 - (u ^ 2 / (1 + u ^ 2)) ^ L) =
      ∑ i ∈ Finset.range L, (Nat.centralBinom i : ℝ) / 4 ^ i := by
  let r (u : ℝ) := u ^ 2 / (1 + u ^ 2)
  have hpt (u : ℝ) :
      1 - r u ^ L = ∑ i ∈ Finset.range L, r u ^ i * (1 + u ^ 2)⁻¹ := by
    have h : (1 + u ^ 2)⁻¹ = 1 - r u := by
      dsimp [r]
      field_simp
      ring
    simpa only [h, Finset.sum_mul] using (geom_sum_mul_neg (r u) L).symm
  have hmem (u : ℝ) : r u ∈ Set.Icc 0 1 := by
    dsimp [r]
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hi (i : ℕ) : IntegrableOn (fun u => r u ^ i * (1 + u ^ 2)⁻¹) (Ioi 0) := by
    have hm : Measurable (fun u => r u ^ i * (1 + u ^ 2)⁻¹) := by dsimp [r]; fun_prop
    refine integrable_inv_one_add_sq.integrableOn.mono' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hmem u).1 _) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hmem u).1 (hmem u).2)
  simp_rw [show (fun u : ℝ => 1 - (u ^ 2 / (1 + u ^ 2)) ^ L) =
      (fun u : ℝ => ∑ i ∈ Finset.range L, r u ^ i * (1 + u ^ 2)⁻¹) from funext hpt,
      integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [r]
  rw [inverseMoment i, profile_moment]
  field_simp [Real.pi_ne_zero]


/-- At equal gaps, reciprocal substitution reduces the mass to ordinary moments. -/
theorem mass_eq_equal_gap_sum (r : ℕ) :
    let M := gapDefectMass (L := r + 1)
    ∀ a : ℝ, M (fun _ : Fin (r + 1) => a) =
      |a| * ∑ i ∈ Finset.range (r + 1), (Nat.centralBinom i : ℝ) / 4 ^ i := by
  dsimp only
  intro a
  have hs := (gap_defect_mass_properties r (fun _ => (1 : ℝ))).2.2.2 a
  simp only [mul_one] at hs
  rw [hs]
  congr 1
  unfold gapDefectMass gapDefect nodeFactor
  simpa only [one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_comm _ (1 : ℝ)]
    using unitEqualMoment (r + 1)

/-- An unequal pair can be reduced while allowing every other gap to repeat. -/
theorem mass_eq_reduce_pair (r : ℕ) :
    let M := gapDefectMass (L := r + 2)
    ∀ (p : Fin r → ℝ) (a b : ℝ), a ^ 2 ≠ b ^ 2 →
      M (Fin.cons a (Fin.cons b p)) =
        (a ^ 2 * gapDefectMass (Fin.cons a p) - b ^ 2 * gapDefectMass (Fin.cons b p)) /
          (a ^ 2 - b ^ 2) := by
  dsimp only
  intro p a b h
  let pA : Fin (r + 1) → ℝ := Fin.cons a p
  let pB : Fin (r + 1) → ℝ := Fin.cons b p
  let pAB : Fin (r + 2) → ℝ := Fin.cons a pB
  have hpoint (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      a ^ 2 * gapDefect pA u - b ^ 2 * gapDefect pB u =
        (a ^ 2 - b ^ 2) * gapDefect pAB u := by
    change 0 < u at hu
    have ha : u ^ 2 + a ^ 2 ≠ 0 := (by positivity : 0 < u ^ 2 + a ^ 2).ne'
    have hb : u ^ 2 + b ^ 2 ≠ 0 := (by positivity : 0 < u ^ 2 + b ^ 2).ne'
    simp only [gapDefect, nodeFactor, pA, pB, pAB, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    field_simp [ha, hb]
    ring
  have ha := (gap_defect_mass_properties r pA).1.const_mul (a ^ 2)
  have hb := (gap_defect_mass_properties r pB).1.const_mul (b ^ 2)
  have hinter := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpoint
  rw [integral_sub ha hb, integral_const_mul, integral_const_mul, integral_const_mul] at hinter
  change gapDefectMass pAB = (a ^ 2 * gapDefectMass pA - b ^ 2 * gapDefectMass pB) / (a ^ 2 - b ^ 2)
  apply (eq_div_iff (sub_ne_zero.mpr h)).2
  unfold gapDefectMass
  linarith only [congrArg ((2 / Real.pi) * ·) hinter]

end D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass
