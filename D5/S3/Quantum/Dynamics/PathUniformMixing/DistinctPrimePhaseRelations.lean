/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: [mathlib/module/Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots]
   utility: none
   digest: The common positive-time phase orbit for paths of distinct odd prime denominators. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Tower

/-! The common positive-time phase orbit for paths of distinct odd prime denominators. -/

open Polynomial IntermediateField Set
open scoped BigOperators

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations

open CartesianCyclotomicSeparation (cyclotomicSubfield minpoly_natDegree_of_coprime)
open PrimePowerRelations
open PositiveOrbitTransfer (phaseOrbit)
open D5.S3.Fourier.WeightedPhaseRelationLattice (closure_real_phase_orbit)

noncomputable section

private theorem minpoly_over_coprime_cyclotomic {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hcop : m.Coprime b) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    minpoly (cyclotomicSubfield b) ζ = cyclotomic m (cyclotomicSubfield b) := by
  let L := cyclotomicSubfield b
  have hint : IsIntegral L ζ := ((hζ.isIntegral hm).tower_top (A := ℚ)).tower_top
  have hdvd := minpoly.dvd_map_of_isScalarTower ℚ L ζ
  rw [← cyclotomic_eq_minpoly_rat hζ hm, map_cyclotomic] at hdvd
  symm
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (cyclotomic.monic m L) hdvd
    (by rw [minpoly_natDegree_of_coprime hm hb hcop hζ, natDegree_cyclotomic])

private theorem eval_zero_iff_coeff_constant {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hcop : p.Coprime b) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (P : (cyclotomicSubfield b)[X]) (hP : P.natDegree < p) :
    aeval ζ P = 0 ↔ ∀ j < p, P.coeff j = P.coeff 0 := by
  let L := cyclotomicSubfield b
  have hm := minpoly_over_coprime_cyclotomic hp.pos hb hcop hζ
  have hgeom : cyclotomic p L = ∑ j ∈ Finset.range p, X ^ j := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := L) hp (n := 0)
    simpa using h
  have hc : ∀ j < p, (cyclotomic p L).coeff j = 1 := by
    intro j hj
    rw [hgeom, finsetSum_coeff]
    simp [coeff_X_pow, hj]
  constructor
  · intro h0
    obtain ⟨Q, hQ⟩ := hm ▸ minpoly.dvd L ζ h0
    have hq : Q.natDegree = 0 := by
      by_cases hzero : Q = 0
      · simp [hzero]
      · rw [hQ, natDegree_mul (cyclotomic_ne_zero _ _) hzero,
          natDegree_cyclotomic, Nat.totient_prime hp] at hP
        omega
    rw [hQ, eq_C_of_natDegree_eq_zero hq, mul_comm]
    intro j hj
    rw [coeff_C_mul, coeff_C_mul, hc j hj, hc 0 hp.pos]
  · intro hcP
    have hEq : P = C (P.coeff 0) * cyclotomic p L := by
      ext j
      rw [coeff_C_mul]
      by_cases hj : j < p
      · rw [hcP j hj, hc j hj, mul_one]
      · have hcj : (cyclotomic p L).natDegree < j := by
          rw [natDegree_cyclotomic, Nat.totient_prime hp]
          omega
        rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega),
          coeff_eq_zero_of_natDegree_lt hcj, mul_zero]
    rw [hEq, map_mul, ← hm, minpoly.aeval, mul_zero]

private theorem symmetric_eval_add_constant_eq_zero_iff {p b : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hb : 0 < b) (hcop : p.Coprime b) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (v : PathIndex p → ℤ) (a : cyclotomicSubfield b) :
    aeval ζ (symmetricPoly v) + (a : ℂ) = 0 ↔ ∀ i, (v i : cyclotomicSubfield b) = a := by
  let L := cyclotomicSubfield b
  let P : L[X] := (symmetricPoly v).map (algebraMap ℚ L) + C a
  have hcoeff (j : ℕ) : P.coeff j =
      algebraMap ℚ L ((symmetricPoly v).coeff j) + (if j = 0 then a else 0) := by
    simp [P, coeff_C]
  have hcoeff0 : P.coeff 0 = a := by
    rw [hcoeff, coeff_symmetricPoly_zero_or_ge v (Or.inl rfl)]
    simp
  have hPdeg : P.natDegree < p := by
    have h := hp.pos
    have hdeg : P.natDegree ≤ p - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hcoeff, coeff_symmetricPoly_zero_or_ge v (Or.inr (by omega)),
        ite_eq_right (by omega)]
      simp
    omega
  have hEval : aeval ζ P = aeval ζ (symmetricPoly v) + (a : ℂ) := by
    change aeval ζ ((symmetricPoly v).map (algebraMap ℚ L) + C a) = _
    rw [map_add, aeval_map_algebraMap, aeval_C]
    rfl
  rw [← hEval, eval_zero_iff_coeff_constant hp hb hcop hζ P hPdeg]
  have hlow (i : PathIndex p) : P.coeff i.val = (v i : L) := by
    have hi := Finset.mem_Icc.mp i.property
    rw [hcoeff, coeff_symmetricPoly_low hodd v i, ite_eq_right (by omega), add_zero]
    simp
  constructor
  · intro h i
    have hi := Finset.mem_Icc.mp i.property
    rw [← hlow i, h i.val (by omega), hcoeff0]
  · intro h j hj
    rw [hcoeff0]
    by_cases hz : j = 0
    · rw [hz, hcoeff0]
    by_cases hsmall : j ≤ p / 2
    · let i : PathIndex p := ⟨j, Finset.mem_Icc.mpr ⟨by omega, hsmall⟩⟩
      exact (hlow i).trans (h i)
    · let i : PathIndex p := ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hlow' : P.coeff (p - j) = (v i : L) := hlow i
      rw [hcoeff, ite_eq_right hz, add_zero, ← coeff_symmetricPoly_reflect hj.le]
      rw [hcoeff, ite_eq_right (by omega), add_zero] at hlow'
      exact hlow'.trans (h i)


private def primitivePhase (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

private theorem symmetric_eval_mem_cyclotomic (p : ℕ) (v : PathIndex p → ℤ) :
    aeval (primitivePhase p) (symmetricPoly v) ∈ cyclotomicSubfield p := by
  rw [aeval_symmetricPoly]
  have hζ : primitivePhase p ∈ cyclotomicSubfield p :=
    mem_adjoin_simple_self ℚ _
  apply Submodule.sum_mem (cyclotomicSubfield p).toSubmodule
  intro i _
  change (v i : ℂ) * (primitivePhase p ^ i.val + primitivePhase p ^ (p - i.val))
    ∈ cyclotomicSubfield p
  exact mul_mem ((cyclotomicSubfield p).intCast_mem (v i))
    (add_mem (pow_mem hζ _) (pow_mem hζ _))

private theorem prime_mixed_frequency_relation {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (u : PathIndex p → ℤ) (v : PathIndex q → ℤ) :
    (∑ i, (u i : ℝ) * frequency p i) + (∑ j, (v j : ℝ) * frequency q j) = 0 ↔
      ∃ a : ℤ, (∀ i, u i = a) ∧ ∀ j, v j = -a := by
  let U : ℂ := aeval (primitivePhase p) (symmetricPoly u)
  let V : ℂ := aeval (primitivePhase q) (symmetricPoly v)
  have hcop := (Nat.coprime_primes hp hq).2 hne
  have hζp : IsPrimitiveRoot (primitivePhase p) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hζq : IsPrimitiveRoot (primitivePhase q) q :=
    Complex.isPrimitiveRoot_exp q hq.ne_zero
  have hbridge (n : ℕ) (hn : n ≠ 0) (w : PathIndex n → ℤ) :
      aeval (primitivePhase n) (symmetricPoly w) =
        ((∑ i, (w i : ℝ) * frequency n i : ℝ) : ℂ) := by
    rw [aeval_symmetricPoly]
    push_cast
    simp_rw [← root_pair_eq_frequency hn]
    rfl
  have hequiv :
      (∑ i, (u i : ℝ) * frequency p i) + (∑ j, (v j : ℝ) * frequency q j) = 0 ↔
        U + V = 0 := by
    change _ ↔ aeval (primitivePhase p) (symmetricPoly u) +
      aeval (primitivePhase q) (symmetricPoly v) = 0
    rw [hbridge p hp.ne_zero, hbridge q hq.ne_zero, ← Complex.ofReal_add,
      ← Complex.ofReal_zero, Complex.ofReal_inj]
  rw [hequiv]
  have hU : U ∈ cyclotomicSubfield p := symmetric_eval_mem_cyclotomic p u
  have hV : V ∈ cyclotomicSubfield q := symmetric_eval_mem_cyclotomic q v
  constructor
  · intro h
    let a₀ : cyclotomicSubfield q := ⟨V, hV⟩
    have hleft := (symmetric_eval_add_constant_eq_zero_iff hp hop hq.pos hcop hζp u a₀).1 h
    let i₀ : PathIndex p := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩⟩
    let a : ℤ := u i₀
    have hl : ∀ i, u i = a := by
      intro i
      have he := (hleft i).trans (hleft i₀).symm
      exact_mod_cast he
    have hVeq : V = (a : ℂ) := by
      have he := congrArg (fun z : cyclotomicSubfield q => (z : ℂ)) (hleft i₀)
      simpa [a, a₀] using he.symm
    let a₁ : cyclotomicSubfield p := ⟨U, hU⟩
    have hright :=
      (symmetric_eval_add_constant_eq_zero_iff hq hoq hp.pos hcop.symm hζq v a₁).1 (by
        change V + U = 0
        rw [add_comm, h])
    have hUeq : U = -(a : ℂ) := eq_neg_of_add_eq_zero_left (by simpa [hVeq] using h)
    refine ⟨a, hl, fun j => ?_⟩
    have hj := congrArg (fun z : cyclotomicSubfield p => (z : ℂ)) (hright j)
    have hj' : (v j : ℂ) = -(a : ℂ) := hj.trans hUeq
    exact_mod_cast hj'
  · rintro ⟨a, hu, hv⟩
    have hLeft : U + (a : ℂ) = 0 :=
      (symmetric_eval_add_constant_eq_zero_iff hp hop hq.pos hcop hζp u
        (a : cyclotomicSubfield q)).2 (fun i => by rw [hu])
    have hRight : V + (-a : ℤ) = 0 :=
      (symmetric_eval_add_constant_eq_zero_iff hq hoq hp.pos hcop.symm hζq v
        ((-a : ℤ) : cyclotomicSubfield p)).2 (fun j => by rw [hv])
    push_cast at hRight
    linear_combination hLeft + hRight

/-- The two native even-mode families use the same time and sign convention. -/
noncomputable def primeGridOrbit (p q : ℕ) (t : ℝ) : PathIndex p ⊕ PathIndex q → Circle :=
  Sum.elim (phaseOrbit p t) (phaseOrbit q t)

theorem closure_positive_primeGridOrbit {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    closure (primeGridOrbit p q '' Ioi 0) =
      {z | (∏ i : PathIndex p, z (Sum.inl i)) = ∏ j : PathIndex q, z (Sum.inr j)} := by
  let γ := Sum.elim (frequency p) (frequency q)
  have hOrbit : primeGridOrbit p q = (fun (t : ℝ) j => Circle.exp (γ j * t)) := by
    funext t j
    cases j <;> rfl
  have hclosure := closure_real_phase_orbit γ
  rw [hOrbit, (hclosure.2 0).2, hclosure.1]
  ext z
  change (∀ c : PathIndex p ⊕ PathIndex q → ℤ, (∑ j, (c j : ℝ) * γ j) = 0 →
    (∏ j, z j ^ c j) = 1) ↔
      (∏ i : PathIndex p, z (Sum.inl i)) = ∏ j : PathIndex q, z (Sum.inr j)
  have hrelation (c : PathIndex p ⊕ PathIndex q → ℤ) :
      (∑ j, (c j : ℝ) * γ j) = 0 ↔
        ∃ a : ℤ, (∀ i, c (Sum.inl i) = a) ∧ ∀ j, c (Sum.inr j) = -a := by
    rw [Fintype.sum_sum_type]
    exact prime_mixed_frequency_relation hp hq hop hoq hne
      (fun i => c (Sum.inl i)) (fun j => c (Sum.inr j))
  constructor
  · intro h
    let c : PathIndex p ⊕ PathIndex q → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
    have hc := h c ((hrelation c).2 ⟨1, fun _ => rfl, fun _ => rfl⟩)
    rw [Fintype.prod_sum_type] at hc
    change (∏ i : PathIndex p, z (Sum.inl i) ^ (1 : ℤ)) *
      (∏ j : PathIndex q, z (Sum.inr j) ^ (-1 : ℤ)) = 1 at hc
    rw [Finset.prod_zpow, Finset.prod_zpow, zpow_one, zpow_neg_one,
      ← div_eq_mul_inv] at hc
    exact div_eq_one.mp hc
  · intro hz c hc
    obtain ⟨a, hl, hr⟩ := (hrelation c).1 hc
    rw [Fintype.prod_sum_type]
    simp_rw [hl, hr]
    rw [Finset.prod_zpow, Finset.prod_zpow, hz, zpow_neg, mul_inv_cancel]

end

end D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations
