/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots]
   utility: none
   digest: Separation of power-of-two path frequencies from odd prime-square path frequencies. -/

module

public import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Cyclotomic separation for the spectra of two path factors. -/

open Polynomial IntermediateField
open scoped BigOperators

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation

open PrimePowerRelations (PathIndex frequency root_pair_eq_frequency)

/-- The complex cyclotomic field of conductor `b`. -/
@[expose] public noncomputable def cyclotomicSubfield (b : ℕ) : IntermediateField ℚ ℂ :=
  ℚ⟮Complex.exp (2 * Real.pi * Complex.I / b)⟯

private theorem minpoly_natDegree_of_coprime {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hcop : m.Coprime b) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (minpoly (cyclotomicSubfield b) ζ).natDegree = m.totient := by
  let η := Complex.exp (2 * Real.pi * Complex.I / b)
  let L := cyclotomicSubfield b
  let E := L⟮ζ⟯
  have hη : IsPrimitiveRoot η b := Complex.isPrimitiveRoot_exp b hb.ne'
  have hηint : IsIntegral ℚ η := (hη.isIntegral hb).tower_top
  have hζint : IsIntegral ℚ ζ := (hζ.isIntegral hm).tower_top
  have hζL : IsIntegral L ζ := hζint.tower_top
  let _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hηint
  let _ : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional hζL
  let _ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ L E
  have hL : Module.finrank ℚ L = b.totient := by
    change Module.finrank ℚ ℚ⟮η⟯ = _
    rw [IntermediateField.adjoin.finrank hηint, ← cyclotomic_eq_minpoly_rat hη hb,
      natDegree_cyclotomic]
  have hE : Module.finrank L E = (minpoly L ζ).natDegree :=
    IntermediateField.adjoin.finrank hζL
  let ζE : E := AdjoinSimple.gen L ζ
  let ηE : E := algebraMap L E (AdjoinSimple.gen ℚ η : L)
  have hζE : IsPrimitiveRoot ζE m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hηE : IsPrimitiveRoot ηE b := IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
  have hlcm : 0 < m.lcm b := by rw [hcop.lcm_eq_mul]; exact Nat.mul_pos hm hb
  have hlower := hζE.lcm_totient_le_finrank (K := ℚ) hηE (cyclotomic.irreducible_rat hlcm)
  rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, ← Module.finrank_mul_finrank ℚ L E, hL, hE,
    mul_comm m.totient b.totient] at hlower
  have hdvd := minpoly.dvd_map_of_isScalarTower ℚ L ζ
  rw [← cyclotomic_eq_minpoly_rat hζ hm, map_cyclotomic] at hdvd
  have hupper := (minpoly.monic hζL).natDegree_le_of_dvd (cyclotomic.monic m L).ne_zero hdvd
  rw [natDegree_cyclotomic] at hupper
  exact hupper.antisymm (Nat.le_of_mul_le_mul_left hlower (Nat.totient_pos.mpr hb))

private theorem root_powers_independent {a b : ℕ} (hb : 0 < b)
    (hcop : (2 ^ (a + 1)).Coprime b) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 ^ (a + 1))) :
    LinearIndependent (cyclotomicSubfield b) (fun j : Fin (2 ^ a) => ζ ^ j.val) := by
  have hdeg := minpoly_natDegree_of_coprime (by positivity) hb hcop hζ
  rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 by decide, mul_one] at hdeg
  let e := finCongr hdeg.symm
  simpa only [Function.comp_def, e, finCongr_apply, Fin.val_cast] using
    (linearIndependent_pow (K := cyclotomicSubfield b) ζ).comp e e.injective

end D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
