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

/-- The labels of the positive adjacency eigenvalues of the path with `q - 1` vertices
when `q` is even. -/
public abbrev PositiveIndex (q : ℕ) := ↥(Finset.Icc 1 (q / 2 - 1))

/-- The positive half of the adjacency spectrum of the path at even denominator `q`. -/
@[expose] public noncomputable def positiveFrequency (q : ℕ) (i : PositiveIndex q) : ℝ :=
  2 * Real.cos (Real.pi * i.val / q)

private theorem positiveFrequency_eq_root_sub {q : ℕ} (hq : 0 < q)
    (i : PositiveIndex q) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / ((2 * q : ℕ) : ℂ))
    (positiveFrequency q i : ℂ) = ζ ^ i.val - ζ ^ (q - i.val) := by
  intro ζ
  have hi := Finset.mem_Icc.mp i.property
  let j : PathIndex (2 * q) := ⟨i.val, Finset.mem_Icc.mpr ⟨hi.1, by omega⟩⟩
  have hpair := root_pair_eq_frequency (by omega : 2 * q ≠ 0) j
  change ζ ^ i.val + ζ ^ (2 * q - i.val) = (frequency (2 * q) j : ℂ) at hpair
  have hfreq : frequency (2 * q) j = positiveFrequency q i := by
    unfold frequency positiveFrequency
    push_cast [j]
    congr 2
    ring
  have hζ : IsPrimitiveRoot ζ (2 * q) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hhalf : ζ ^ q = -1 :=
    (hζ.pow (by omega) (by omega : 2 * q = q * 2)).eq_neg_one_of_two_right
  rw [hfreq, show 2 * q - i.val = q + (q - i.val) by omega, pow_add, hhalf,
    neg_one_mul, ← sub_eq_add_neg] at hpair
  exact hpair.symm

/-- The positive path frequencies, together with the constant `1`, are linearly
independent over the cyclotomic field of any odd conductor. -/
public theorem one_and_positive_frequencies_independent {a b : ℕ} (hb : Odd b) :
    LinearIndependent (cyclotomicSubfield b)
      (fun i : Option (PositiveIndex (2 ^ a)) =>
        i.elim (1 : ℂ) (fun r => (positiveFrequency (2 ^ a) r : ℂ))) := by
  classical
  let q := 2 ^ a
  let L := cyclotomicSubfield b
  have hq : 0 < q := by dsimp [q]; positivity
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((2 * q : ℕ) : ℂ))
  have hcop : (2 ^ (a + 1)).Coprime b := hb.coprime_two_left.pow_left _
  have hζ : IsPrimitiveRoot ζ (2 ^ (a + 1)) := by
    rw [pow_succ', ← show q = 2 ^ a from rfl]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  have hpow := root_powers_independent hb.pos hcop hζ
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_option] at hc
  change c none • (1 : ℂ) +
    ∑ i : PositiveIndex q, c (some i) • (positiveFrequency q i : ℂ) = 0 at hc
  simp_rw [positiveFrequency_eq_root_sub hq] at hc
  have bounds (i : PositiveIndex q) : 1 ≤ i.val ∧ i.val ≤ q / 2 - 1 :=
    Finset.mem_Icc.mp i.property
  let zero : Fin q := ⟨0, hq⟩
  let low (i : PositiveIndex q) : Fin q := ⟨i.val, by have := bounds i; omega⟩
  let high (i : PositiveIndex q) : Fin q := ⟨q - i.val, by have := bounds i; omega⟩
  have hlow (i : PositiveIndex q) : low i ≠ zero := by
    have := bounds i
    intro h
    have := congrArg Fin.val h
    change i.val = 0 at this
    omega
  have hhigh (i : PositiveIndex q) : high i ≠ zero := by
    have := bounds i
    intro h
    have := congrArg Fin.val h
    change q - i.val = 0 at this
    omega
  have hdisj (i j : PositiveIndex q) : low i ≠ high j := by
    have := bounds i
    have := bounds j
    intro h
    have := congrArg Fin.val h
    change i.val = q - j.val at this
    omega
  have hinj : Function.Injective low := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  let coeff (j : Fin q) : L :=
    (if j = zero then c none else 0) +
      ∑ i : PositiveIndex q,
        ((if j = low i then c (some i) else 0) - (if j = high i then c (some i) else 0))
  have heval : ∑ j : Fin q, coeff j • ζ ^ j.val = 0 := by
    simp only [coeff, add_smul, Finset.sum_smul, sub_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_sub_distrib]
    simpa only [smul_sub, Finset.sum_sub_distrib, zero, low, high, pow_zero] using hc
  have hz := Fintype.linearIndependent_iff.mp hpow coeff heval
  intro i
  cases i with
  | none =>
    simpa [coeff, hlow, hhigh, Ne.symm] using hz zero
  | some i =>
    simpa [coeff, hlow, hdisj, hinj.eq_iff] using hz (low i)

private noncomputable def rightFrequency (b : ℕ) (hb : b ≠ 0) (j : PathIndex b) :
    cyclotomicSubfield b :=
  ⟨(frequency b j : ℂ), by
    let η := Complex.exp (2 * Real.pi * Complex.I / b)
    have hη : η ∈ cyclotomicSubfield b := mem_adjoin_simple_self ℚ η
    rw [← root_pair_eq_frequency hb j]
    exact add_mem (pow_mem hη _) (pow_mem hη _)⟩

/-- An integer relation between the left positive frequencies and the right even modes
has zero left coefficients and a vanishing right sum. -/
public theorem mixed_integer_relation_iff {a b : ℕ} (hb : Odd b)
    (c : PositiveIndex (2 ^ a) → ℤ) (d : PathIndex b → ℤ) :
    (∑ i, (c i : ℝ) * positiveFrequency (2 ^ a) i) + (∑ j, (d j : ℝ) * frequency b j) = 0 ↔
      (∀ i, c i = 0) ∧ (∑ j, (d j : ℝ) * frequency b j) = 0 := by
  let L := cyclotomicSubfield b
  let rhs : L := ∑ j, (d j : L) * rightFrequency b hb.pos.ne' j
  have hrhs : (rhs : ℂ) = ((∑ j, (d j : ℝ) * frequency b j : ℝ) : ℂ) := by
    change algebraMap L ℂ rhs = _
    simp only [rhs, map_sum, map_mul, map_intCast, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    rfl
  constructor
  · intro hz
    let coeff : Option (PositiveIndex (2 ^ a)) → L := fun i =>
      i.elim rhs (fun r => (c r : L))
    have hsum : (∑ i, coeff i • i.elim (1 : ℂ)
        (fun r => (positiveFrequency (2 ^ a) r : ℂ))) = 0 := by
      rw [Fintype.sum_option]
      simp only [coeff, Option.elim, Algebra.smul_def, mul_one, map_intCast]
      change (rhs : ℂ) + (∑ i, (c i : ℂ) * ↑(positiveFrequency (2 ^ a) i)) = 0
      rw [hrhs, add_comm, ← Complex.ofReal_zero]
      push_cast at hz ⊢
      exact_mod_cast hz
    have hcoeff := Fintype.linearIndependent_iff.mp
      (one_and_positive_frequencies_independent (a := a) hb) coeff hsum
    refine ⟨fun i => Int.cast_eq_zero.mp (hcoeff (some i)), ?_⟩
    have hzero : rhs = 0 := hcoeff none
    exact Complex.ofReal_eq_zero.mp (hrhs.symm.trans (congrArg Subtype.val hzero))
  · rintro ⟨hc, hd⟩
    simpa only [hc, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] using hd

end D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
