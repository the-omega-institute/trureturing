/- GID: D5/S3/Arith/CyclotomicFields/GoldenUnitTopBlock
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenUnitTopBlock
   mirror-E: none(waiver:wild-golden-unit-top-rotation)
   anchors: []
   utility: none
   digest: Saturated actual unit norms are detected by the reflection-odd top rotation block. -/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Coprime.Lemmas

open scoped BigOperators
open Finset Polynomial

namespace GoldenUnitTopBlock

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem polyTrace :
    (∑ i ∈ range p, (X : K[X]) ^ i) = (X - 1) ^ (p - 1) := by
  have hmul := geom_sum_mul (X : K[X]) p
  have hpp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hpow : (X - 1 : K[X]) ^ (p - 1) * (X - 1) =
      X ^ p - 1 := by
    rw [← pow_succ, hpp, sub_pow_char (p := p), one_pow]
  exact mul_right_cancel₀ (show (X - 1 : K[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1 : K)) (hmul.trans hpow.symm)

private theorem traceEnd {V : Type*}
    [AddCommGroup V] [Module K V] (S : Module.End K V) :
    (∑ i ∈ range p, S ^ i) = (S - 1) ^ (p-1) := by
  have h := congrArg (Polynomial.aeval S) (polyTrace (K := K) (p := p))
  simpa only [map_sum, map_pow, Polynomial.aeval_X, map_sub, map_one] using h

private theorem exactNorm {U : Type*}
    [AddCommGroup U] (N : U →+ ℤ) (e : U) (he : N e = p) :
    (∃ x : U, N x = 1) ↔ ∃ x : U, (N x : K) ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by simp [hx]⟩
  · rintro ⟨x, hx⟩
    have hnd : ¬ (p : ℤ) ∣ N x := fun h =>
      hx ((CharP.intCast_eq_zero_iff K p _).mpr h)
    have hcp : p.Coprime (N x).natAbs :=
      (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h => hnd (Int.natCast_dvd.mpr h))
    have hbez : IsCoprime (p : ℤ) (N x) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hcp
    obtain ⟨a,b,hab⟩ := hbez
    refine ⟨a • e + b • x, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, he, zsmul_eq_mul, zsmul_eq_mul]
    exact hab

private theorem topRange {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module K V]
    (red : U →+ V) (hsurj : Function.Surjective red) (N : U →+ ℤ) (e : U)
    (he : N e = p) (hprim : red e ≠ 0) (S : Module.End K V)
    (htrace : ∀ x : U, (∑ i ∈ range p, S ^ i) (red x) = (N x : K) • red e)
    (F : Module.End K V) (hodd : F (red e) = -red e) :
    let T := (S - 1) ^ (p-1)
    ((∃ x : U, N x = 1) ↔ T ≠ 0) ∧
      (T ≠ 0 → T.range = K ∙ (red e)) ∧
      (∀ y : V, F (T y) = -T y) := by
  let T := (S - 1) ^ (p-1)
  change ((∃ x : U, N x = 1) ↔ T ≠ 0) ∧
    (T ≠ 0 → T.range = K ∙ red e) ∧ (∀ y : V, F (T y) = -T y)
  have ht (x : U) : T (red x) = (N x : K) • red e := by
    change ((S - 1) ^ (p-1)) (red x) = (N x : K) • red e
    rw [← traceEnd (p := p) S]
    exact htrace x
  have iffNorm : (∃ x : U, N x = 1) ↔ T ≠ 0 := by
    rw [exactNorm (K := K) N e he]
    constructor
    · rintro ⟨x, hx⟩ hz
      have h := ht x
      rw [hz, LinearMap.zero_apply] at h
      exact (smul_eq_zero.mp h.symm).elim hx hprim
    · intro hn
      by_contra! hh
      apply hn
      ext v
      obtain ⟨x, rfl⟩ := hsurj v
      rw [ht, hh, zero_smul, LinearMap.zero_apply]
  refine ⟨iffNorm, ?_, ?_⟩
  · intro hn
    apply le_antisymm
    · rintro y ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := hsurj v
      exact Submodule.mem_span_singleton.mpr ⟨(N x : K), (ht x).symm⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      obtain ⟨x, hx⟩ := iffNorm.mpr hn
      exact ⟨red x, by simp [ht, hx]⟩
  · intro y
    obtain ⟨x,rfl⟩ := hsurj y
    rw [ht, map_smul, hodd, smul_neg]

private theorem primitiveReduction {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] (p : ℕ) [Fact p.Prime]
    (red : U →+ V) (rot : U →+ U) (e : U)
    (hred : ∀ x : U, red x = 0 → ∃ y : U, x = (p : ℤ) • y)
    (htf : ∀ x : U, (p : ℤ) • x = 0 → x = 0)
    (hfix : rot e = e) (hline : ∀ x : U, rot x = x → ∃ a : ℤ, x = a • e)
    (hinj : Function.Injective fun a : ℤ => a • e) :
    red e ≠ 0 := by
  intro he
  obtain ⟨y, hy⟩ := hred e he
  have hr : (p : ℤ) • (rot y - y) = 0 := by
    rw [smul_sub, ← map_zsmul, ← hy, hfix, sub_self]
  obtain ⟨a, ha⟩ := hline y (sub_eq_zero.mp (htf _ hr))
  have hh : (1 : ℤ) = (p : ℤ) * a := by
    apply hinj
    change (1 : ℤ) • e = ((p : ℤ) * a) • e
    rw [one_zsmul, ← smul_smul, ← ha, ← hy]
  have hd : (p : ℤ) ∣ 1 := ⟨a,hh⟩
  have hd' : p ∣ 1 := by exact_mod_cast hd
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hd')

/-- The top mod-p rotation block of a saturated integral unit lattice detects an actual
unit of relative norm one golden generator, and its range is the odd golden line. -/
theorem golden_unit_norm_iff_top_rotation {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module K V]
    (red : U →+ V) (hsurj : Function.Surjective red) (N : U →+ ℤ) (e : U)
    (rot : U →+ U) (S F : Module.End K V)
    (hred : ∀ x : U, red x = 0 → ∃ y : U, x = (p : ℤ) • y)
    (htf : ∀ x : U, (p : ℤ) • x = 0 → x = 0)
    (hfix : rot e = e) (hline : ∀ x : U, rot x = x → ∃ a : ℤ, x = a • e)
    (hinj : Function.Injective fun a : ℤ => a • e)
    (he : N e = p) (hodd : F (red e) = -red e)
    (hrot : ∀ x : U, red (rot x) = S (red x))
    (horbit : ∀ x : U, (∑ i ∈ range p, rot^[i] x) = N x • e) :
    let T := (S - 1) ^ (p-1)
    ((∃ x : U, N x = 1) ↔ T ≠ 0) ∧
      (T ≠ 0 → T.range = K ∙ (red e)) ∧
      (∀ y : V, F (T y) = -T y) := by
  apply topRange red hsurj N e he (primitiveReduction p red rot e hred htf hfix hline hinj) S ?_ F hodd
  have hiter (i : ℕ) (x : U) : (S ^ i) (red x) = red (rot^[i] x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply', hrot]
  intro x
  rw [LinearMap.sum_apply]
  simp_rw [hiter]
  rw [← map_sum, horbit, map_zsmul, ← Int.cast_smul_eq_zsmul K]

end GoldenUnitTopBlock

#print axioms GoldenUnitTopBlock.golden_unit_norm_iff_top_rotation
