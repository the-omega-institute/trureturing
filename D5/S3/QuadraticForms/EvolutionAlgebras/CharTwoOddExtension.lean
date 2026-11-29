/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Perfect evolution products from extensions of odd degree d > 1 in characteristic two. -/

import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Algebra.CharP.Algebra
import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction

import OmegaBuild.Commands

/-! Perfect evolution algebras on trace kernels of odd-degree extensions with degree greater
than one in characteristic two. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open Module
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
  (IsEvolutionAlgebra)
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (square)

namespace D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP K 2]

private theorem trace_sq [FiniteDimensional K L] [Algebra.IsSeparable K L] (x : L) :
    Algebra.trace K L (x ^ 2) = (Algebra.trace K L x) ^ 2 := by
  classical
  let E := AlgebraicClosure L
  let : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  apply (algebraMap K E).injective
  rw [trace_eq_sum_embeddings E (x := x ^ 2), map_pow,
    trace_eq_sum_embeddings E (x := x), sum_pow_char]
  simp only [map_pow]

/-- In characteristic two, an extension of odd degree `d > 1` has a perfect evolution product
on its trace kernel of dimension `d - 1`. The product square agrees with the field square,
and zero is the only vector whose square is any given base-field scalar multiple of itself. -/
theorem exists_perfect_evolution_algebra (hodd : Odd (finrank K L)) (hdegree : 1 < finrank K L) :
    let V := (Algebra.trace K L).ker
    finrank K V = finrank K L - 1 ∧ 0 < finrank K V ∧
      ∃ μ : V →ₗ[K] V →ₗ[K] V,
        IsEvolutionAlgebra μ ∧ square μ = ⊤ ∧
          (∀ x : V, (μ x x : L) = (x : L) ^ 2) ∧
          ∀ (a : K) (x : V), μ x x = a • x ↔ x = 0 := by
  classical
  let : FiniteDimensional K L := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hdegree)
  let : ExpChar K 2 := (expChar_prime_iff (R := K) Nat.prime_two).2 inferInstance
  let : Algebra.IsSeparable K L := by
    apply (isSeparable_iff_finInsepDegree_eq_one K L).2
    have hdvd : Field.finInsepDegree K L ∣ finrank K L :=
      Module.finrank_dvd_finrank_left K (separableClosure K L) L
    obtain ⟨n, hn⟩ := finInsepDegree_eq_pow K L 2
    cases n with
    | zero => simpa only [pow_zero] using hn
    | succ n =>
        have htwo : 2 ∣ finrank K L :=
          (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans (hn ▸ hdvd)
        exact (Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr htwo)).elim
  let V := (Algebra.trace K L).ker
  change finrank K V = finrank K L - 1 ∧ 0 < finrank K V ∧ _
  have htrace_one : Algebra.trace K L 1 = 1 := by
    rw [← map_one (algebraMap K L), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      CharP.cast_eq_mod K 2, Nat.odd_iff.mp hodd, Nat.cast_one]
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero (Algebra.trace_ne_zero K L)
  change finrank K V + 1 = finrank K L at hdim
  refine ⟨by omega, by omega, ?_⟩

  let : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let b := Module.finBasis K V
  let q (i : Fin (finrank K V)) : V :=
    ⟨(b i : L) ^ 2, by
      change Algebra.trace K L ((b i : L) ^ 2) = 0
      rw [trace_sq, (b i).property, zero_pow (by decide)]⟩
  let μ : V →ₗ[K] V →ₗ[K] V :=
    ∑ i, (b.coord i).smulRight ((b.coord i).smulRight (q i))
  have hprod (x y : V) :
      μ x y = ∑ i, (b.repr x i * b.repr y i) • q i := by
    simp only [μ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      Basis.coord_apply, smul_smul]

  have hdiag (x : V) : (μ x x : L) = (x : L) ^ 2 := by
    have hx := congrArg V.subtype (b.sum_repr x)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hx
    calc
      (μ x x : L) = ∑ i, (b.repr x i * b.repr x i) • (b i : L) ^ 2 := by
        change V.subtype (μ x x) = _
        rw [hprod, map_sum]
        simp only [map_smul, Submodule.subtype_apply, q]
      _ = (∑ i, b.repr x i • (b i : L)) ^ 2 := by
        rw [sum_pow_char]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Algebra.smul_def, map_mul, mul_pow]
        rw [pow_two (algebraMap K L (b.repr x i))]
      _ = (x : L) ^ 2 := congrArg (· ^ 2) hx

  refine ⟨μ, ⟨?_, ⟨Fin (finrank K V), b, ?_⟩⟩, ?_, hdiag, ?_⟩
  · intro x y
    simp only [hprod, mul_comm (b.repr x _)]
  · intro i j hij
    rw [hprod]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i = k
    · subst k
      simp [Ne.symm hij]
    · simp [hik]
  · have hb : LinearIndependent K (V.subtype ∘ b) :=
      b.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot_of_injective V.subtype_injective)
    have hq : LinearIndependent K q := by
      apply LinearIndependent.of_comp (f := V.subtype)
      change LinearIndependent K (fun i => (b i : L) ^ 2)
      simpa only [pow_one, Function.comp_apply, Submodule.subtype_apply] using
        hb.map_pow_expChar_pow_of_isSeparable 2 1
    have hspan : Submodule.span K (Set.range q) = ⊤ :=
      hq.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨b i, b i, Subtype.ext (hdiag (b i))⟩
  · intro a x
    constructor
    · intro hx
      have hx' := congrArg V.subtype hx
      change (μ x x : L) = a • (x : L) at hx'
      rw [hdiag, pow_two, Algebra.smul_def] at hx'
      rcases eq_or_ne (x : L) 0 with hz | hz
      · exact Subtype.ext hz
      · have hscalar := mul_right_cancel₀ hz hx'
        have ht : Algebra.trace K L (x : L) = 0 := x.property
        rw [hscalar, Algebra.algebraMap_eq_smul_one, map_smul, htrace_one, smul_eq_mul,
          mul_one] at ht
        exact (hz (by rw [hscalar, ht, map_zero])).elim
    · rintro rfl
      simp

end D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension
