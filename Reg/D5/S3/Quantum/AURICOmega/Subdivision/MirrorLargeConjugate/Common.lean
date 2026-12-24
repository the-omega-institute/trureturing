import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Common
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Instances shared by the audits of the large conjugate module: the multiplier `2 - √2` with
its real conjugate `2 + √2`, of norm at least `3` and at least twice the multiplier, the orbit
of `28/13`, which reaches `2` in five steps, and the readout of the conjugate `σ lam`. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (inclC inclC_gen)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial
open scoped Real

/-! ### The multiplier `2 - √2` and its conjugate -/

/-- The minimal polynomial `X ^ 2 - 4 X + 2` of `2 - √2` and `2 + √2`. -/
def polyS : ℚ[X] := X ^ 2 - C 4 * X + C 2

theorem polyS_monic : polyS.Monic := by
  unfold polyS; monicity!

theorem polyS_natDegree : polyS.natDegree = 2 := by
  unfold polyS; compute_degree!

theorem polyS_irreducible : Irreducible polyS := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [polyS_natDegree]; decide) ?_
  intro x hx
  have hx' : x ^ 2 - 4 * x + 2 = 0 := by simpa [polyS] using hx
  exact ((irrational_sqrt_ratCast_iff (q := 2)).mp (by exact_mod_cast irrational_sqrt_two)).1
    ⟨x - 2, by linear_combination -hx'⟩

theorem aeval_polyS : aeval (2 - √2 : ℝ) polyS = 0 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [polyS, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    eq_ratCast, Rat.cast_ofNat]
  linear_combination h2

theorem isIntegral_lamS : IsIntegral ℚ (2 - √2 : ℝ) :=
  ⟨polyS, polyS_monic, by rw [← aeval_def]; exact aeval_polyS⟩

theorem minpoly_lamS : minpoly ℚ (2 - √2 : ℝ) = polyS :=
  (minpoly.eq_of_irreducible_of_monic polyS_irreducible aeval_polyS polyS_monic).symm

theorem conj_mem_aroots : (((2 + √2 : ℝ)) : ℂ) ∈ (minpoly ℚ (2 - √2 : ℝ)).aroots ℂ := by
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero isIntegral_lamS, ?_⟩
  rw [minpoly_lamS]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : ((2 + √2) ^ 2 - 4 * (2 + √2) + 2 : ℝ) = 0 := by linear_combination h2
  simp only [polyS, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    eq_ratCast, Rat.cast_ofNat]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  linear_combination hc

/-- The embedding of `ℚ⟮2 - √2⟯` that sends `2 - √2` to `2 + √2`. -/
def conjS : ℚ⟮(2 - √2 : ℝ)⟯ →+* ℂ :=
  ((algHomAdjoinIntegralEquiv ℚ (K := ℂ) isIntegral_lamS).symm
    ⟨((2 + √2 : ℝ) : ℂ), conj_mem_aroots⟩).toRingHom

theorem conjS_gen : conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) = ((2 + √2 : ℝ) : ℂ) :=
  algHomAdjoinIntegralEquiv_symm_apply_gen ℚ isIntegral_lamS _

theorem sqrt_two_bounds : (1.41 : ℝ) < √2 ∧ √2 < 1.42 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem conjS_im : (conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))).im = 0 := by
  rw [conjS_gen, Complex.ofReal_im]

theorem three_le_norm_conjS : 3 ≤ ‖conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))‖ := by
  rw [conjS_gen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [sqrt_two_bounds.1]

theorem two_mul_le_norm_conjS :
    2 * (2 - √2 : ℝ) ≤ ‖conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))‖ := by
  rw [conjS_gen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [sqrt_two_bounds.1]

/-! ### The orbit of `28/13` -/

/-- The multiple `(2/13) (2 - √2)` reaches `2` in four steps. -/
theorem orbit_mul : (mirrorStep (2 - √2))^[4] ((2 - √2) * ((2/13 : ℚ) : ℝ)) = 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := sqrt_two_bounds
  have c2 : ¬ (2 : ℝ) < (2 - √2) * ((2/13 : ℚ) : ℝ) := by push_cast; nlinarith
  have c3 : (2 : ℝ) < 12 + 13 / 2 * √2 := by nlinarith
  have c4 : (2 : ℝ) < 7 + 3 * √2 := by nlinarith
  have c5 : (2 : ℝ) < 4 + √2 := by nlinarith
  have e2 : mirrorStep (2 - √2) ((2 - √2) * ((2/13 : ℚ) : ℝ)) = 12 + 13 / 2 * √2 := by
    simp only [mirrorStep, c2, ↓reduceIte]
    have : (2 - √2) ≠ 0 := by nlinarith
    push_cast
    field_simp; nlinarith
  have e3 : mirrorStep (2 - √2) (12 + 13 / 2 * √2) = 7 + 3 * √2 := by
    simp only [mirrorStep, c3, ↓reduceIte]; nlinarith
  have e4 : mirrorStep (2 - √2) (7 + 3 * √2) = 4 + √2 := by
    simp only [mirrorStep, c4, ↓reduceIte]; nlinarith
  have e5 : mirrorStep (2 - √2) (4 + √2) = 2 := by
    simp only [mirrorStep, c5, ↓reduceIte]; nlinarith
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [e2, e3, e4, e5]

/-- The rational start `28/13` reaches `2` in five steps. -/
theorem orbit_start : (mirrorStep (2 - √2))^[5] ((28/13 : ℚ) : ℝ) = 2 := by
  have c1 : (2 : ℝ) < ((28/13 : ℚ) : ℝ) := by norm_num
  have e1 : mirrorStep (2 - √2) ((28/13 : ℚ) : ℝ) = (2 - √2) * ((2/13 : ℚ) : ℝ) := by
    simp only [mirrorStep, c1, ↓reduceIte]; push_cast; ring
  rw [Function.iterate_succ_apply, e1, orbit_mul]

/-- `28/13` is not on the trivial list. -/
theorem rhs_start :
    ¬ ((28/13 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((28/13 : ℚ) - 1) = 28/13 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : ((10 * (-2 : ℤ) ^ k : ℤ) : ℚ) = 9 := by push_cast; linarith
    have h2 : 10 * (-2 : ℤ) ^ k = 9 := by exact_mod_cast h1
    omega

/-! ### The readout of the conjugate -/

/-- Parameter: the multiplier. State: the embedding. Observation: the conjugate `σ lam`. -/
abbrev conjFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun lam => ℚ⟮lam⟯ →+* ℂ) (fun _ => ℂ)

/-- The image of the multiplier under the embedding. -/
def conjActual : Realization conjFamily :=
  realize conjFamily (fun _ lam σ => σ (AdjoinSimple.gen ℚ lam)) (fun e => nomatch e)

/-- The constant non-real value `I`. -/
def conjRejected : Realization conjFamily :=
  realize conjFamily (fun _ _ _ => Complex.I) (fun e => nomatch e)

/-- The inclusion and the conjugate embedding of `ℚ⟮2 - √2⟯` send `2 - √2` to different
values. -/
theorem conjDependence : ObservationalDependence conjFamily conjActual := by
  intro _
  refine ⟨2 - √2, inclC (2 - √2), conjS, ?_⟩
  change inclC (2 - √2) (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) ≠
    conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))
  rw [inclC_gen, conjS_gen]
  intro he
  have := Complex.ofReal_injective he
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  linarith

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
