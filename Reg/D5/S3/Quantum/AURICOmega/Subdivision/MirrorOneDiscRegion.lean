import D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audits of the one-disc region module. The tail registration reads `‖τ‖` in the
condition `‖τ‖ < 1`; the two norm registrations read the cubic `|ρ| ^ 3 + 2 ρ ^ 2`, respectively
`ρ ^ 3 + 2 ρ ^ 2`; the left half-plane registration reads the conjugate `σ lam` in the cubic
bound; the nesting registration reads the weights `μ` in their nonnegativity; the small disc
registration reads `‖τ‖` in `‖τ‖ ^ 2 ≤ -Re τ`; the half-plane `Re y ≤ -1` registration reads the
conjugate `σ lam` in that bound. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (conjFamily conjActual conjDependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial
open scoped Real

/-! ### Shared instances -/

/-- The multiplier `(21/25) i` violates the one-disc condition. -/
private theorem not_oneDisc_mul_I : ¬ OneDisc (((21/25 : ℝ) : ℂ) * Complex.I) := by
  rw [oneDisc_mul_I_iff]
  norm_num [abs_of_pos]

private theorem norm_mul_I : ‖((21/25 : ℝ) : ℂ) * Complex.I‖ = 21/25 := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  norm_num [abs_of_pos]

/-- No parameter. State: a multiplier. Observation: its norm. -/
abbrev normFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The norm `‖τ‖`. -/
def normActual : Realization normFamily :=
  realize normFamily (fun _ _ τ => ‖τ‖) (fun e => nomatch e)

/-- The constant `0`. -/
private def normRejected : Realization normFamily :=
  realize normFamily (fun _ _ _ => 0) (fun e => nomatch e)

private theorem normDependence : ObservationalDependence normFamily normActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  norm_num

/-- No parameter. State: a real number `ρ`. Observation: a real number. -/
abbrev realFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

/-! ### The golden multiplier and its conjugate `(1 - √5) / 2` -/

private def polyG : ℚ[X] := X ^ 2 - X - C 1

private theorem polyG_monic : polyG.Monic := by
  unfold polyG; monicity!

private theorem polyG_natDegree : polyG.natDegree = 2 := by
  unfold polyG; compute_degree!

private theorem polyG_irreducible : Irreducible polyG := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [polyG_natDegree]; decide) ?_
  intro x hx
  have hx' : x ^ 2 - x - 1 = 0 := by simpa [polyG] using hx
  exact ((irrational_sqrt_ratCast_iff (q := 5)).mp
    (by exact_mod_cast Nat.prime_five.irrational_sqrt)).1
    ⟨2 * x - 1, by linear_combination (-4) * hx'⟩

private theorem aeval_polyG : aeval ((1 + √5) / 2 : ℝ) polyG = 0 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [polyG, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_one]
  linear_combination h5 / 4

private theorem isIntegral_golden : IsIntegral ℚ ((1 + √5) / 2 : ℝ) :=
  ⟨polyG, polyG_monic, by rw [← aeval_def]; exact aeval_polyG⟩

private theorem golden_conj_mem_aroots :
    (((1 - √5) / 2 : ℝ) : ℂ) ∈ (minpoly ℚ ((1 + √5) / 2 : ℝ)).aroots ℂ := by
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero isIntegral_golden, ?_⟩
  rw [(minpoly.eq_of_irreducible_of_monic polyG_irreducible aeval_polyG polyG_monic).symm]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : (((1 - √5) / 2) ^ 2 - (1 - √5) / 2 - 1 : ℝ) = 0 := by linear_combination h5 / 4
  simp only [polyG, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_one]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  linear_combination hc

/-- The embedding of `ℚ⟮(1 + √5) / 2⟯` that sends the generator to `(1 - √5) / 2`. -/
private def conjG : ℚ⟮((1 + √5) / 2 : ℝ)⟯ →+* ℂ :=
  ((algHomAdjoinIntegralEquiv ℚ (K := ℂ) isIntegral_golden).symm
    ⟨(((1 - √5) / 2 : ℝ) : ℂ), golden_conj_mem_aroots⟩).toRingHom

private theorem conjG_gen :
    conjG (AdjoinSimple.gen ℚ ((1 + √5) / 2 : ℝ)) = (((1 - √5) / 2 : ℝ) : ℂ) :=
  algHomAdjoinIntegralEquiv_symm_apply_gen ℚ isIntegral_golden _

/-- The golden multiplier sends `4` to `1 + √5` and then to `2`. -/
private theorem golden_orbit :
    (mirrorStep ((1 + √5) / 2))^[2] ((4 : ℚ) : ℝ) = 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have c1 : (2 : ℝ) < ((4 : ℚ) : ℝ) := by norm_num
  have c2 : (2 : ℝ) < 1 + √5 := by linarith
  have e1 : mirrorStep ((1 + √5) / 2) ((4 : ℚ) : ℝ) = 1 + √5 := by
    simp only [mirrorStep, c1, ↓reduceIte]; push_cast; ring
  have e2 : mirrorStep ((1 + √5) / 2) (1 + √5) = 2 := by
    simp only [mirrorStep, c2, ↓reduceIte]; nlinarith
  rw [Function.iterate_succ_apply, e1, Function.iterate_one, e2]

/-- `4` is not on the trivial list. -/
private theorem rhs_four :
    ¬ ((4 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((4 : ℚ) - 1) = 4 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : ((2 * (-2 : ℤ) ^ k : ℤ) : ℚ) = 1 := by push_cast; linarith
    have h2 : 2 * (-2 : ℤ) ^ k = 1 := by exact_mod_cast h1
    omega

/-! ### The multiplier `1 + √3` and its conjugate `1 - √3` -/

private def polyT : ℚ[X] := X ^ 2 - C 2 * X - C 2

private theorem polyT_monic : polyT.Monic := by
  unfold polyT; monicity!

private theorem polyT_natDegree : polyT.natDegree = 2 := by
  unfold polyT; compute_degree!

private theorem polyT_irreducible : Irreducible polyT := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [polyT_natDegree]; decide) ?_
  intro x hx
  have hx' : x ^ 2 - 2 * x - 2 = 0 := by simpa [polyT] using hx
  exact ((irrational_sqrt_ratCast_iff (q := 3)).mp
    (by exact_mod_cast Nat.prime_three.irrational_sqrt)).1
    ⟨x - 1, by linear_combination -hx'⟩

private theorem aeval_polyT : aeval (1 + √3 : ℝ) polyT = 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [polyT, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat]
  linear_combination h3

private theorem isIntegral_three : IsIntegral ℚ (1 + √3 : ℝ) :=
  ⟨polyT, polyT_monic, by rw [← aeval_def]; exact aeval_polyT⟩

private theorem three_conj_mem_aroots :
    (((1 - √3 : ℝ)) : ℂ) ∈ (minpoly ℚ (1 + √3 : ℝ)).aroots ℂ := by
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero isIntegral_three, ?_⟩
  rw [(minpoly.eq_of_irreducible_of_monic polyT_irreducible aeval_polyT polyT_monic).symm]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : ((1 - √3) ^ 2 - 2 * (1 - √3) - 2 : ℝ) = 0 := by linear_combination h3
  simp only [polyT, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  linear_combination hc

/-- The embedding of `ℚ⟮1 + √3⟯` that sends `1 + √3` to `1 - √3`. -/
private def conjT : ℚ⟮(1 + √3 : ℝ)⟯ →+* ℂ :=
  ((algHomAdjoinIntegralEquiv ℚ (K := ℂ) isIntegral_three).symm
    ⟨((1 - √3 : ℝ) : ℂ), three_conj_mem_aroots⟩).toRingHom

private theorem conjT_gen : conjT (AdjoinSimple.gen ℚ (1 + √3 : ℝ)) = ((1 - √3 : ℝ) : ℂ) :=
  algHomAdjoinIntegralEquiv_symm_apply_gen ℚ isIntegral_three _

/-- The multiplier `1 + √3` sends `3` to `1 + √3` and then to `2`. -/
private theorem three_orbit : (mirrorStep (1 + √3))^[2] ((3 : ℚ) : ℝ) = 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have c1 : (2 : ℝ) < ((3 : ℚ) : ℝ) := by norm_num
  have c2 : (2 : ℝ) < 1 + √3 := by linarith
  have e1 : mirrorStep (1 + √3) ((3 : ℚ) : ℝ) = 1 + √3 := by
    simp only [mirrorStep, c1, ↓reduceIte]; push_cast; ring
  have e2 : mirrorStep (1 + √3) (1 + √3) = 2 := by
    simp only [mirrorStep, c2, ↓reduceIte]; nlinarith
  rw [Function.iterate_succ_apply, e1, Function.iterate_one, e2]

/-- `3` is not on the trivial list. -/
private theorem rhs_three :
    ¬ ((3 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((3 : ℚ) - 1) = 3 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : ((8 * (-2 : ℤ) ^ k : ℤ) : ℚ) = 5 := by push_cast; linarith
    have h2 : 8 * (-2 : ℤ) ^ k = 5 := by exact_mod_cast h1
    omega

/-! ### `exists_tail_iff`: the norm in `‖τ‖ < 1` -/

namespace Tail

abbrev arena : Arena where
  signature := normFamily
  Law R := ∀ (τ : ℂ),
    (∃ K : ℕ, (∀ k : ℕ, 1 ≤ k → k < K → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re) ∧
        ‖τ‖ ^ K * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re) ↔
      R.readout () () τ < 1 ∧ OneDisc τ

/-- The multiplier `2` satisfies the one-disc condition: `h^k(1) = 3 · 2^k - 2`. -/
private theorem oneDisc_two : OneDisc (2 : ℂ) := by
  intro k hk
  have e := iter_sub_fix (2 : ℂ) 1 (by norm_num) k
  have e' : (fun s : ℂ => 2 * s + 2)^[k] 1 = ((3 * 2 ^ k - 2 : ℝ) : ℂ) := by
    have h2 : (2 : ℂ) / (1 - 2) = -2 := by norm_num
    rw [h2] at e
    push_cast
    linear_combination e
  rw [e', Complex.ofReal_re, Complex.norm_ofNat]
  have : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- With the constant norm reading `0`, the right side holds at `τ = 2`, whose one-disc
condition holds, while no finite certificate exists there. -/
theorem rejected_law : ¬ arena.Law normRejected := by
  intro h
  have hl := (h 2).2 ⟨by simp [normRejected, realize], oneDisc_two⟩
  have := ((exists_tail_iff 2).1 hl).1
  norm_num at this

def source : Registration arena (type_of% @exists_tail_iff) where
  actual := normActual
  bridge := by simp only [normActual, realize]
  variation := ⟨by simpa only [arena, normActual, realize] using @exists_tail_iff,
    normRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law normActual
    normRejected rejected_law
  dependence := normDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_tail_iff) (Realization normFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.exists_tail_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.Tail.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normFamily normActual.readout normActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tail

/-! ### `oneDisc_mul_I_iff`: the cubic `|ρ| ^ 3 + 2 ρ ^ 2` -/

namespace MulI

def actual : Realization realFamily :=
  realize realFamily (fun _ _ ρ => |ρ| ^ 3 + 2 * ρ ^ 2) (fun e => nomatch e)

/-- The linear reading `2 |ρ|`, which turns the bound into `|ρ| < 1`. -/
private def rejected : Realization realFamily :=
  realize realFamily (fun _ _ ρ => 2 * |ρ|) (fun e => nomatch e)

abbrev arena : Arena where
  signature := realFamily
  Law R := ∀ (ρ : ℝ), OneDisc ((ρ : ℂ) * Complex.I) ↔ R.readout () () ρ < 2

/-- With the reading `2 |ρ|`, the bound holds at `ρ = 21/25`, where the one-disc condition
fails. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact not_oneDisc_mul_I ((h (21/25)).2 (by norm_num [rejected, realize, abs_of_pos]))

private theorem dependence : ObservationalDependence realFamily actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change |(0 : ℝ)| ^ 3 + 2 * 0 ^ 2 ≠ |(1 : ℝ)| ^ 3 + 2 * 1 ^ 2
  norm_num

def source : Registration arena (type_of% @oneDisc_mul_I_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_mul_I_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_mul_I_iff) (Realization realFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.oneDisc_mul_I_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.MulI.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realFamily actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MulI

/-! ### `forall_oneDisc_iff`: the cubic `ρ ^ 3 + 2 ρ ^ 2` -/

namespace ForallNorm

def actual : Realization realFamily :=
  realize realFamily (fun _ _ ρ => ρ ^ 3 + 2 * ρ ^ 2) (fun e => nomatch e)

/-- The linear reading `2 ρ`, which turns the bound into `ρ < 1`. -/
private def rejected : Realization realFamily :=
  realize realFamily (fun _ _ ρ => 2 * ρ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := realFamily
  Law R := ∀ (ρ : ℝ),
    (∀ τ : ℂ, τ.re ≤ 0 → ‖τ‖ = ρ → OneDisc τ) ↔ R.readout () () ρ < 2

/-- With the reading `2 ρ`, the bound holds at `ρ = 21/25`, while `(21/25) i` lies in the closed
left half-plane, has norm `21/25` and violates the one-disc condition. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact not_oneDisc_mul_I ((h (21/25)).2 (by norm_num [rejected, realize]) _ (by simp) norm_mul_I)

private theorem dependence : ObservationalDependence realFamily actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ^ 3 + 2 * 0 ^ 2 ≠ 1 ^ 3 + 2 * 1 ^ 2
  norm_num

def source : Registration arena (type_of% @forall_oneDisc_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @forall_oneDisc_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forall_oneDisc_iff) (Realization realFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.forall_oneDisc_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.ForallNorm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realFamily actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ForallNorm

/-! ### `mirrorStep_hits_iff_of_left`: the conjugate in the cubic bound -/

namespace Left

/-- The constant value `2`, which turns the bound into `1 + 2 ‖σ lam‖ < 16`. -/
private def rejected : Realization conjFamily :=
  realize conjFamily (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := conjFamily
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0 →
    1 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ < 2 * ‖R.readout () lam σ‖ ^ 3 → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant value `2`, the conjugate `(1 - √5) / 2` of the golden multiplier, of
negative real part and norm below `1`, passes both hypotheses, and `4` reaches `2` while it is
not on the trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h3 : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hre : (conjG (AdjoinSimple.gen ℚ ((1 + √5) / 2 : ℝ))).re ≤ 0 := by
    rw [conjG_gen, Complex.ofReal_re]; linarith
  have hn : 1 + 2 * ‖conjG (AdjoinSimple.gen ℚ ((1 + √5) / 2 : ℝ))‖ <
      2 * ‖(rejected.readout () ((1 + √5) / 2) conjG : ℂ)‖ ^ 3 := by
    rw [conjG_gen, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    simp only [rejected, realize]
    norm_num
    linarith
  exact rhs_four ((h conjG hre hn 4).1 ⟨2, Or.inr golden_orbit⟩)

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_left) where
  actual := conjActual
  bridge := by simp only [conjActual, realize]
  variation := ⟨by simpa only [arena, conjActual, realize] using @mirrorStep_hits_iff_of_left,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law conjActual
    rejected rejected_law
  dependence := conjDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_left) (Realization conjFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.mirrorStep_hits_iff_of_left.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.Left.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize conjFamily conjActual.readout conjActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Left

/-! ### `oneDisc_iff_of_nest`: the weights in their nonnegativity -/

namespace Nest

/-- No parameter. State: the weights `μ`. Observation: the weights. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℕ → ℝ)

def actual : Realization family :=
  realize family (fun _ _ μ => μ) (fun e => nomatch e)

/-- The zero weights, which make the nonnegativity hypothesis vacuous. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ : ℂ) {m : ℕ} (μ : ℕ → ℝ),
    (∀ j < m, 0 ≤ R.readout () () μ j) → ∑ j ∈ Finset.range m, μ j = 1 →
    ‖(fun s : ℂ => τ * s + 2)^[m] 1
          - ∑ j ∈ Finset.range m, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖ + ‖τ‖ ^ m
        ≤ ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j →
    (OneDisc τ ↔ ∀ k : ℕ, 1 ≤ k → (k < m ∨ (k = m ∧ μ 0 = 1)) →
      ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re)

/-- The weights `(ρ², -ρ², 1)` with `ρ = 21/25`. -/
private def weights (j : ℕ) : ℝ :=
  if j = 0 then (21/25) ^ 2 else if j = 1 then -(21/25) ^ 2 else 1

/-- With the zero weights, `τ = (21/25) i`, `m = 3` and the weights `(ρ², -ρ², 1)`, for which
`h^3(1)` is their combination of `1`, `h(1)` and `h^2(1)`, pass the remaining hypotheses and the
first two checks, while the one-disc condition fails. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  set τ : ℂ := ((21/25 : ℝ) : ℂ) * Complex.I with hτ
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have e1 : (fun s : ℂ => τ * s + 2)^[1] 1 = τ + 2 := by simp
  have e2 : (fun s : ℂ => τ * s + 2)^[2] 1 = τ ^ 2 + 2 * τ + 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have e3 : (fun s : ℂ => τ * s + 2)^[3] 1 = τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have hsum : ∑ j ∈ Finset.range 3, weights j = 1 := by
    simp [Finset.sum_range_succ, weights]
  have hzero : (fun s : ℂ => τ * s + 2)^[3] 1
      - ∑ j ∈ Finset.range 3, (weights j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1 = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, weights, e3]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    norm_num
    rw [hτ]
    push_cast
    linear_combination (441/625 + (9261/15625 : ℂ) * Complex.I) * hI
  have hnest : ‖(fun s : ℂ => τ * s + 2)^[3] 1
        - ∑ j ∈ Finset.range 3, (weights j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖ + ‖τ‖ ^ 3
      ≤ ∑ j ∈ Finset.range 3, weights j * ‖τ‖ ^ j := by
    rw [hzero, norm_zero, hτ, norm_mul_I]
    simp [Finset.sum_range_succ, weights]
    norm_num
  have hre1 : ((fun s : ℂ => τ * s + 2)^[1] 1).re = 2 := by
    rw [e1, hτ]; simp
  have hre2 : ((fun s : ℂ => τ * s + 2)^[2] 1).re = 2 - (21/25) ^ 2 := by
    rw [e2, hτ]; simp [sq]; ring
  refine not_oneDisc_mul_I ((h τ (m := 3) weights (fun _ _ => by simp [rejected, realize])
    hsum hnest).2 ?_)
  intro k hk hk3
  have hk2 : k ≤ 2 := by
    rcases hk3 with hk3 | ⟨-, h0⟩
    · omega
    · norm_num [weights] at h0
  rw [hτ, norm_mul_I] at *
  interval_cases k
  · rw [hre1]; norm_num
  · rw [hre2]; norm_num

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), fun _ => 0, fun _ => 1, fun he => ?_⟩
  have := congrFun (show (fun _ : ℕ => (0 : ℝ)) = fun _ => 1 from he) 0
  norm_num at this

def source : Registration arena (type_of% @oneDisc_iff_of_nest) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_iff_of_nest,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_iff_of_nest) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.oneDisc_iff_of_nest.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.Nest.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "body", "body", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nest

/-! ### `oneDisc_iff_ne_of_normSq_le`: the norm in `‖τ‖ ^ 2 ≤ -Re τ` -/

namespace SmallDisc

abbrev arena : Arena where
  signature := normFamily
  Law R := ∀ (τ : ℂ), R.readout () () τ ^ 2 ≤ -τ.re → (OneDisc τ ↔ τ ≠ -1)

/-- With the constant norm reading `0`, the multiplier `(21/25) i` on the imaginary axis passes
the hypothesis and differs from `-1`, while its one-disc condition fails. -/
theorem rejected_law : ¬ arena.Law normRejected := by
  intro h
  refine not_oneDisc_mul_I ((h _ (by simp [normRejected, realize])).2 fun he => ?_)
  have := congrArg Complex.re he
  simp at this

def source : Registration arena (type_of% @oneDisc_iff_ne_of_normSq_le) where
  actual := normActual
  bridge := by simp only [normActual, realize]
  variation := ⟨by simpa only [arena, normActual, realize] using @oneDisc_iff_ne_of_normSq_le,
    normRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law normActual
    normRejected rejected_law
  dependence := normDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_iff_ne_of_normSq_le) (Realization normFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.oneDisc_iff_ne_of_normSq_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.SmallDisc.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normFamily normActual.readout normActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SmallDisc

/-! ### `mirrorStep_hits_iff_of_re_le_neg_one`: the conjugate in `Re y ≤ -1` -/

namespace FarLeft

/-- The shifted value `σ lam - 3/10`, which turns the bound into `Re (σ lam) ≤ -7/10`. -/
private def rejected : Realization conjFamily :=
  realize conjFamily (fun _ lam σ => σ (AdjoinSimple.gen ℚ lam) - 3 / 10) (fun e => nomatch e)

abbrev arena : Arena where
  signature := conjFamily
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), (R.readout () lam σ).re ≤ -1 → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the bound moved to `-7/10`, the conjugate `1 - √3` of `1 + √3` passes it, and `3`
reaches `2` while it is not on the trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : (17/10 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hre : (rejected.readout () (1 + √3) conjT).re ≤ -1 := by
    simp only [rejected, realize]
    rw [conjT_gen, Complex.sub_re, Complex.ofReal_re]
    norm_num
    linarith
  exact rhs_three ((h conjT hre 3).1 ⟨2, Or.inr three_orbit⟩)

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_re_le_neg_one) where
  actual := conjActual
  bridge := by simp only [conjActual, realize]
  variation := ⟨by simpa only [arena, conjActual, realize] using
      @mirrorStep_hits_iff_of_re_le_neg_one,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law conjActual
    rejected rejected_law
  dependence := conjDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_re_le_neg_one) (Realization conjFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.mirrorStep_hits_iff_of_re_le_neg_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion.FarLeft.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize conjFamily conjActual.readout conjActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FarLeft

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
