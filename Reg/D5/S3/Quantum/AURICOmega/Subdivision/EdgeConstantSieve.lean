import D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Source-realized audits of the minimal-polynomial sieve. The registration of
`isIntegral_of_edgeVertex_two` reads the term `(minpoly ℤ lam).eval (-1)` of the conclusion as the
value of the minimal polynomial of `lam` at the integer `-1`; the rejected reading evaluates at
`-1 + 2 = 1` instead, and fails over the rationals at `lam = 1`: the slope `2 = 1 + 1 / 1` is a
vertex, while the minimal polynomial `X - 1` vanishes at `1` and `0` does not divide `2`. The
registration of `eq_of_forall_natCast_edgeVertex` reads the slope `(n : F)` of the hypothesis on
all positive integers as the cast of `n`; the rejected reading replaces it by the slope `2` for
every `n`, and fails over the reals at the golden ratio `lam` with `lam ^ 2 = lam + 1`, a root of
`X ^ 2 - X - 1`: the slope `2` is a vertex, while `lam` satisfies none of the three equations of
the conclusion. The field `Q` is that of the edge subdivision registration. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

universe u

open Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision (Q)

/-- The lifted rationals have characteristic zero. -/
private instance liftedRatCharZero : CharZero Q.{u} :=
  ⟨fun m n h => by simpa only [ULift.ext_iff, ULift.down_natCast, Nat.cast_inj] using h⟩

/-- The lifted reals have characteristic zero. -/
private instance liftedRealCharZero : CharZero (ULift.{u} ℝ) :=
  ⟨fun m n h => by simpa only [ULift.ext_iff, ULift.down_natCast, Nat.cast_inj] using h⟩

/-! ### `isIntegral_of_edgeVertex_two`: the value at `-1` of the conclusion -/

namespace Two

/-- Parameters: a field and the constant `lam`. The state is an integer `x`, the observation the
value at `x` of the minimal polynomial of `lam` over the integers. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × (_ : Field F) × F)
    (fun _ => ℤ) (fun _ => ℤ)

/-- The value of the minimal polynomial at the integer. -/
def actual : Realization family.{u} :=
  realize family (fun _ p x => letI := p.2.1; (minpoly ℤ p.2.2).eval x) (fun e => nomatch e)

/-- The value of the minimal polynomial at the integer plus two. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p x => letI := p.2.1; (minpoly ℤ p.2.2).eval (x + 2))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {F : Type u} [field : Field F] [CharZero F] {lam : F}, EdgeVertex lam 2 →
    IsIntegral ℤ lam ∧ lam ≠ 0 ∧ r.readout () ⟨F, field, lam⟩ (-1) ∣ 2 ∧
      ∀ q : ℚ, EdgeVertex lam (q : F) →
        IsCoprime ((minpoly ℤ lam).reverse.eval 2) (q.num + q.den)

/-- The slope `2` is a vertex of the constant `1`. -/
private theorem edgeVertex_one_two : EdgeVertex (1 : Q.{u}) 2 := by
  have h := EdgeVertex.right (EdgeVertex.root (lam := (1 : Q.{u})))
  rwa [div_one, one_add_one_eq_two] at h

/-- The minimal polynomial of `1` over the integers vanishes at `1`. -/
private theorem minpoly_one_eval_one : (minpoly ℤ (1 : Q.{u})).eval 1 = 0 := by
  have h := minpoly.aeval ℤ (1 : Q.{u})
  rw [← map_one (algebraMap ℤ Q.{u}), aeval_algebraMap_apply, coe_aeval_eq_eval] at h
  exact (algebraMap ℤ Q.{u}).injective_int (h.trans (map_zero _).symm)

/-- With the value at `-1 + 2 = 1`, the rationals at `lam = 1` give a contradiction: the slope `2`
is a vertex, while the minimal polynomial `X - 1` vanishes at `1` and `0` does not divide `2`. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hd : (minpoly ℤ (1 : Q.{u})).eval (-1 + 2) ∣ 2 :=
    (h (F := Q.{u}) (lam := 1) edgeVertex_one_two).2.2.1
  rw [show (-1 + 2 : ℤ) = 1 by norm_num, minpoly_one_eval_one, zero_dvd_iff] at hd
  exact two_ne_zero hd

/-- Over the lifted rationals at the constant `1`, the minimal polynomial vanishes at `1` and not
at `-1`, since its value at `-1` divides `2`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 1⟩, -1, 1, ?_⟩
  change (minpoly ℤ (1 : Q.{u})).eval (-1) ≠ (minpoly ℤ (1 : Q.{u})).eval 1
  rw [minpoly_one_eval_one]
  intro h0
  have hd := (isIntegral_of_edgeVertex_two (F := Q.{u}) edgeVertex_one_two).2.2.1
  rw [h0, zero_dvd_iff] at hd
  exact two_ne_zero hd

def source : Registration arena.{u} (type_of% @isIntegral_of_edgeVertex_two.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isIntegral_of_edgeVertex_two.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isIntegral_of_edgeVertex_two.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.isIntegral_of_edgeVertex_two.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.Two.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u}
    (fun _ p x => letI := p.2.1; (minpoly ℤ p.2.2).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Two

/-! ### `eq_of_forall_natCast_edgeVertex`: the slopes `(n : F)` of the hypothesis -/

namespace AllSlopes

/-- Parameter: a field. The state is a natural number `n`, the observation the slope `(n : F)`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × Field F) (fun _ => ℕ)
    (fun p => p.1)

/-- The cast of `n`. -/
def actual : Realization family.{u} :=
  realize family (fun _ p n => letI := p.2; (n : p.1)) (fun e => nomatch e)

/-- The slope `2` for every `n`. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2; (2 : p.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {F : Type u} [field : Field F] [CharZero F] {lam : F} {M : ℤ[X]},
    M ≠ 0 → M.natDegree ≤ 2 → aeval lam M = 0 →
      (∀ n : ℕ, 0 < n → EdgeVertex lam (r.readout () ⟨F, field⟩ n)) →
        lam = 1 ∨ lam ^ 2 + lam = 1 ∨ lam ^ 2 + 2 * lam = 1

/-- The golden ratio, lifted to every universe, satisfies `lam ^ 2 = lam + 1`. -/
private theorem lifted_gold_sq :
    (ULift.up.{u} Real.goldenRatio) ^ 2 = ULift.up.{u} Real.goldenRatio + 1 := by
  apply ULift.ext
  simp only [ULift.add_down, ULift.pow_down, ULift.one_down]
  exact Real.goldenRatio_sq

/-- With the slope `2` for every `n`, the reals at the golden ratio give a contradiction: the
golden ratio is a root of `X ^ 2 - X - 1`, the slope `2 = 1 + (1 + 1 / lam) / lam` is a vertex,
and none of the three equations of the conclusion holds. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  set lam : ULift.{u} ℝ := ULift.up Real.goldenRatio with hlam
  have hsq : lam ^ 2 = lam + 1 := lifted_gold_sq
  have hne : lam ≠ 0 := by
    intro h0
    rw [h0] at hsq
    norm_num at hsq
  have h2 : EdgeVertex lam 2 := by
    have h1 : EdgeVertex lam (1 + 1 / lam) := EdgeVertex.right EdgeVertex.root
    have h2 : EdgeVertex lam (1 + (1 + 1 / lam) / lam) := EdgeVertex.right h1
    have e : (1 + (1 + 1 / lam) / lam : ULift.{u} ℝ) = 2 := by
      field_simp
      linear_combination -hsq
    rwa [e] at h2
  have hM : (X ^ 2 - X - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h0
    simp at this
  have hdeg : (X ^ 2 - X - 1 : ℤ[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le 2) (natDegree_X_le.trans (by norm_num)))) ?_)
    simp
  have hroot : aeval lam (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    linear_combination hsq
  rcases h (F := ULift.{u} ℝ) (lam := lam) hM hdeg hroot (fun _ _ => h2) with h1 | h1 | h1
  · rw [h1] at hsq; norm_num at hsq
  · exact hne (by linear_combination (h1 - hsq) / 2)
  · exact hne (by linear_combination (h1 - hsq) / 3)

/-- Over the lifted rationals the naturals `0` and `1` give the slopes `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, 0, 1, ?_⟩
  change ((0 : ℕ) : Q.{u}) ≠ ((1 : ℕ) : Q.{u})
  simp

def source : Registration arena.{u} (type_of% @eq_of_forall_natCast_edgeVertex.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_of_forall_natCast_edgeVertex.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eq_of_forall_natCast_edgeVertex.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.eq_of_forall_natCast_edgeVertex.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.AllSlopes.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} (fun _ p n => letI := p.2; (n : p.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "body",
        "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AllSlopes

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
