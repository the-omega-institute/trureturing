import D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.NormNum

/-! Source-realized audits of the polynomial pairs of edge subdivision words. The registration
of `edgePair_map_not` reads the argument `l.map not` of the left side as a function of the word;
reading `l` instead is refuted at `l = [true]`, whose pair `(X, 1 + X)` is not its own swap. The
registration of `edgeVertex_iff_exists_edgePair` reads the polynomial `(edgePair l).2` of the
condition `Q_l(lam) ≠ 0` as the second projection of the pair; the first projection is refuted
over the rationals at `lam = 0`, `t = 0`: the slope `0` is a vertex of the constant `0`, while
`P_l(0) ≠ 0` and `0 * Q_l(0) = P_l(0)` cannot hold together. The registration of
`edgePair_natDegree_le_and_coeff` reads the index `l.length` of the coefficient of the first
polynomial as a function of the word; the index `0` is refuted at `l = [true]`, whose first
polynomial is `X`. The registration of `edgePair_eval_of_add_one_eq_zero` reads the term `x + 1`
of the hypothesis `x + 1 = 0` as a function of `x`; the term `x` is refuted over the rationals at
`x = 0`, `l = [true]`, with values `(0, 1)`. The registration of `edgePair_reflect_eval_two` reads
the evaluation of the first reflection as the map `p ↦ p(2)`; the map `p ↦ p(1)` is refuted at
`l = [false]`, where the first reflection `1 + X` gives `2` at `1` and the second reflection `1`
gives `1` at `2`, and `2 + 1 ≠ 4`. The registration of `dvd_of_dvd_edgePair` reads the leading
coefficient in the hypothesis `M.leadingCoeff ∈ nonZeroDivisors A` as a function of `M`; the
constant `1` is refuted over `ZMod 4` at `l = []`, `a = 1`, `b = 0`, `M = C 2 * X + 1`, where
`M * M = 1` while the leading coefficient `2` does not divide `1`. The registration of
`edgePair_sub_eq_zero_iff` reads the polynomial `(edgePair l).2` multiplied by `C a` as the second
projection of the pair; the first projection is refuted over the rationals at `a = b = 1`,
`l = [true]`, where `C 1 * X - C 1 * X = 0` while `[true]` is not empty and `1 ≠ 0`. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

universe u v

open Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision (Q)

/-- The identity algebra between two universe lifts of the rationals. -/
private abbrev liftAlgebra : Algebra Q.{u} Q.{v} :=
  (ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom).toAlgebra

/-! ### `edgePair_map_not`: the argument `l.map not` of the left side -/

namespace MapNot

/-- No parameter; the state is the word `l`, the observation is the word `l.map not`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => List Bool) (fun _ => List Bool)

/-- The argument `l.map not` of the left side. -/
def actual : Realization family :=
  realize family (fun _ _ l => l.map not) (fun e => nomatch e)

/-- The argument replaced by `l`. -/
private def rejected : Realization family :=
  realize family (fun _ _ l => l) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law r := ∀ {R : Type u} [Semiring R] (l : List Bool),
    edgePair (R := R) (r.readout () () l) = (edgePair l).swap

/-- With the argument `l`, the word `[true]` over the rationals would give `X = 1 + X`, whose
constant coefficients are `0` and `1`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := congrArg (fun p => p.1.coeff 0) (h (R := Q.{u}) [true])
  simp only [rejected, realize, edgePair, Prod.fst_swap, mul_one, coeff_X_zero, coeff_add,
    coeff_one_zero, add_zero] at h1
  exact zero_ne_one h1

/-- The words `[]` and `[true]` give `[]` and `[false]`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), [], [true], ?_⟩
  change ([] : List Bool).map not ≠ [true].map not
  simp

def source : Registration arena.{u} (type_of% @edgePair_map_not.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @edgePair_map_not.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgePair_map_not.{u}) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.edgePair_map_not.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.MapNot.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family (fun _ _ l => l.map not) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MapNot

/-! ### `edgeVertex_iff_exists_edgePair`: the second projection in `Q_l(lam) ≠ 0` -/

namespace Nonzero

/-- Parameter: the coefficient semiring `R` with its structure. State: a pair of polynomials over
`R`. Observation: the polynomial evaluated in the condition `Q_l(lam) ≠ 0`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((R : Type u) × CommSemiring R)
    (fun p => @Polynomial p.1 (@CommSemiring.toSemiring p.1 p.2) ×
      @Polynomial p.1 (@CommSemiring.toSemiring p.1 p.2))
    (fun p => @Polynomial p.1 (@CommSemiring.toSemiring p.1 p.2))

/-- The second projection. -/
def actual : Realization family.{u} :=
  realize family (fun _ _ q => q.2) (fun e => nomatch e)

/-- The first projection. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ _ q => q.1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ (R : Type u) {F : Type v} [semiring : CommSemiring R] [Field F] [Algebra R F]
    {lam t : F},
    EdgeVertex lam t ↔ ∃ l : List Bool,
      aeval lam (r.readout () ⟨R, semiring⟩ (edgePair (R := R) l)) ≠ 0 ∧
        t * aeval lam (edgePair (R := R) l).2 = aeval lam (edgePair (R := R) l).1

/-- With the first projection, over the rationals at `lam = 0` the slope `0` is a vertex (the
left map sends `1` to `0`), while a word with `P_l(0) ≠ 0` and `0 * Q_l(0) = P_l(0)` cannot
exist. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := by
  intro h
  let _ : Algebra Q.{u} Q.{v} := liftAlgebra
  have hv : EdgeVertex (0 : Q.{v}) 0 := by
    simpa using EdgeVertex.left (lam := (0 : Q.{v})) EdgeVertex.root
  obtain ⟨l, hP, hPQ⟩ := (h Q.{u} (F := Q.{v}) (lam := 0) (t := 0)).1 hv
  simp only [rejected, realize] at hP
  rw [zero_mul] at hPQ
  exact hP hPQ.symm

/-- The pairs `(0, 0)` and `(0, 1)` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, (0, 0), (0, 1), ?_⟩
  change (0 : Q.{u}[X]) ≠ 1
  exact zero_ne_one

def source : Registration arena.{u, v} (type_of% @edgeVertex_iff_exists_edgePair.{u, v}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @edgeVertex_iff_exists_edgePair.{u, v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_iff_exists_edgePair.{u, v}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.edgeVertex_iff_exists_edgePair.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.Nonzero.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} (fun _ _ q => q.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nonzero

/-! ### `edgePair_natDegree_le_and_coeff`: the index of the coefficient -/

namespace Index

/-- No parameter; the state is the word `l`, the observation is the index `l.length` of the
coefficient of the first polynomial. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => List Bool) (fun _ => ℕ)

/-- The index `l.length`. -/
def actual : Realization family :=
  realize family (fun _ _ l => l.length) (fun e => nomatch e)

/-- The index replaced by `0`. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law r := ∀ {R : Type u} [Semiring R] (l : List Bool),
    ((edgePair (R := R) l).1.natDegree ≤ l.length ∧
        (edgePair (R := R) l).1.coeff (r.readout () () l) = 1) ∧
      (edgePair (R := R) l).2.natDegree ≤ l.length ∧
        (edgePair (R := R) l).2.coeff l.length = 1

/-- With the index `0`, the word `[true]` over the rationals has first polynomial `X`, whose
constant coefficient is `0`, not `1`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (R := Q.{u}) [true]).1.2
  simp only [rejected, realize, edgePair, mul_one, coeff_X_zero] at h1
  exact zero_ne_one h1

/-- The words `[]` and `[true]` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), [], [true], ?_⟩
  change ([] : List Bool).length ≠ [true].length
  simp

def source : Registration arena.{u} (type_of% @edgePair_natDegree_le_and_coeff.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @edgePair_natDegree_le_and_coeff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgePair_natDegree_le_and_coeff.{u}) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.edgePair_natDegree_le_and_coeff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.Index.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family (fun _ _ l => l.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Index

/-! ### `edgePair_eval_of_add_one_eq_zero`: the term `x + 1` of the hypothesis -/

namespace Root

/-- Parameter: a semiring `R` with its structure. State: the point `x`. Observation: the term
`x + 1` of the hypothesis `x + 1 = 0`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((R : Type u) × Semiring R) (fun p => p.1)
    (fun p => p.1)

/-- The term `x + 1`. -/
def actual : Realization family.{u} :=
  realize family (fun _ p x => letI := p.2; x + 1) (fun e => nomatch e)

/-- The term replaced by `x`. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ _ x => x) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {R : Type u} [semiring : Semiring R] {x : R},
    r.readout () ⟨R, semiring⟩ x = 0 →
    ∀ (l : List Bool),
      ((edgePair l).1.eval x = 1 ∧ (edgePair l).2.eval x = 1) ∨
        ((edgePair l).1.eval x = x ∧ (edgePair l).2.eval x = 0) ∨
        ((edgePair l).1.eval x = 0 ∧ (edgePair l).2.eval x = x)

/-- With the term `x`, over the rationals at `x = 0` the word `[true]` has the values `(0, 1)`,
which is neither `(1, 1)` nor `(x, 0) = (0, x) = (0, 0)`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h1 := h (R := Q.{u}) (x := 0) rfl [true]
  simp only [edgePair, mul_one, eval_X, eval_add, eval_one] at h1
  rcases h1 with ⟨h2, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
  · exact absurd (congrArg ULift.down h2) (by norm_num)
  · exact absurd (congrArg ULift.down h2) (by norm_num)
  · exact absurd (congrArg ULift.down h2) (by norm_num)

/-- The points `-1` and `0` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, -1, 0, ?_⟩
  simp [actual, realize]

def source : Registration arena.{u} (type_of% @edgePair_eval_of_add_one_eq_zero.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @edgePair_eval_of_add_one_eq_zero.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgePair_eval_of_add_one_eq_zero.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.edgePair_eval_of_add_one_eq_zero.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.Root.source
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
    (fun _ p x => letI := p.2; x + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Root

/-! ### `edgePair_reflect_eval_two`: the evaluation point of the first reflection -/

namespace Point

/-- Parameter: a semiring `R` with its structure. State: a polynomial `p` over `R`.
Observation: the value `p(2)`, the evaluation of the first reflection. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((R : Type u) × Semiring R)
    (fun p => @Polynomial p.1 p.2) (fun p => p.1)

/-- The evaluation at `2`. -/
def actual : Realization family.{u} :=
  realize family (fun _ p q => letI := p.2; q.eval 2) (fun e => nomatch e)

/-- The evaluation point replaced by `1`. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p q => letI := p.2; q.eval 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {R : Type u} [semiring : Semiring R] (l : List Bool),
    r.readout () ⟨R, semiring⟩ ((edgePair (R := R) l).1.reflect l.length) +
      ((edgePair (R := R) l).2.reflect l.length).eval 2 = 2 ^ (l.length + 1)

/-- With the point `1`, over the rationals the word `[false]` has first polynomial `X + 1` and
second polynomial `X`, whose reflections at degree `1` are `1 + X` and `1`; the left side is
`2 + 1 = 3`, not `4`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h1 := h (R := Q.{u}) [false]
  have e1 : ((X : Q.{u}[X]) * 1 + 1).reflect 1 = 1 + X := by
    rw [mul_one, reflect_add, reflect_one, pow_one, ← pow_one (X : Q.{u}[X]),
      reflect_monomial]
    simp
  have e2 : ((X : Q.{u}[X]) * 1).reflect 1 = 1 := by
    rw [mul_one, ← pow_one (X : Q.{u}[X]), reflect_monomial]
    simp
  simp only [rejected, realize, edgePair, List.length_cons, List.length_nil, zero_add, e1, e2,
    eval_add, eval_one, eval_X] at h1
  have h2 := congrArg ULift.down h1
  norm_num at h2

/-- The polynomials `0` and `1` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, 0, 1, ?_⟩
  change (0 : Q.{u}[X]).eval 2 ≠ (1 : Q.{u}[X]).eval 2
  simp

def source : Registration arena.{u} (type_of% @edgePair_reflect_eval_two.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @edgePair_reflect_eval_two.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgePair_reflect_eval_two.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.edgePair_reflect_eval_two.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.Point.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} (fun _ p q => letI := p.2; q.eval 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Point

/-! ### `dvd_of_dvd_edgePair`: the leading coefficient in the regularity hypothesis -/

namespace Regular

/-- Parameter: a commutative ring `A` with its structure. State: the divisor `M`. Observation:
the leading coefficient of `M` in the hypothesis `M.leadingCoeff ∈ nonZeroDivisors A`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((A : Type u) × CommRing A)
    (fun p => @Polynomial p.1 (@CommSemiring.toSemiring p.1 (@CommRing.toCommSemiring p.1 p.2)))
    (fun p => p.1)

/-- The leading coefficient. -/
def actual : Realization family.{u} :=
  realize family (fun _ p M => letI := p.2; M.leadingCoeff) (fun e => nomatch e)

/-- The leading coefficient replaced by the constant `1`. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2; 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {A : Type u} [ring : CommRing A] {M : A[X]} {a b : A} {l : List Bool},
    M ∣ C a * (edgePair l).2 - C b * (edgePair l).1 →
    (((edgePair (R := A) l).1.eval (-1) = 1 ∧ (edgePair (R := A) l).2.eval (-1) = 1 ∧
          M.eval (-1) ∣ a - b) ∨
        ((edgePair (R := A) l).1.eval (-1) = -1 ∧ (edgePair (R := A) l).2.eval (-1) = 0 ∧
          M.eval (-1) ∣ b) ∨
        ((edgePair (R := A) l).1.eval (-1) = 0 ∧ (edgePair (R := A) l).2.eval (-1) = -1 ∧
          M.eval (-1) ∣ a)) ∧
      (r.readout () ⟨A, ring⟩ M ∈ nonZeroDivisors A →
        M.leadingCoeff ∣ a - b ∧
          (C a * (edgePair l).2 - C b * (edgePair l).1 ≠ 0 →
            M.natDegree ≤ l.length ∧ (a = b → M.natDegree < l.length)) ∧
          M.reverse.eval 2 ∣
            2 ^ (l.length + 1) * a - (a + b) * ((edgePair l).1.reflect l.length).eval 2)

/-- The ring `ZMod 4` in an arbitrary universe. -/
private abbrev Z4 := ULift.{u} (ZMod 4)

/-- With the constant `1`, whose membership in `nonZeroDivisors` always holds, over `ZMod 4` the
divisor `M = C 2 * X + C 1` divides `C 1 * 1 - C 0 * 1 = 1`, since `M * M = 1`, while its leading
coefficient `2` does not divide `1 - 0`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h2 : (2 : Z4.{u}) ≠ 0 := fun h0 => by
    have := congrArg ULift.down h0
    revert this; decide
  have h4 : (4 : Z4.{u}[X]) = 0 := by
    rw [← map_ofNat C 4, show (4 : Z4.{u}) = 0 from ULift.ext (by decide), map_zero]
  have hM : C (2 : Z4.{u}) * X + C 1 ∣ C 1 * (edgePair []).2 - C 0 * (edgePair []).1 := by
    refine ⟨C 2 * X + C 1, ?_⟩
    simp only [edgePair, mul_one, map_zero, sub_zero, map_one, map_ofNat C]
    linear_combination (-(X ^ 2 + X) : Z4.{u}[X]) * h4
  obtain ⟨k, hk⟩ := ((h hM).2 (one_mem _)).1
  rw [leadingCoeff_linear h2] at hk
  obtain ⟨j⟩ := k
  have hj : (1 : ZMod 4) - 0 = 2 * j := congrArg ULift.down hk
  revert hj
  revert j
  decide

/-- The divisors `1` and `0` give the leading coefficients `1` and `0`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, 1, 0, ?_⟩
  simp [actual, realize]

def source : Registration arena.{u} (type_of% @dvd_of_dvd_edgePair.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @dvd_of_dvd_edgePair.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dvd_of_dvd_edgePair.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.dvd_of_dvd_edgePair.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.Regular.source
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
    (fun _ p M => letI := p.2; M.leadingCoeff) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Regular

/-! ### `edgePair_sub_eq_zero_iff`: the second projection in `C a * Q_l` -/

namespace Zero

/-- Parameter: a ring `A` with its structure. State: a pair of polynomials over `A`.
Observation: the polynomial multiplied by `C a`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((A : Type u) × Ring A)
    (fun p => @Polynomial p.1 (@Ring.toSemiring p.1 p.2) ×
      @Polynomial p.1 (@Ring.toSemiring p.1 p.2))
    (fun p => @Polynomial p.1 (@Ring.toSemiring p.1 p.2))

/-- The second projection. -/
def actual : Realization family.{u} :=
  realize family (fun _ _ q => q.2) (fun e => nomatch e)

/-- The first projection. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ _ q => q.1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {A : Type u} [ring : Ring A] {a b : A} {l : List Bool},
    C a * r.readout () ⟨A, ring⟩ (edgePair l) - C b * (edgePair l).1 = 0 ↔
      a = b ∧ (l = [] ∨ a = 0)

/-- With the first projection, over the rationals at `a = b = 1` the word `[true]` gives
`C 1 * X - C 1 * X = 0`, while `[true]` is not empty and `1 ≠ 0`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h1 := (h (A := Q.{u}) (a := 1) (b := 1) (l := [true])).1 (by simp [rejected, realize])
  rcases h1.2 with h2 | h2
  · exact List.cons_ne_nil _ _ h2
  · exact one_ne_zero h2

/-- The pairs `(0, 0)` and `(0, 1)` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, (0, 0), (0, 1), ?_⟩
  change (0 : Q.{u}[X]) ≠ 1
  exact zero_ne_one

def source : Registration arena.{u} (type_of% @edgePair_sub_eq_zero_iff.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @edgePair_sub_eq_zero_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgePair_sub_eq_zero_iff.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.edgePair_sub_eq_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair.Zero.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} (fun _ _ q => q.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Zero

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair

end
