import D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Source-realized audit of the classification at a root of `X ^ 2 + X - 1`. The registration
reads the model value `a + b * lam₀` on the right of the equivalence as a function of the root
`lam₀` of the ordered field, with the field and the rational coordinates `a`, `b` as parameters:
the actual readout uses `lam₀` itself. The rejected reading puts the other root `-1 - lam₀` in
its place, and fails over the reals at `lam = lam₀ = (sqrt 5 - 1) / 2` and `(a, b) = (0, 1)`:
`lam` is a vertex, while `-1 - lam₀` is negative. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

/-- The order of the lifted reals is that of the reals. -/
private instance liftedRealOrdered : IsStrictOrderedRing (ULift.{u} ℝ) :=
  Function.Injective.isStrictOrderedRing (R := ℝ) ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- The lifted reals have characteristic zero. -/
private instance liftedRealCharZero : CharZero (ULift.{u} ℝ) :=
  ⟨fun m n h => by simpa only [ULift.ext_iff, ULift.down_natCast, Nat.cast_inj] using h⟩

/-- The positive root `(sqrt 5 - 1) / 2 = goldenRatio - 1` of `X ^ 2 + X - 1` over the reals. -/
private theorem golden_root : ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 = 1 := by
  linear_combination Real.goldenRatio_sq

/-- The root `(sqrt 5 - 1) / 2` is positive, since the golden ratio exceeds `1`. -/
private theorem golden_pos : (0 : ℝ) < (Real.sqrt 5 - 1) / 2 := by
  linarith [show (1 : ℝ) < (1 + Real.sqrt 5) / 2 from Real.one_lt_goldenRatio]

/-- The lifted root solves `X ^ 2 + X - 1 = 0` in every universe. -/
private theorem lifted_root : (ULift.up.{u} ((Real.sqrt 5 - 1) / 2)) ^ 2 +
    ULift.up.{u} ((Real.sqrt 5 - 1) / 2) = 1 := by
  apply ULift.ext
  simp only [ULift.add_down, ULift.pow_down, ULift.one_down]
  exact golden_root

/-- Parameters: a field and two rationals `a`, `b`. The state is an element `x` of the field, the
observation the value `a + b * x`. -/
private abbrev modelFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((R : Type v) × (_ : Field R) × (_ : ℚ) × ℚ)
    (fun p => p.1) (fun p => p.1)

namespace Model
def actual : Realization modelFamily.{v} :=
  realize modelFamily
    (fun _ p x => letI := p.2.1; ((p.2.2.1 : ℚ) : p.1) + ((p.2.2.2 : ℚ) : p.1) * x)
    (fun e => nomatch e)

private def rejected : Realization modelFamily.{v} :=
  realize modelFamily
    (fun _ p x => letI := p.2.1; ((p.2.2.1 : ℚ) : p.1) + ((p.2.2.2 : ℚ) : p.1) * (-1 - x))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := modelFamily.{v}
  Law r := ∀ {F : Type u} {R : Type v} [Field F] [CharZero F] [field : Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {lam : F} {lam₀ : R}, lam ^ 2 + lam = 1 → lam₀ ^ 2 + lam₀ = 1 →
    0 < lam₀ →
      (∀ t : F, EdgeVertex lam t → ∃ a b : ℚ, t = a + b * lam) ∧
        ∀ a b : ℚ, EdgeVertex lam ((a : F) + b * lam) ↔
          (0 : R) < r.readout () ⟨R, field, a, b⟩ lam₀

/-- With the other root in place of `lam₀`, the reals at `lam = lam₀ = (sqrt 5 - 1) / 2` and
`(a, b) = (0, 1)` give a contradiction: `lam` is a vertex, while `-1 - lam₀` is negative. -/
private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{v} := by
  intro h
  have hR : (0 : ULift.{v} ℝ) < ULift.up ((Real.sqrt 5 - 1) / 2) := golden_pos
  have key := edgeVertex_golden (F := ULift.{u} ℝ) (R := ULift.{v} ℝ) lifted_root lifted_root hR
  have hv := ((key.2 0 1).2 (by simpa only [Rat.cast_zero, Rat.cast_one, zero_add, one_mul]))
  have hbad := ((h (F := ULift.{u} ℝ) (R := ULift.{v} ℝ) lifted_root lifted_root hR).2 0 1).1 hv
  simp only [rejected, realize, Rat.cast_zero, Rat.cast_one, zero_add, one_mul] at hbad
  have hbad' : (0 : ℝ) < -1 - (Real.sqrt 5 - 1) / 2 := hbad
  linarith [golden_pos]

/-- The actual readout depends on the state: over the lifted rationals with `(a, b) = (0, 1)` it
reads `0` at the state `0` and `1` at the state `1`. -/
private theorem dependence : ObservationalDependence modelFamily.{v} actual.{v} := by
  intro _
  refine ⟨⟨ULift.{v} ℚ, inferInstance, 0, 1⟩, 0, 1, ?_⟩
  change ((0 : ℚ) : ULift.{v} ℚ) + ((1 : ℚ) : ULift.{v} ℚ) * 0 ≠
    ((0 : ℚ) : ULift.{v} ℚ) + ((1 : ℚ) : ULift.{v} ℚ) * 1
  simp

def source : Registration arena.{u, v} (type_of% @edgeVertex_golden.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_golden.{u, v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_golden.{u, v}) (Realization modelFamily.{v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden.edgeVertex_golden.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden.Model.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize modelFamily.{v}
    (fun _ p x => letI := p.2.1; ((p.2.2.1 : ℚ) : p.1) + ((p.2.2.2 : ℚ) : p.1) * x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden
    definition := none
    coordinates := #[1, 12, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Model

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden
