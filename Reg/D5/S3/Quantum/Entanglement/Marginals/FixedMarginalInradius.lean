import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
import Reg.Support.DependentFamily

/-! Source-bound registrations for the centered fixed-marginal inradius. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius

noncomputable section

private abbrev signature : Signature where
  Params := Σ k : ℕ, Σ l : ℕ, Fin k × Fin l → ℂ
  State p := Joint p.1 p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p X => quadratic X p.2.2) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {k l : ℕ} (_ : 2 ≤ k) (_ : k ≤ l) (R : ℝ) (_ : 0 ≤ R),
    (∀ X : Joint k l, Correlation X → hs X ≤ R →
      ∀ v : Fin k × Fin l → ℂ, IsUnitVector v →
        height k l - R * Real.sqrt (bound k) ≤ quadratic (center k l + X) v) ∧
    ∃ (X : Joint k l) (v : Fin k × Fin l → ℂ), Correlation X ∧
      hs X = R ∧ IsUnitVector v ∧
      F.readout () ⟨k, l, v⟩ (center k l + X) = height k l - R * Real.sqrt (bound k)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, he⟩ := (law (k := 2) (l := 2) le_rfl le_rfl 0 le_rfl).2
  norm_num [rejected, realize, height] at he

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨X, v, _, _, _, hq⟩ :=
    (exact_quadratic (k := 2) (l := 2) le_rfl le_rfl 0 le_rfl).2
  refine ⟨⟨2, 2, v⟩, center 2 2 + X, 0, fun he => ?_⟩
  change quadratic (center 2 2 + X) v = quadratic (0 : Joint 2 2) v at he
  rw [hq] at he
  norm_num [quadratic, height] at he

def family : Registration arena (type_of% @exact_quadratic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_quadratic, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exact_quadratic) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.exact_quadratic "audit"
  realizationName := `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p X => quadratic X p.2.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open scoped ComplexOrder
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)

private theorem testRadius_pos : 0 < radius 2 2 := by
  rw [radius_formula (by decide) (by decide)]
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))

private theorem radius_depends : radius 2 1 ≠ radius 2 2 := by
  have hp : 0 < Real.sqrt ((2 : ℝ) ^ 2 - 1) := Real.sqrt_pos.2 (by norm_num)
  rw [radius_formula (by decide) (by decide : 0 < (1 : ℕ)),
    radius_formula (by decide) (by decide : 0 < (2 : ℕ))]
  push_cast
  apply ne_of_gt
  apply one_div_lt_one_div_of_lt (mul_pos (by norm_num) hp)
  nlinarith

private theorem zeroCorrelation (k l : ℕ) : Correlation (0 : Joint k l) := by
  refine ⟨isHermitian_zero, ?_, ?_⟩
  · ext i j
    simp [partialTraceRight]
  · ext i j
    simp [partialTraceLeft]

private abbrev dimRadiusSignature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev matrixTranslateSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State p := Joint p.1 p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Joint p.1 p.2
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev scalarMatrixSignature : Signature where
  Params := ℕ
  State l := Joint 1 l
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ l := Joint 1 l
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev determinantSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State p := Joint p.1 p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

namespace ClosedBallIff

private def actual : Realization dimRadiusSignature :=
  realize dimRadiusSignature (fun _ k l => radius k l) (fun a => nomatch a)

private def rejected : Realization dimRadiusSignature :=
  realize dimRadiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := dimRadiusSignature
  Law F := ∀ {k l : ℕ} (_ : 2 ≤ k) (_ : k ≤ l) (R : ℝ) (_ : 0 ≤ R),
    (∀ X : Joint k l, Correlation X → hs X ≤ R → (center k l + X).PosSemidef) ↔
      R ≤ F.readout () k l

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (k := 2) (l := 2) le_rfl le_rfl (radius 2 2) testRadius_pos.le).mp
    ((closed_ball_iff le_rfl le_rfl (radius 2 2) testRadius_pos.le).mpr le_rfl)
  exact testRadius_pos.not_ge h

def family : Registration arena (type_of% @closed_ball_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closed_ball_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    exact ⟨2, 1, 2, radius_depends⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@closed_ball_iff) (Realization dimRadiusSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.closed_ball_iff
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.ClosedBallIff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimRadiusSignature (fun _ k l => radius k l) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClosedBallIff

namespace LargerBallWitness

private def actual : Realization signature :=
  realize signature (fun _ p X => quadratic X p.2.2) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {k l : ℕ} (_ : 2 ≤ k) (_ : k ≤ l) {R : ℝ} (_ : radius k l < R),
    ∃ (X : Joint k l) (v : Fin k × Fin l → ℂ), Correlation X ∧ hs X = R ∧
      IsUnitVector v ∧ F.readout () ⟨k, l, v⟩ (center k l + X) < 0 ∧
      ¬ (center k l + X).PosSemidef

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, h, _⟩ :=
    law (k := 2) (l := 2) (R := radius 2 2 + 1) le_rfl le_rfl (by linarith)
  exact (lt_irrefl (0 : ℝ)) h

def family : Registration arena (type_of% @larger_ball_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@larger_ball_witness, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    exact actual_dependence role

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@larger_ball_witness) (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.larger_ball_witness
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.LargerBallWitness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p X => quadratic X p.2.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LargerBallWitness

namespace OpenBallPosdef

private def actual : Realization matrixTranslateSignature :=
  realize matrixTranslateSignature (fun _ p X => center p.1 p.2 + X) (fun a => nomatch a)

private def rejected : Realization matrixTranslateSignature :=
  realize matrixTranslateSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := matrixTranslateSignature
  Law F := ∀ {k l : ℕ} (_ : 2 ≤ k) (_ : 0 < l) {X : Joint k l},
    Correlation X → hs X < radius k l → (F.readout () ⟨k, l⟩ X).PosDef

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hn : hs (0 : Joint 2 2) < radius 2 2 := by simpa [hs] using testRadius_pos
  have hp := law le_rfl (by decide) (zeroCorrelation 2 2) hn
  have hd := hp.diag_pos (i := ((0, 0) : Fin 2 × Fin 2))
  have bad : (0 : ℂ) < 0 := hd
  exact (lt_irrefl (0 : ℂ)) bad

def family : Registration arena (type_of% @open_ball_posDef) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@open_ball_posDef, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    refine ⟨⟨2, 2⟩, 0, 1, ?_⟩
    exact fun h => zero_ne_one (add_left_cancel h)

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@open_ball_posDef) (Realization matrixTranslateSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.open_ball_posDef
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.OpenBallPosdef.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixTranslateSignature
    (fun _ p X => center p.1 p.2 + X) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OpenBallPosdef

namespace ScalarFactor

private def actual : Realization scalarMatrixSignature :=
  realize scalarMatrixSignature (fun _ _ X => X) (fun a => nomatch a)

private def rejected : Realization scalarMatrixSignature :=
  realize scalarMatrixSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := scalarMatrixSignature
  Law F := ∀ {l : ℕ} (X : Joint 1 l), Correlation X ↔ F.readout () l X = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (1 : Joint 1 1)).mpr rfl
  exact one_ne_zero
    ((scalar_factor _).mp h)

def family : Registration arena (type_of% @scalar_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_factor, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    exact ⟨1, 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@scalar_factor) (Realization scalarMatrixSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.scalar_factor
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.ScalarFactor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarMatrixSignature (fun _ _ X => X) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScalarFactor

namespace ScalarBall

private def actual : Realization scalarMatrixSignature :=
  realize scalarMatrixSignature (fun _ l X => center 1 l + X) (fun a => nomatch a)

private def rejected : Realization scalarMatrixSignature :=
  realize scalarMatrixSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := scalarMatrixSignature
  Law F := ∀ {l : ℕ} (R : ℝ) (X : Joint 1 l), Correlation X → hs X ≤ R →
    (F.readout () l X).PosSemidef

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hp := law (hs (0 : Joint 1 1)) 0 (zeroCorrelation 1 1) le_rfl
  have h := hp.diag_nonneg (i := ((0, 0) : Fin 1 × Fin 1))
  change 0 ≤ (-(1 : Joint 1 1)) (0, 0) (0, 0) at h
  have hr := (Complex.nonneg_iff.mp h).1
  norm_num at hr

def family : Registration arena (type_of% @scalar_ball) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_ball, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    refine ⟨1, 0, 1, ?_⟩
    exact fun h => zero_ne_one (add_left_cancel h)

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@scalar_ball) (Realization scalarMatrixSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.scalar_ball
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.ScalarBall.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarMatrixSignature (fun _ l X => center 1 l + X) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScalarBall

namespace RadiusFormula

private def actual : Realization dimRadiusSignature :=
  realize dimRadiusSignature (fun _ k l => radius k l) (fun a => nomatch a)

private def rejected : Realization dimRadiusSignature :=
  realize dimRadiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := dimRadiusSignature
  Law F := ∀ {k l : ℕ} (_ : 2 ≤ k) (_ : 0 < l),
    F.readout () k l = 1 / ((l : ℝ) * Real.sqrt ((k : ℝ) ^ 2 - 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have he := law (k := 2) (l := 2) le_rfl (by decide)
  rw [← radius_formula
    (by decide : 2 ≤ (2 : ℕ)) (by decide : 0 < (2 : ℕ))] at he
  exact testRadius_pos.ne' he.symm

def family : Registration arena (type_of% @radius_formula) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radius_formula, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    exact ⟨2, 1, 2, radius_depends⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@radius_formula) (Realization dimRadiusSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.radius_formula
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.RadiusFormula.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimRadiusSignature (fun _ k l => radius k l) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RadiusFormula

namespace SingularIffContact

private def actual : Realization determinantSignature :=
  realize determinantSignature (fun _ _ M => M.det) (fun a => nomatch a)

private def rejected : Realization determinantSignature :=
  realize determinantSignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := determinantSignature
  Law F := ∀ {k l : ℕ} (_ : 2 ≤ k) (_ : 0 < l) {X : Joint k l},
    Correlation X → hs X ≤ radius k l →
    (F.readout () ⟨k, l⟩ (center k l + X) = 0 ↔
      ∃ v : Fin k × Fin l → ℂ, IsUnitVector v ∧
        partialTraceRight (projector v) = mixed k ∧
        X = -(height k l / bound k) • normal v)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨X, hX, hn, _, hd, _⟩ := closest_singular_exists (k := 2) (l := 2) le_rfl le_rfl
  have h := (singular_iff_contact le_rfl (by decide) hX hn.le).mp hd
  exact (one_ne_zero : (1 : ℂ) ≠ 0)
    ((law (k := 2) (l := 2) le_rfl (by decide) hX hn.le).mpr h)

def family : Registration arena (type_of% @singular_iff_contact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singular_iff_contact, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    refine ⟨⟨2, 2⟩, 0, 1, ?_⟩
    change (0 : Joint 2 2).det ≠ (1 : Joint 2 2).det
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@singular_iff_contact) (Realization determinantSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.singular_iff_contact
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.SingularIffContact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize determinantSignature (fun _ _ M => M.det) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SingularIffContact

namespace ClosestSingularExists

private def actual : Realization determinantSignature :=
  realize determinantSignature (fun _ _ M => M.det) (fun a => nomatch a)

private def rejected : Realization determinantSignature :=
  realize determinantSignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := determinantSignature
  Law F := ∀ {k l : ℕ} (_ : 2 ≤ k) (_ : k ≤ l),
    ∃ X : Joint k l, Correlation X ∧ hs X = radius k l ∧
      (center k l + X).PosSemidef ∧ F.readout () ⟨k, l⟩ (center k l + X) = 0 ∧
      partialTraceRight (center k l + X) = mixed k ∧
      partialTraceLeft (center k l + X) = mixed l ∧ traceNorm (center k l + X) = 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, h, _⟩ := law (k := 2) (l := 2) le_rfl le_rfl
  exact (one_ne_zero : (1 : ℂ) ≠ 0) h

def family : Registration arena (type_of% @closest_singular_exists) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closest_singular_exists, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun a => nomatch a⟩
  dependence := by
    intro role
    refine ⟨⟨2, 2⟩, 0, 1, ?_⟩
    change (0 : Joint 2 2).det ≠ (1 : Joint 2 2).det
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@closest_singular_exists) (Realization determinantSignature) Unit Unit where
  unitName :=
    Lean.Name.str
      `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.closest_singular_exists
      "audit"
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius.ClosestSingularExists.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize determinantSignature (fun _ _ M => M.det) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClosestSingularExists

end

end Reg.D5.S3.Quantum.Entanglement.Marginals.FixedMarginalInradius
