import D5.S3.Weil.Pick.TwoPointMirrorPortCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Source-bound families for the two-location mirror-resolvent criterion. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion

open _root_.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion
open _root_.D5.S3.SpectralTopology.FiniteSpectralLocalizer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped ComplexOrder

universe u

abbrev Parameters := Σ Port : Type u, Σ _mu : ℂ, Matrix Port Port ℂ

abbrev signature : Signature where
  Params := Parameters.{u}
  State _ := Fin 2 → ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix (p.1 ⊕ p.1) (p.1 ⊕ p.1) ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p z => mirrorNevanlinnaGram p.2.1 p.2.2 z)
    (fun e => nomatch e)

def shifted : Realization signature.{u} :=
  realize signature (fun _ p z => mirrorNevanlinnaGram p.2.1 p.2.2 z +
    (fun _ _ => (1 : ℂ) : Matrix (p.1 ⊕ p.1) (p.1 ⊕ p.1) ℂ))
    (fun e => nomatch e)

def zeroed : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev ProbePort := ULift.{u} Unit
private def points : Fin 2 → ℂ := ![2 * Complex.I, 3 * Complex.I]

private theorem pole_nonreal : Complex.I ≠ star Complex.I := by
  norm_num [Complex.ext_iff]

private theorem points_distinct : points 0 ≠ points 1 := by
  norm_num [points, Complex.ext_iff]

private theorem points_cross : ∀ i j, points i - star (points j) ≠ 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [points, Complex.ext_iff]

private theorem points_regular : ∀ i, Complex.I - points i ≠ 0 ∧
    star Complex.I - points i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [points, Complex.ext_iff]

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ProbePort.{u}, Complex.I, 1⟩, 0, points, ?_⟩
  intro h
  change mirrorNevanlinnaGram Complex.I (1 : Matrix ProbePort ProbePort ℂ) 0 =
    mirrorNevanlinnaGram Complex.I 1 points at h
  have hp : (mirrorNevanlinnaGram Complex.I
      (1 : Matrix ProbePort ProbePort ℂ) 0).PosSemidef := by
    simpa [mirrorNevanlinnaGram, mirrorNevanlinnaBlock] using
      (Matrix.PosSemidef.zero :
        (0 : Matrix (ProbePort ⊕ ProbePort) (ProbePort ⊕ ProbePort) ℂ).PosSemidef)
  rw [h] at hp
  exact one_ne_zero ((two_point_mirror_posSemidef_iff Complex.I
    (1 : Matrix ProbePort ProbePort ℂ) points pole_nonreal points_distinct
    points_cross points_regular).mp hp)

private theorem sensitive (law : Realization signature.{u} → Prop)
    (good bad : Realization signature.{u}) (hbad : ¬ law bad) :
    Sensitivity ⟨signature, law⟩ good := by
  constructor
  · intro i
    refine ⟨bad, ?_, ?_⟩
    · intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · constructor
      · funext e
        exact nomatch e
      · exact hbad
  · intro e
    exact nomatch e

namespace Congruence

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {Port : Type u} [Fintype Port] [DecidableEq Port]
    (mu : ℂ) (C : Matrix Port Port ℂ) (z : Fin 2 → ℂ)
    (_ : mu ≠ star mu) (_ : z 0 ≠ z 1)
    (_ : ∀ i j, z i - star (z j) ≠ 0)
    (_ : ∀ i, mu - z i ≠ 0 ∧ star mu - z i ≠ 0),
    R.readout () ⟨Port, mu, C⟩ z = mirrorCauchyFeature mu z *
      finiteSpectralLocalizer (0 : Matrix Port Port ℂ) C 0 0 0 *
        (mirrorCauchyFeature mu z)ᴴ ∧
      IsUnit (mirrorCauchyFeature (Port := Port) mu z)

private theorem rejected_law : ¬ arena.{u}.Law shifted := by
  intro h
  have heq := (h Complex.I (0 : Matrix ProbePort ProbePort ℂ) points
    pole_nonreal points_distinct points_cross points_regular).1
  have he := congrArg (fun G : Matrix (ProbePort ⊕ ProbePort) (ProbePort ⊕ ProbePort) ℂ =>
    G (Sum.inl ⟨()⟩) (Sum.inl ⟨()⟩)) heq
  norm_num [shifted, realize, mirrorNevanlinnaGram, mirrorNevanlinnaBlock,
    mirrorResolvent, finiteSpectralLocalizer, spectralShift] at he

def family : Registration arena.{u} (type_of% (@two_point_mirror_congruence.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_point_mirror_congruence.{u}, shifted, rejected_law⟩
  sensitivity := sensitive arena.Law actual shifted rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_point_mirror_congruence.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.two_point_mirror_congruence.__information_unit
  realizationName := `Reg.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.Congruence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p z => mirrorNevanlinnaGram p.2.1 p.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Pick.TwoPointMirrorPortCriterion
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Congruence

namespace Positivity

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {Port : Type u} [Fintype Port] [DecidableEq Port]
    (mu : ℂ) (C : Matrix Port Port ℂ) (z : Fin 2 → ℂ)
    (_ : mu ≠ star mu) (_ : z 0 ≠ z 1)
    (_ : ∀ i j, z i - star (z j) ≠ 0)
    (_ : ∀ i, mu - z i ≠ 0 ∧ star mu - z i ≠ 0),
    (R.readout () ⟨Port, mu, C⟩ z).PosSemidef ↔ C = 0

private theorem rejected_law : ¬ arena.{u}.Law zeroed := by
  intro h
  have heq := (h Complex.I (1 : Matrix ProbePort ProbePort ℂ) points
    pole_nonreal points_distinct points_cross points_regular).mp
    (show (zeroed.readout () ⟨ProbePort, Complex.I, 1⟩ points).PosSemidef from
      Matrix.PosSemidef.zero)
  exact one_ne_zero heq

def family : Registration arena.{u} (type_of% (@two_point_mirror_posSemidef_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_point_mirror_posSemidef_iff.{u}, zeroed, rejected_law⟩
  sensitivity := sensitive arena.Law actual zeroed rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_point_mirror_posSemidef_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.two_point_mirror_posSemidef_iff.__information_unit
  realizationName := `Reg.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.Positivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p z => mirrorNevanlinnaGram p.2.1 p.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Pick.TwoPointMirrorPortCriterion
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Positivity

namespace NegativeMinor

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {Port : Type u} [Fintype Port] [DecidableEq Port]
    (mu : ℂ) (C : Matrix Port Port ℂ) (z : Fin 2 → ℂ)
    (_ : mu ≠ star mu) (_ : z 0 ≠ z 1)
    (_ : ∀ i j, z i - star (z j) ≠ 0)
    (_ : ∀ i, mu - z i ≠ 0 ∧ star mu - z i ≠ 0),
    let G := R.readout () ⟨Port, mu, C⟩ z
    C ≠ 0 ↔ ∃ p q : Port ⊕ Port, p ≠ q ∧
      (G p p * G q q - G p q * G q p).re < 0

private theorem rejected_law : ¬ arena.{u}.Law zeroed := by
  intro h
  obtain ⟨p, q, _, hneg⟩ := (h Complex.I (1 : Matrix ProbePort ProbePort ℂ) points
    pole_nonreal points_distinct points_cross points_regular).mp one_ne_zero
  simp [zeroed, realize, Matrix.zero_apply, Pi.zero_apply] at hneg

def family : Registration arena.{u}
    (type_of% (@two_point_mirror_negative_principal_minor.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_point_mirror_negative_principal_minor.{u}, zeroed, rejected_law⟩
  sensitivity := sensitive arena.Law actual zeroed rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_point_mirror_negative_principal_minor.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.two_point_mirror_negative_principal_minor.__information_unit
  realizationName := `Reg.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.NegativeMinor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p z => mirrorNevanlinnaGram p.2.1 p.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Pick.TwoPointMirrorPortCriterion
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NegativeMinor

#print axioms Congruence.family
#print axioms Positivity.family
#print axioms NegativeMinor.family

end Reg.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion
