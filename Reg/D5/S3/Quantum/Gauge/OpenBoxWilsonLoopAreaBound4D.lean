import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of rectangular area and finite-matrix filling cardinalities. -/

namespace Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D

open LeanInformationAudit Matrix Omega.CubicalBox
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
open _root_.D5.S3.Quantum.Gauge.PlanarWilsonLoopAreaLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ d : ℕ, Fin d → ℕ)
    (fun box => Plaquette box.2 → ZMod 2) (fun _ => ℕ)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev unitBox : Fin 4 → ℕ := fun i => if i.val < 2 then 1 else 0

private def unitRectangle : Rectangle unitBox where
  i := 0
  j := 1
  ordered := by decide
  corner := fun _ => 0
  width := 1
  height := 1
  fitsWidth := by decide
  fitsHeight := by decide

private theorem unitRectangle_card :
    (plaquetteSupport unitRectangle.filling).card = 1 :=
  (rectangle_filling_minimum_area unitRectangle).2.1

-- Use the same ZMod ring instance as the area statement.
attribute [-instance] ZMod.instField in
private def areaReadout : Realization signature :=
  realize signature (fun _ _ S => (Finset.univ.filter fun p => S p ≠ 0).card)
    (fun e => nomatch e)

private abbrev areaArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {w : Fin d → ℕ} (r : Rectangle w),
    (incidence w)ᵀ *ᵥ r.filling = r.perimeter ∧
      (plaquetteSupport r.filling).card = r.width * r.height ∧
      ∀ S : Plaquette w → ZMod 2, (incidence w)ᵀ *ᵥ S = r.perimeter →
        r.width * r.height ≤ R.readout () ⟨d, w⟩ S

private theorem areaRejected : ¬ areaArena.Law zeroReadout := by
  intro h
  exact (by decide : ¬ 1 ≤ 0)
    ((h unitRectangle).2.2 _ (rectangle_filling_minimum_area unitRectangle).1)

private theorem areaDependence : ObservationalDependence signature areaReadout := by
  rintro ⟨⟩
  refine ⟨⟨4, unitBox⟩, 0, unitRectangle.filling, ?_⟩
  change (Finset.univ.filter fun p : Plaquette unitBox => (0 : ZMod 2) ≠ 0).card ≠
    (plaquetteSupport unitRectangle.filling).card
  simp [unitRectangle_card]

def areaSource : Registration areaArena
    (type_of% @rectangle_filling_minimum_area) where
  actual := areaReadout
  bridge := Iff.rfl
  variation := ⟨@rectangle_filling_minimum_area, zeroReadout, areaRejected⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity areaArena.Law areaReadout zeroReadout
      areaRejected
  dependence := areaDependence

attribute [-instance] ZMod.instField in
def areaRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rectangle_filling_minimum_area) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D.areaUnit
  realizationName := `Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D.areaSource
  realizationSource := none
  generated := false
  arena := .source ⟨areaArena⟩
  objectArena := .source ⟨areaArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source areaArena ⟨areaSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => (Finset.univ.filter fun p => S p ≠ 0).card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

universe u v

private abbrev minimalSignature : Signature where
  Params := Σ P : Type u, Fintype P
  State p := p.1 → ZMod 2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def minimalReadout : Realization minimalSignature.{u} :=
  realize minimalSignature (fun _ p S => (@plaquetteSupport p.1 p.2 S).card) (fun e => nomatch e)

private abbrev minimalArena : Arena where
  signature := minimalSignature.{u}
  Law R := ∀ {P : Type u} {E : Type v} [fp : Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (M : Matrix P E (ZMod 2)) (c : E → ZMod 2) {β : ℝ}, 0 ≤ β →
    0 ≤ wilsonExpectation M β c ∧
      wilsonExpectation M β c ≤
        disjointFillingSum M (Real.tanh β) c / surfaceSum M (Real.tanh β) 0 ∧
      disjointFillingSum M (Real.tanh β) c / surfaceSum M (Real.tanh β) 0 ≤
        ∑ S ∈ minimalFillings M c, Real.tanh β ^ (R.readout () ⟨P, fp⟩ S)

private def oneReadout : Realization minimalSignature.{u} :=
  realize minimalSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem minimalRejected : ¬ minimalArena.{u, v}.Law oneReadout := by
  intro h
  let M : Matrix PUnit.{u + 1} PUnit.{v + 1} (ZMod 2) := 0
  have hw : wilsonExpectation M 0 0 = 1 := by
    unfold wilsonExpectation
    simp [D5.S3.StatisticalMechanics.ZTwoHighTemperatureExpansion.sgn]
  have upper := (h M 0 (le_refl (0 : ℝ))).2.2
  change _ ≤ ∑ _ ∈ minimalFillings M 0, Real.tanh 0 ^ 1 at upper
  simp at upper
  have lower := (strong_coupling_minimal_surface_expansion_bound M 0
    (le_refl (0 : ℝ))).2.1
  rw [hw, Real.tanh_zero] at lower
  exact not_le_of_gt (zero_lt_one : (0 : ℝ) < 1) (lower.trans upper)

private theorem minimalDependence :
    ObservationalDependence minimalSignature.{u} minimalReadout := by
  rintro ⟨⟩
  refine ⟨⟨PUnit.{u + 1}, inferInstance⟩, 0, fun _ => 1, ?_⟩
  change (plaquetteSupport (0 : PUnit.{u + 1} → ZMod 2)).card ≠
    (plaquetteSupport (fun _ : PUnit.{u + 1} => (1 : ZMod 2))).card
  simp [plaquetteSupport]

def minimalSource : Registration minimalArena.{u, v}
    (type_of% @strong_coupling_minimal_surface_expansion_bound.{u, v}) where
  actual := minimalReadout
  bridge := Iff.rfl
  variation :=
    ⟨@strong_coupling_minimal_surface_expansion_bound.{u, v}, oneReadout, minimalRejected⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨oneReadout, fun j h => (h (Subsingleton.elim j ())).elim,
        (funext fun e => nomatch e), minimalRejected⟩
    · intro e
      exact nomatch e
  dependence := minimalDependence

def minimalRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@strong_coupling_minimal_surface_expansion_bound.{u, v})
      (Realization minimalSignature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D.minimalUnit
  realizationName := `Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D.minimalSource
  realizationSource := none
  generated := false
  arena := .source ⟨minimalArena.{u, v}⟩
  objectArena := .source ⟨minimalArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimalArena.{u, v} ⟨minimalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minimalSignature
    (fun _ p S => (@plaquetteSupport p.1 p.2 S).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
