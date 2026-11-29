import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of rectangular and inclusion-minimal filling cardinalities. -/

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

private theorem rectangle_minimal {d : ℕ} {w : Fin d → ℕ} (r : Rectangle w) :
    r.filling ∈ minimalFillings (incidence w) r.perimeter := by
  obtain ⟨boundary, card, lower⟩ := rectangle_filling_minimum_area r
  simp only [minimalFillings, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · simpa only [fillings, Finset.mem_filter, Finset.mem_univ, true_and] using boundary
  intro T hT hsub
  have hboundary : (incidence w)ᵀ *ᵥ T = r.perimeter := by
    simpa only [fillings, Finset.mem_filter, Finset.mem_univ, true_and] using hT
  have hcard : (plaquetteSupport r.filling).card ≤ (plaquetteSupport T).card := by
    rw [card]
    exact lower T hboundary
  exact (Finset.eq_of_subset_of_card_le hsub hcard).ge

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

private def minimalReadout : Realization signature :=
  realize signature (fun _ _ S => (plaquetteSupport S).card) (fun e => nomatch e)

private abbrev minimalArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {w : Fin d → ℕ} (r : Rectangle w),
    (∀ S ∈ minimalFillings (incidence w) r.perimeter,
      r.width * r.height ≤ R.readout () ⟨d, w⟩ S) ∧
      (∀ {β : ℝ}, 0 ≤ β →
        0 ≤ wilsonExpectation (incidence w) β r.perimeter ∧
          wilsonExpectation (incidence w) β r.perimeter ≤
            disjointFillingSum (incidence w) (Real.tanh β) r.perimeter /
              surfaceSum (incidence w) (Real.tanh β) 0 ∧
          disjointFillingSum (incidence w) (Real.tanh β) r.perimeter /
              surfaceSum (incidence w) (Real.tanh β) 0 ≤
            ∑ S ∈ minimalFillings (incidence w) r.perimeter,
              Real.tanh β ^ (plaquetteSupport S).card)

private theorem rejectedAtPositiveArea {d : ℕ} {w : Fin d → ℕ} (r : Rectangle w)
    (harea : 0 < r.width * r.height) (h : minimalArena.Law zeroReadout) : False := by
  have hcard := (h r).1 r.filling (rectangle_minimal r)
  change r.width * r.height ≤ 0 at hcard
  exact (Nat.not_le_of_gt harea) hcard

private theorem minimalRejected : ¬ minimalArena.Law zeroReadout :=
  rejectedAtPositiveArea unitRectangle (by decide)

private theorem minimalDependence : ObservationalDependence signature minimalReadout := by
  rintro ⟨⟩
  refine ⟨⟨4, unitBox⟩, 0, unitRectangle.filling, ?_⟩
  change (plaquetteSupport (0 : Plaquette unitBox → ZMod 2)).card ≠
    (plaquetteSupport unitRectangle.filling).card
  rw [unitRectangle_card]
  simp [plaquetteSupport]

def minimalSource : Registration minimalArena
    (type_of% @strong_coupling_minimal_surface_expansion_bound) where
  actual := minimalReadout
  bridge := Iff.rfl
  variation :=
    ⟨@strong_coupling_minimal_surface_expansion_bound, zeroReadout, minimalRejected⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity minimalArena.Law minimalReadout zeroReadout
      minimalRejected
  dependence := minimalDependence

def minimalRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@strong_coupling_minimal_surface_expansion_bound) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D.minimalUnit
  realizationName := `Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D.minimalSource
  realizationSource := none
  generated := false
  arena := .source ⟨minimalArena⟩
  objectArena := .source ⟨minimalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimalArena ⟨minimalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ S => (plaquetteSupport S).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
