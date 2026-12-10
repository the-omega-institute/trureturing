import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema
import Reg.Support.SingleDependentReadout

/-! Registration of the strict probability readout in the joint lower-tail theorem. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthStrictTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema

namespace Reg.D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema

noncomputable section

abbrev Parameters := Σ d : ℕ, Σ _ : Fin d, ℝ

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun p => Measure (Fin p.1 → ℝ)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e)

def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (i : Fin d) {t c p q : ℝ} {attained : Prop},
    0 < t → t ≤ 1 → c ∈ Icc (1 / (d : ℝ)) 1 →
    _root_.D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema.Boundary d t c p q attained →
    IsLeast (Values i (fun μ => R.readout () ⟨d, i, t⟩ μ) c) p ∧
    IsGLB (Values i (fun μ => tail μ i t) c) q ∧
    (IsLeast (Values i (fun μ => tail μ i t) c) q ↔ attained)

private theorem constantOne_fails : ¬ arena.Law constantOne := by
  intro h
  have hterm := _root_.D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema.Boundary.terminal
    (d := 1) (c := 1) (t := 1) rfl
  have hbest := (h (0 : Fin 1) (by norm_num) le_rfl (by norm_num) hterm).1
  obtain ⟨μ, _, _, h₂⟩ := hbest.1
  change (1 : ℝ) = 0 at h₂
  norm_num at h₂

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let i : Fin 2 := 0
  obtain ⟨a, b, w, _, _, _, _, _, _, hu⟩ := uniform_strict_orbit i (1 / 2)
  obtain ⟨a', b', w', _, _, _, _, _, _, ha⟩ :=
    mean_strict_orbits i (by decide) (c := 1) (by norm_num)
  refine ⟨⟨2, i, 1 / 2⟩, orbitMix (rootProfile a) (rootProfile b) w,
    orbitMix (rootProfile a') (rootProfile b') w', ?_⟩
  cases role
  change strictTail _ i (1 / 2) ≠ strictTail _ i (1 / 2)
  have hu' : strictTail (orbitMix (rootProfile a) (rootProfile b) w) i (1 / 2) = 0 := by
    simpa using hu
  rw [hu']
  have ha' : strictTail (orbitMix (rootProfile a') (rootProfile b') w') i (1 / 2) = 1 / 2 := by
    convert ha using 1 <;> norm_num
  rw [ha']
  norm_num

def family : Registration arena (type_of% @sharp_lower_tails) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_lower_tails, constantOne, constantOne_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    constantOne constantOne_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_lower_tails) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema.sharp_lower_tails
      "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "fn", "arg", "body"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev boundarySignature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℕ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ → Prop → Prop)

private theorem terminalStrictValue {p q : ℝ} {attained : Prop}
    (h : Boundary 1 1 1 p q attained) : p = 0 := by
  cases h <;> norm_num at *

private theorem boundaryDependence : ObservationalDependence boundarySignature
    (realize boundarySignature (fun _ p x => Boundary p.1 p.2.1 p.2.2 x) (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨1, 1, 1⟩, 0, 1, ?_⟩
  intro he
  have ht : Boundary 1 1 1 0 (if (1 : ℝ) < 1 then 0 else 1 / ((1 : ℕ) : ℝ)) True :=
    Boundary.terminal (d := 1) (c := 1) rfl
  have hx : Boundary 1 1 1 1 (if (1 : ℝ) < 1 then 0 else 1 / ((1 : ℕ) : ℝ)) True :=
    (congrFun (congrFun he _) _).mp ht
  exact one_ne_zero (terminalStrictValue hx)

namespace boundary_exists

abbrev arena : Arena where
  signature := boundarySignature
  Law R := ∀ {d : ℕ} (_i : Fin d) {t c : ℝ} (_ht₁ : t ≤ 1)
    (_hc : c ∈ Icc (1 / (d : ℝ)) 1),
    ∃ (p q : ℝ) (attained : Prop), R.readout () ⟨d, t, c⟩ p q attained

private def rejected : Realization boundarySignature :=
  realize boundarySignature (fun _ _ _ _ _ => False) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, hf⟩ := h (0 : Fin 1) (t := 1) (c := 1) le_rfl (by norm_num)
  exact hf

def family : Registration arena (type_of% @boundary_exists) where
  actual := realize boundarySignature (fun _ p x => Boundary p.1 p.2.1 p.2.2 x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@boundary_exists, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := boundaryDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@boundary_exists) (Realization boundarySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema.boundary_exists.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema.boundary_exists.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundarySignature (fun _ p x => Boundary p.1 p.2.1 p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body",
        "fn", "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end boundary_exists

end

end Reg.D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema
