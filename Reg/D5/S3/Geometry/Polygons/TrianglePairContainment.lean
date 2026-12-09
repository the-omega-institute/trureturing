import D5.S3.Geometry.Polygons.TrianglePairContainment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Geometry.Polygons.TrianglePairContainment

open Complex LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Polygons.TrianglePairContainment (exists_generalPosition_exact_pair_intersections)

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Set ℂ) (fun _ => Set ℂ)

def actual : Realization signature :=
  realize signature
    (fun _ _ s => convexHull ℝ s)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.unusedVariables false in
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x y z : ℂ} (hnc : ¬ Collinear ℝ ({x, y, z} : Set ℂ)) (n : ℕ) (_hn : 2 ≤ n),
    ∃ p : Fin n → ℂ, Function.Injective p ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({p i, p j, p k} : Set ℂ)) ∧
      (∀ i j : Fin n, i ≠ j → ∀ d ∈ ({y - x, z - y, x - z} : Set ℂ),
        ∀ r : ℝ, p j - p i ≠ r • d) ∧
      (∀ i j : Fin n, i ≠ j →
        ∃ (scale : ℝ) (turn : Circle) (offset : ℂ), 0 < scale ∧
          Set.range p ∩
            ((fun w => rotation turn (scale • w) + offset) ''
              R.readout () () {x, y, z}) = {p i, p j})

abbrev sourceStatement := type_of% (@exists_generalPosition_exact_pair_intersections)

private theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private theorem standard_triangle : ¬ Collinear ℝ ({0, 1, I} : Set ℂ) := by
  intro h
  have hline := h.mem_affineSpan_of_mem_of_ne
    (p₁ := (0 : ℂ)) (p₂ := 1) (p₃ := I)
    (by simp) (by simp) (by simp) zero_ne_one
  rw [← vsub_vadd I (0 : ℂ), vadd_left_mem_affineSpan_pair] at hline
  obtain ⟨r, hr⟩ := hline
  simpa [vsub_eq_sub, Complex.smul_im] using congrArg Complex.im hr

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p, _, _, _, hpairs⟩ := h standard_triangle 2 (by decide)
  obtain ⟨scale, turn, offset, _, heq⟩ := hpairs 0 1 (by decide)
  have hmem : p 0 ∈ ({p 0, p 1} : Set ℂ) := by simp
  rw [← heq] at hmem
  simp [rejected, realize] at hmem

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), {0}, {1}, ?_⟩
  change convexHull ℝ ({0} : Set ℂ) ≠ convexHull ℝ ({1} : Set ℂ)
  simp [convexHull_singleton]

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp @exists_generalPosition_exact_pair_intersections, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@exists_generalPosition_exact_pair_intersections) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Polygons.TrianglePairContainment.exists_generalPosition_exact_pair_intersections.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.TrianglePairContainment.family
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
    (fun _ _ s => convexHull ℝ s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.TrianglePairContainment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "body", "body", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end
end Reg.D5.S3.Geometry.Polygons.TrianglePairContainment
