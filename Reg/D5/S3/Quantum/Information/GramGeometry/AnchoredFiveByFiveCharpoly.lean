import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.RealFiveByFiveAnchor.Factor
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2048

open Matrix Polynomial
open scoped BigOperators Classical

namespace Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly
  (ordered_gram_anchored_charpoly)
open _root_.Reg.Support
open _root_.Reg.Support.RealFiveByFiveAnchor

noncomputable section
universe u

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Unit (fun _ => Gram) (fun _ => Polynomial ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.charpoly) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ {ρ : Type u} [Fintype ρ] (G : Factor ρ) (v : Joint → ℝ)
    (_hv : v ⬝ᵥ v = 1) (_heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (_hflat : ∀ x y : Input → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2 ∧ model.readout () () (Gᵀ * G) =
      X^14 * (X - C 5) * (X - C 2)^4 * (X - C (2-q))^3 * (X - C (2+q))^3

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨_, ρ, ft, G, v, _, _, _, _, _, hv, heigen, hflat⟩ := exists_maximal_factor.{u}
  obtain ⟨q, hq0, hq2, h⟩ := @law ρ ft G v hv heigen hflat
  change (0 : Polynomial ℝ) = _ at h
  have he := congrArg (Polynomial.eval (6 : ℝ)) h
  simp only [eval_zero, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at he
  have hpos : 0 < (6 : ℝ)^14 * (6 - 5) * (6 - 2)^4 *
      (6 - (2 - q))^3 * (6 - (2 + q))^3 := by
    have hl : 0 < 6 - (2 - q) := by linarith
    have hr : 0 < 6 - (2 + q) := by linarith
    positivity
  exact (ne_of_gt hpos) he.symm

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 0, ?_⟩
  dsimp only [actual, realize]
  change (1 : Gram).charpoly ≠ (0 : Gram).charpoly
  intro h
  have he := congrArg (Polynomial.eval (0 : ℝ)) h
  have hp : (1 : Gram).charpoly.eval 0 = (-1 : ℝ)^25 := by
    rw [Matrix.charpoly_one]
    norm_num
  rw [hp, Matrix.charpoly_zero] at he
  norm_num at he

def source : Registration arena.{u} (type_of% @ordered_gram_anchored_charpoly.{u}) where
  actual := actual
  bridge := by
    dsimp only [arena, actual, realize]
    constructor
    · intro h ρ ft G v hv heigen hflat
      obtain ⟨q, hq0, hq2, hq⟩ := @h ρ ft G v hv heigen hflat
      refine ⟨q, hq0, hq2, ?_⟩
      exact hq
    · intro h ρ ft G v hv heigen hflat
      obtain ⟨q, hq0, hq2, hq⟩ := @h ρ ft G v hv heigen hflat
      refine ⟨q, hq0, hq2, ?_⟩
      exact hq
  variation := by
    refine ⟨?_, rejected, rejects_zero⟩
    intro ρ ft G v hv heigen hflat
    obtain ⟨q, hq0, hq2, hq⟩ := @ordered_gram_anchored_charpoly.{u} ρ ft G v hv heigen hflat
    refine ⟨q, hq0, hq2, ?_⟩
    dsimp only [actual, realize]
    exact hq
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_gram_anchored_charpoly.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly.ordered_gram_anchored_charpoly.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.charpoly) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      stateOperand := none
      functionOperand := true
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly
