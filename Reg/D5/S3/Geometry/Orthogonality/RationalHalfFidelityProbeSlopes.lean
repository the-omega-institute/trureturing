import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes

/-! Source audit of the two-slope criterion on the actual rational matrix. -/

namespace Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes

open _root_.D5.S3.Geometry.Orthogonality.RationalHalfFidelity
open _root_.D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Σ ι : Type, Fintype ι
  State p := Matrix p.1 p.1 ℚ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := (p.1 → ℚ) → ℚ × ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p => @quadraticProbe p.1 p.2) (fun e => nomatch e)

-- Every sampled input is supported on at most two coordinates.
private def supportedOnPair {ι : Type} (x : ι → ℚ) : Prop :=
  ∃ i j, ∀ k, k ≠ i → k ≠ j → x k = 0

/-- Erase the sampled readings, retaining the true readout away from the sample support. -/
private noncomputable def erased : Realization signature := by
  classical
  exact realize signature (fun _ p A x =>
    if supportedOnPair x then (0, 0) else @quadraticProbe p.1 p.2 A x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type} [f : Fintype ι] [DecidableEq ι],
    ProbeSlopeLaw (R.readout () ⟨ι, f⟩)

private theorem erased_fails : ¬ arena.Law erased := by
  have pass (x : Fin 3 → ℚ) (hx : supportedOnPair x) :
      HalfAt (erased.readout () ⟨Fin 3, inferInstance⟩ 1) x := by
    simp [HalfAt, erased, realize, hx]
  intro law
  have all := ((law (ι := Fin 3)).2 1 0 (Equiv.refl _)).mp
    ⟨fun i => pass _ ⟨i, i, by simp +contextual⟩,
      fun i j _ t _ => pass _ ⟨i, j, by simp +contextual⟩⟩
  let x : Fin 3 → ℚ := fun _ => 1
  have outside : ¬ supportedOnPair x := by
    rintro ⟨i, j, h⟩
    have missing : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hki, hkj⟩ := missing i j
    simpa [x] using h k hki hkj
  have impossible := all x
  have dimension : Fintype.card (⟨Fin 3, inferInstance⟩ : signature.Params).1 = 3 :=
    Fintype.card_fin 3
  norm_num [HalfAt, erased, realize, outside, quadraticProbe, dotProduct,
    x, dimension] at impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Fin 1, inferInstance⟩, 0, 1, ?_⟩
  intro h
  have e := congrArg Prod.fst (congrFun h (fun _ => 1))
  change (quadraticProbe (0 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 1)).1 =
    (quadraticProbe (1 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 1)).1 at e
  simp [quadraticProbe, dotProduct] at e

def family : Registration arena (type_of% @finite_test) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_test, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, erased_fails⟩
      · intro j hij
        exact (hij (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_test) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes.finite_test.audit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => @quadraticProbe p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes
