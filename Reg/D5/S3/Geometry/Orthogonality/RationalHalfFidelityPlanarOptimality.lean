import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality

/-! Audit the planar probe law against the readings of the actual rational matrix. -/

namespace Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality

open _root_.D5.S3.Geometry.Orthogonality.RationalHalfFidelity
open _root_.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix

private abbrev signature : Signature where
  Params := Unit
  State _ := Matrix (Fin 2) (Fin 2) ℚ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := (Fin 2 → ℚ) → ℚ × ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ => quadraticProbe (ι := Fin 2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := PlanarProbeLaw (R.readout () ())

/-- Erasure makes every input pass, contradicting the failure required even for the empty family. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨A, _, _, x, _, fails⟩ :=
    h.2.1 0 (by decide) Fin.elim0 ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact fails (by simp [HalfAt, erased, realize])

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro same
  have overlap := congrArg Prod.fst (congrFun same ![1, 0])
  change (quadraticProbe (0 : Matrix (Fin 2) (Fin 2) ℚ) ![1, 0]).1 =
    (quadraticProbe (1 : Matrix (Fin 2) (Fin 2) ℚ) ![1, 0]).1 at overlap
  norm_num [quadraticProbe, dotProduct, Fin.sum_univ_two] at overlap

def family : Registration arena (type_of% optimality) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨optimality, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, erased_fails⟩
      · intro j different
        exact (different (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    optimality (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality.optimality.audit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => quadraticProbe (ι := Fin 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality
