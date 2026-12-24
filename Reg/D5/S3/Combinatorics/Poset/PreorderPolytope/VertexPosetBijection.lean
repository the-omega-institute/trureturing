import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection

/-! The vertex-to-poset map is the observation used by the left inverse law. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection

open LeanInformationAudit
open ClarkeDavisHigashitani
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature.{0, 0, 0, 1, 0} where
  Params := ℕ
  State := Vertices
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ n := Quotient (RemarkPoset.orderIsoSetoid n)
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ x => vertexToPoset x) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, Function.LeftInverse (@posetToVertex n) (R.readout () n) ∧
    Function.RightInverse (@posetToVertex n) (@vertexToPoset n)

private noncomputable def emptyChain (n : ℕ) : Vertices n :=
  movesToVertex ⟨[], trivial⟩

private noncomputable def oneUpper : Vertices 1 :=
  decodeVertex ⟨[.U], rfl, rfl⟩

private theorem emptyChain_ne_oneUpper : emptyChain 1 ≠ oneUpper := by
  intro h
  have hblank : emptyChain 1 = decodeVertex ⟨[.B], rfl, rfl⟩ := rfl
  rw [hblank, oneUpper] at h
  have hw := (vertexWordEquiv 1).symm.injective h
  have hletters := congrArg (fun w : Words 1 => w.val) hw
  cases hletters

private noncomputable def rejected : Realization signature :=
  realize signature (fun _ n _ => vertexToPoset (emptyChain n)) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := (h 1).1 (emptyChain 1)
  have h₁ := (h 1).1 oneUpper
  exact emptyChain_ne_oneUpper (h₀.symm.trans h₁)

private theorem source_bridge : (type_of% (@vertexPoset_inverse)) ↔ arena.Law actual :=
  Iff.rfl

noncomputable def family : Registration arena (type_of% (@vertexPoset_inverse)) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp vertexPoset_inverse, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro role
    cases role
    exact ⟨1, emptyChain 1, oneUpper, fun h =>
      emptyChain_ne_oneUpper ((vertexPosetEquiv 1).injective h)⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 1, 0, 0}
    (@vertexPoset_inverse) (Realization signature) Unit Unit where
  unitName := `ClarkeDavisHigashitani.vertexPoset_inverse.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => vertexToPoset x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection
