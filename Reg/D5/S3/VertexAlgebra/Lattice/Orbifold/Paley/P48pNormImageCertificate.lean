import Batteries.Tactic.OpenPrivate
import D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound audit of the integral cyclic norm on rows. -/

namespace Reg.D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate

open _root_.D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open private normMatrix norm00_ne_zero from
  D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate

private abbrev Row := Fin 48 → ℤ
local notation "A" => p48pOrderThree
local notation "N" => (1 + A + A ^ 2)

abbrev signature : Signature where
  Params := Unit
  State _ := Row
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Row
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => Matrix.vecMul x N) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ v : Row, Matrix.vecMul v A = v ↔ ∃ x : Row, R.readout () () x = v

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨x, hx⟩ := (h 0).mp (Matrix.zero_vecMul A)
  exact one_ne_zero (congrFun hx 0)

set_option maxRecDepth 4096 in
def family : Registration arena (type_of% p48pOrderThree_fixed_is_norm_image) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨p48pOrderThree_fixed_is_norm_image, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨(), 0, Pi.single 0 1, ?_⟩
    change Matrix.vecMul 0 N ≠ Matrix.vecMul (Pi.single 0 1) N
    rw [Matrix.zero_vecMul, Matrix.single_one_vecMul]
    intro h
    have h₀ := (congrFun h 0).symm
    change normMatrix 0 0 = 0 at h₀
    exact norm00_ne_zero h₀

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      p48pOrderThree_fixed_is_norm_image (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate.p48pOrderThree_fixed_is_norm_image.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Matrix.vecMul x N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate
