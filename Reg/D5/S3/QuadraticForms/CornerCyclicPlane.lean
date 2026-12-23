import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.QuadraticForms.CornerCyclicPlane
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Reg.D5.S3.QuadraticForms.CornerCyclicPlane
open _root_.D5.S3.QuadraticForms.CornerCyclicPlane
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
noncomputable section
universe u

namespace Witness
abbrev F := ZMod 2
abbrev P := ULift.{u} (F × F)
def form : LinearMap.BilinForm F P.{u} :=
  LinearMap.mk₂ F (fun x y : P => x.down.1*y.down.2 + x.down.2*y.down.1)
    (by intro x y z; change (_+_)*_+(_+_)*_=_; ring)
    (by intro c x y; change (c*_)*_+(c*_)*_=c*_; ring)
    (by intro x y z; change _*(_+_)+_*(_+_)=_; ring)
    (by intro c x y; change _*(c*_)+_*(c*_)=c*_; ring)
def rot : P.{u} ≃ₗ[F] P.{u} where
  toFun x := ⟨(x.down.2, x.down.1+x.down.2)⟩
  invFun x := ⟨(x.down.1+x.down.2,x.down.1)⟩
  left_inv := by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv := by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> decide
  map_add' := by intro x y; apply ULift.ext; apply Prod.ext <;> simp; abel
  map_smul' := by intro c x; apply ULift.ext; apply Prod.ext <;> simp [mul_add]
theorem alternating : form.{u}.IsAlt := by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> decide
theorem nonsingular : form.{u}.Nondegenerate := by
  constructor <;> rintro ⟨a,b⟩ h <;> apply ULift.ext <;> apply Prod.ext
  all_goals first | simpa [form] using h (ULift.up (0,1)) | simpa [form] using h (ULift.up (1,0))
theorem invariant : ∀ x y, form.{u} (rot x) (rot y) = form x y := by
  rintro ⟨a,b⟩ ⟨c,d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
theorem period : ∀ x, rot.{u} (rot (rot x)) = x := by
  rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> decide
theorem fixed : ∀ x, rot.{u} x = x → x=0 := by
  rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> decide
end Witness

private abbrev Parameters :=
  Σ V : Type u, Σ a : AddCommGroup V, letI := a
    Σ m : Module (ZMod 2) V, letI := m
      Σ _ : LinearMap.BilinForm (ZMod 2) V, V ≃ₗ[ZMod 2] V

abbrev signature : Signature where
  Params := Parameters.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ZMod 2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p x =>
    letI := p.2.1
    letI := p.2.2.1
    refinement p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  rintro ⟨⟩
  exact ⟨⟨Witness.P, inferInstance, inferInstance, Witness.form, Witness.rot⟩, ULift.up (0,0), ULift.up (1,0), by decide⟩

namespace Polarization

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (T : V ≃ₗ[ZMod 2] V)
    (_halt : B.IsAlt) (_hiso : ∀ x y, B (T x) (T y) = B x y)
    (_hthree : ∀ x, T (T (T x)) = x) (_hfix : ∀ x, T x = x → x = 0) (x y : V),
    refinement B T (x+y) = R.readout () ⟨V, inferInstance, inferInstance, B, T⟩ x + refinement B T y + B x y

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have v := h Witness.form.{u} Witness.rot Witness.alternating Witness.invariant
    Witness.period Witness.fixed (ULift.up (1,0)) (ULift.up (0,0))
  change (1 : ZMod 2) = 0 at v
  exact one_ne_zero v

def evidence : Registration arena.{u} (type_of% (@refinement_add.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@refinement_add.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@refinement_add.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.CornerCyclicPlane.refinement_add.audit
  realizationName := `Reg.D5.S3.QuadraticForms.CornerCyclicPlane.Polarization.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x =>
    letI := p.2.1
    letI := p.2.2.1
    refinement p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.CornerCyclicPlane
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Polarization

namespace Plane

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (T : V ≃ₗ[ZMod 2] V)
    [FiniteDimensional (ZMod 2) V] [Nontrivial V]
    (_halt : B.IsAlt) (_hB : B.Nondegenerate)
    (_hiso : ∀ x y, B (T x) (T y) = B x y)
    (_hthree : ∀ x, T (T (T x)) = x) (_hfix : ∀ x, T x = x → x = 0),
    ∃ x : V, R.readout () ⟨V, inferInstance, inferInstance, B, T⟩ x = 1 ∧
      let W := Submodule.span (ZMod 2) ({x,T x} : Set V)
      Module.finrank (ZMod 2) W = 2 ∧ (B.restrict W).Nondegenerate ∧
      IsCompl W (B.orthogonal W) ∧ (B.restrict (B.orthogonal W)).Nondegenerate ∧
      (∀ z ∈ W, T z ∈ W) ∧ (∀ z ∈ B.orthogonal W, T z ∈ B.orthogonal W)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, impossible, _⟩ := h Witness.form.{u} Witness.rot Witness.alternating
    Witness.nonsingular Witness.invariant Witness.period Witness.fixed
  exact zero_ne_one impossible

def evidence : Registration arena.{u} (type_of% (@split_plane.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@split_plane.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@split_plane.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.CornerCyclicPlane.split_plane.audit
  realizationName := `Reg.D5.S3.QuadraticForms.CornerCyclicPlane.Plane.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x =>
    letI := p.2.1
    letI := p.2.2.1
    refinement p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.CornerCyclicPlane
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Plane

end
end Reg.D5.S3.QuadraticForms.CornerCyclicPlane
