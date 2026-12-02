import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution
import Reg.Support.UniverseSingleReadout

/-! The singleton input of a mapped exchange tuple. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution

universe u v

abbrev Parameters :=
  Σ (V : Type u) (m q r : ℕ) (_ : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) (_ : V), Fin r → V

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => p.1)
    (fun p => Fin p.2.1 → p.1)

def actual : Realization signature.{u} :=
  realize signature
    (fun _ p v => exchangeTuple p.2.2.2.2.1 p.2.2.2.2.2.1 v p.2.2.2.2.2.2)
    (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ _ => p.2.2.2.2.2.1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {W : Type v} {m q r : ℕ}
    (e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) (x y : V) (z : Fin r → V) (b : V → W),
    b ∘ R.readout () ⟨V, m, q, r, e, x, z⟩ y = exchangeTuple e (b x) (b y) (b ∘ z)

private def split : Fin 1 ≃ Fin 0 ⊕ (Unit ⊕ Fin 0) where
  toFun _ := .inr (.inl ())
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv
    | .inr (.inl ()) => rfl
    | .inr (.inr i) => i.elim0
    | .inl i => i.elim0

private theorem rejected_law : ¬ arena.{u,v}.Law rejected.{u} := by
  intro law
  let b (x : ULift.{u} Bool) : ULift.{v} Bool := ⟨x.down⟩
  have h := law split (ULift.up false) (ULift.up true) Fin.elim0 b
  have impossible : false = true := congrArg ULift.down (congrFun h 0)
  exact Bool.false_ne_true impossible

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  refine ⟨⟨ULift.{u} Bool, 1, 0, 0, split, ULift.up false, Fin.elim0⟩,
    ULift.up false, ULift.up true, ?_⟩
  intro h
  have impossible : false = true := congrArg ULift.down (congrFun h 0)
  exact Bool.false_ne_true impossible

def family : Registration arena.{u,v} (type_of% @comp_exchangeTuple.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@comp_exchangeTuple.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@comp_exchangeTuple.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution.comp_exchangeTuple.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution
