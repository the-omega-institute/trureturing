import D5.S3.LinearAlgebra.Matrix.AdinkraPrism
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

noncomputable section

set_option maxRecDepth 2048
universe u_1 u_2

namespace Reg.D5.S3.LinearAlgebra.Matrix.AdinkraPrism

open LeanInformationAudit Polynomial _root_.Matrix _root_.AdinkraPrism
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace example_rank_zero

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := a.readout () () ((modTwo 0).mapMatrix exampleMatrix) = 4

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ M => M.rank

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  exact (by decide : ¬ (0 : Nat) = 4)

def family : Registration arena (type_of% (@_root_.AdinkraPrism.example_rank_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrism.example_rank_zero, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)), 1, ?_⟩
    change (0 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)).rank ≠ (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)).rank
    rw [Matrix.rank_zero, Matrix.rank_one]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrism.example_rank_zero) (Realization signature) Type Unit where
  unitName := `AdinkraPrism.example_rank_zero.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.AdinkraPrism.example_rank_zero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => M.rank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.AdinkraPrism
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end example_rank_zero

namespace example_rank_one

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := a.readout () () ((modTwo 1).mapMatrix exampleMatrix) = 8

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ M => M.rank

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  exact (by decide : ¬ (0 : Nat) = 8)

def family : Registration arena (type_of% (@_root_.AdinkraPrism.example_rank_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrism.example_rank_one, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)), 1, ?_⟩
    change (0 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)).rank ≠ (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (ZMod 2)).rank
    rw [Matrix.rank_zero, Matrix.rank_one]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrism.example_rank_one) (Realization signature) Type Unit where
  unitName := `AdinkraPrism.example_rank_one.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.AdinkraPrism.example_rank_one.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => M.rank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.AdinkraPrism
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end example_rank_one

namespace example_det

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Polynomial ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Polynomial ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := exampleMatrix.det = a.readout () () (C (8 : ℤ) * X + C (12 : ℤ))

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ z => z ^ (8 : Nat)

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have e := congrArg (Polynomial.eval 0) (AdinkraPrism.example_det.symm.trans h)
  change Polynomial.eval 0 ((C (8 : ℤ) * X + C (12 : ℤ)) ^ 8) = Polynomial.eval 0 0 at e
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, eval_zero] at e
  norm_num at e

def family : Registration arena (type_of% (@_root_.AdinkraPrism.example_det)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrism.example_det, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℤ[X]) ^ 8 ≠ (1 : ℤ[X]) ^ 8
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrism.example_det) (Realization signature) Type Unit where
  unitName := `AdinkraPrism.example_det.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.AdinkraPrism.example_det.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z ^ (8 : Nat)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.AdinkraPrism
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end example_det

namespace det_prism

private abbrev signature : Signature where
  Params := Σ ι : Type u_1, Fintype ι
  State := fun _ => Polynomial ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Polynomial ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature.{u_1}
  Law a := ∀ {ι : Type u_1} [f : Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (q : ℤ),
    A * A = q • (1 : Matrix ι ι ℤ) →
    (prism A q).det = a.readout () ⟨ι, f⟩ (C (2 * q) * X + C (q * (q - 1)))

private def observe : ∀ role p, signature.{u_1}.State p → signature.{u_1}.Output role p :=
  fun _ p z => z ^ @Fintype.card p.1 p.2

private def actual : Realization signature.{u_1} :=
  realize signature.{u_1} observe (fun e => nomatch e)

private def rejected : Realization signature.{u_1} :=
  realize signature.{u_1} (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.{u_1}.Law rejected.{u_1} := by
  intro h
  have he := @h (ULift.{u_1} (Fin 0)) inferInstance inferInstance 0 0 (by simp)
  have hs := AdinkraPrism.det_prism (0 : Matrix (ULift.{u_1} (Fin 0)) _ ℤ) 0 (by simp)
  rw [hs] at he
  change (C (2 * (0 : ℤ)) * X + C (0 * (0 - 1))) ^ Fintype.card (ULift.{u_1} (Fin 0)) = 0 at he
  simp at he

def family : Registration arena.{u_1} (type_of% (@_root_.AdinkraPrism.det_prism.{u_1})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrism.det_prism, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let J := ULift.{u_1} (Fin 1)
    refine ⟨⟨J, inferInstance⟩, 0, 1, ?_⟩
    change (0 : ℤ[X]) ^ Fintype.card J ≠ (1 : ℤ[X]) ^ Fintype.card J
    simp [J]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrism.det_prism.{u_1}) (Realization signature.{u_1}) Type Unit where
  unitName := `AdinkraPrism.det_prism.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.AdinkraPrism.det_prism.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u_1}⟩
  objectArena := .source ⟨arena.{u_1}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u_1} ⟨family.{u_1}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u_1} (fun _ p z => z ^ @Fintype.card p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.AdinkraPrism
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end det_prism

end Reg.D5.S3.LinearAlgebra.Matrix.AdinkraPrism
