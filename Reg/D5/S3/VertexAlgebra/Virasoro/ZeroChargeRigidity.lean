import D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped InnerProductSpace

noncomputable section
universe u

namespace Reg.D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity

abbrev signature : Signature where
  Params := Type u
  State V := V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ V := V → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def equalReadout : Realization signature.{u} :=
  realize _ (fun _ _ x y => x = y) (fun e => nomatch e)

def falseReadout : Realization signature.{u} :=
  realize _ (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : ℤ → Module.End ℂ V)
    (adj : ∀ (n : ℤ) (u v : V), ⟪D n u, v⟫_ℂ = ⟪u, D (-n) v⟫_ℂ)
    (bracket : ∀ (i j : ℤ) (u : V),
      D i (D j u) - D j (D i u) = ((i - j : ℤ) : ℂ) • D (i + j) u)
    (truncation : ∀ u : V, ∃ N : ℤ, ∀ n : ℤ, N ≤ n → D n u = 0),
    ∀ (n : ℤ) (u : V), r.readout () V (D n u) 0

theorem source_bridge :
    (type_of% (@D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity.modes_vanish.{u})) ↔
      arena.{u}.Law equalReadout := Iff.rfl

private theorem actual_law : arena.{u}.Law equalReadout :=
  @D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity.modes_vanish.{u}

private theorem rejected_law : ¬ arena.{u}.Law falseReadout := by
  intro h
  exact @h PUnit inferInstance inferInstance (fun _ => 0)
    (by intros; simp) (by intros; simp) (by intro v; exact ⟨0, by intros; rfl⟩)
    0 PUnit.unit

def family : Registration arena.{u}
    (type_of% (@D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity.modes_vanish.{u})) where
  actual := equalReadout
  bridge := source_bridge
  variation := ⟨actual_law, falseReadout, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨falseReadout, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      cases e
  dependence := by
    intro i
    refine ⟨ULift.{u} ℂ, ULift.up 0, ULift.up 1, ?_⟩
    intro h
    have bad : (ULift.up (1 : ℂ) : ULift.{u} ℂ) = ULift.up 0 :=
      Eq.mp (congrFun h (ULift.up 0)) rfl
    exact one_ne_zero (congrArg ULift.down bad)

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity.modes_vanish.{u})
    (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature equalReadout.readout equalReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity
