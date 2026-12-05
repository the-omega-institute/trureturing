import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.CopsAndRobbers.FourCliqueCounting

open Filter LeanInformationAudit
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.CopsAndRobbers.FourCliqueCounting

open ClowZaguia

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev LabeledGraphs (n : ℕ) := {G : SimpleGraph (Fin n) // FourClique G}

def actual : Realization signature :=
  realize signature (fun _ _ n => fraction (LabeledGraphs n) (fun G => FourCopException G.val))
    (fun a => nomatch a)

def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (fun n => R.readout () () n) atTop (𝓝 0)

private theorem rejects_constant_one : ¬ arena.Law constantOne := by
  intro h
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hOne h)

private theorem readout_zero : actual.readout () () 0 = 1 := by
  have bad (G : LabeledGraphs 0) : FourCopException G.val := by
    refine Or.inl (fun h => ?_)
    exact h.nonempty.elim Fin.elim0
  let e : {G : LabeledGraphs 0 // FourCopException G.val} ≃ LabeledGraphs 0 := {
    toFun := Subtype.val
    invFun G := ⟨G, bad G⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have : Nonempty (LabeledGraphs 0) :=
    ⟨⟨⊤, Fin.elim0, fun u => u.elim0⟩⟩
  change ((Nat.card {G : LabeledGraphs 0 // FourCopException G.val} : ℕ) : ℝ) / _ = 1
  rw [Nat.card_congr e, div_self]
  exact_mod_cast (Nat.card_pos (α := LabeledGraphs 0)).ne'

private theorem actual_depends : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 0, ?_⟩
  by_contra! constant
  have hOne : (fun n => actual.readout () () n) = fun _ : ℕ => (1 : ℝ) := by
    funext n
    exact (constant n).symm.trans readout_zero
  have h := typical_four
  change Tendsto (fun n => actual.readout () () n) atTop (𝓝 0) at h
  rw [hOne] at h
  exact rejects_constant_one h

def source_registration : Registration arena (type_of% (@typical_four)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨typical_four, constantOne, rejects_constant_one⟩
  sensitivity := by
    refine ⟨fun i => ⟨constantOne, ?_, rfl, rejects_constant_one⟩, fun a => nomatch a⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  dependence := actual_depends

def registration :
    Contract.Registration.{0,0,1,0,0,0,0,0,0,0,0,0}
      (@typical_four) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``typical_four "__information_unit"
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => fraction (LabeledGraphs n) (fun G => FourCopException G.val)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CopsAndRobbers.FourCliqueCounting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.CopsAndRobbers.FourCliqueCounting
