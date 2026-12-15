import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.SetTheory.Cardinal.NatCard
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

/-! Replacing the partition coefficients by zero would identify a leaf and a binary fork. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

private structure ForkVertex where
  index : Fin 3
  deriving DecidableEq

private def forkEquiv : Fin 3 ≃ ForkVertex :=
  ⟨ForkVertex.mk,ForkVertex.index,fun _ => rfl,fun _ => rfl⟩

instance : Fintype ForkVertex := Fintype.ofEquiv (Fin 3) forkEquiv

private def forkRoot : ForkVertex := ⟨0⟩

instance : PartialOrder ForkVertex where
  le a b := a = forkRoot ∨ a = b
  lt a b := a = forkRoot ∧ b ≠ forkRoot
  lt_iff_le_not_ge := by
    intro a b
    grind
  le_refl a := Or.inr rfl
  le_trans := by
    intro a b c hab hbc
    rcases hab with h | rfl
    · exact Or.inl h
    · exact hbc
  le_antisymm := by
    intro a b hab hba
    rcases hab with ha | h
    · rcases hba with hb | h
      · exact ha.trans hb.symm
      · exact h.symm
    · exact h

private theorem leafTree : BinaryRooted (Fin 1) := by
  have hgraph : SimpleGraph.hasse (Fin 1) = SimpleGraph.starGraph (0 : Fin 1) := by
    ext a b
    have he : a = b := Subsingleton.elim _ _
    subst b
    simp
  refine ⟨hgraph ▸ SimpleGraph.isTree_starGraph (0 : Fin 1), ?_, ?_⟩
  · exact ⟨0,fun _ h => h.ne (Subsingleton.elim _ _),fun _ _ => Subsingleton.elim _ _⟩
  · intro x
    left
    have : IsEmpty {y : Fin 1 // x ⋖ y} := ⟨fun y => y.2.lt.ne (Subsingleton.elim _ _)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem star_lt {a b : ForkVertex} : a < b ↔ a = forkRoot ∧ b ≠ forkRoot := by
  rfl

private theorem star_cover {a b : ForkVertex} : a ⋖ b ↔ a = forkRoot ∧ b ≠ forkRoot := by
  rw [covBy_iff_target,star_lt]
  refine and_iff_left_of_imp fun _ ⟨c,hac,hcb⟩ => ?_
  exact (star_lt.mp hac).2 (star_lt.mp hcb).1

private theorem starTree : BinaryRooted ForkVertex := by
  have hgraph : SimpleGraph.hasse ForkVertex = SimpleGraph.starGraph forkRoot := by
    ext a b
    change (a ⋖ b ∨ b ⋖ a) ↔ _
    rw [star_cover,star_cover,SimpleGraph.starGraph_adj]
    grind
  refine ⟨hgraph ▸ SimpleGraph.isTree_starGraph forkRoot, ?_, ?_⟩
  · refine ⟨forkRoot,fun a ha => (star_lt.mp ha).2 rfl,?_⟩
    intro x hx
    by_contra hne
    exact hx forkRoot (star_lt.mpr ⟨rfl,hne⟩)
  · intro x
    by_cases hx : x = forkRoot
    · right
      subst x
      have e : {y : ForkVertex // forkRoot ⋖ y} ≃ {y : ForkVertex // y ≠ forkRoot} :=
        Equiv.subtypeEquivRight (fun y => star_cover.trans (by simp))
      rw [Nat.card_congr e,Nat.card_eq_fintype_card]
      decide
    · left
      have : IsEmpty {y : ForkVertex // x ⋖ y} := ⟨fun y => hx (star_cover.mp y.2).1⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private noncomputable def leafLabel := Fintype.equivFin (Fin 1)

private noncomputable def starLabel := Fintype.equivFin ForkVertex

private theorem fork_card : Fintype.card ForkVertex = 3 := by
  rw [← Fintype.card_congr forkEquiv, Fintype.card_fin]

private theorem leafCoefficient :
    partitionCount leafLabel (Finsupp.single 0 1) = 1 := by
  unfold partitionCount
  rw [← target_card_eq]
  apply Nat.card_eq_one_iff_exists.mpr
  have hw : weight (fun _ : Fin 1 => 0) = Finsupp.single 0 1 := by simp [weight]
  have hv : Valid leafLabel (fun _ => 0) := by
    intro a b h
    exact False.elim (h.1.ne (Subsingleton.elim _ _))
  refine ⟨⟨fun _ => 0,hv,hw⟩,fun a => ?_⟩
  apply Subtype.ext
  funext x
  have hs := mem_weight_support a.1 x
  rw [a.2.2] at hs
  simpa using hs

private theorem starCoefficient :
    partitionCount starLabel (Finsupp.single 0 1) = 0 := by
  unfold partitionCount
  rw [← target_card_eq]
  have : IsEmpty (Assignments starLabel (Finsupp.single 0 1)) :=
    ⟨fun a => by
      have h := weight_degree a.1
      rw [a.2.2] at h
      simp [fork_card] at h⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)


open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private structure LabeledOrder where
  carrier : Type
  fintype : Fintype carrier
  order : PartialOrder carrier
  label : carrier ≃ Fin (@Fintype.card carrier fintype)

private abbrev signature : Signature where
  Params := Unit
  State _ := LabeledOrder
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := (ℕ →₀ ℕ) → ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ x => @partitionCount x.carrier x.fintype x.order x.label)
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {P Q : Type} [fP : Fintype P] [fQ : Fintype Q]
    [oP : PartialOrder P] [oQ : PartialOrder Q]
    (ω : P ≃ Fin (Fintype.card P)) (η : Q ≃ Fin (Fintype.card Q)),
    BinaryRooted P → BinaryRooted Q →
    (∀ m : ℕ →₀ ℕ, R.readout () () ⟨P,fP,oP,ω⟩ m = R.readout () () ⟨Q,fQ,oQ,η⟩ m) →
    ∃ e : P ≃o Q, ∀ a b : P, a ⋖ b →
      (ω b < ω a ↔ η (e b) < η (e a))

private theorem zeroReadout_fails : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨e,_⟩ := h leafLabel starLabel leafTree starTree (fun _ => rfl)
  have hcard := Fintype.card_congr e.toEquiv
  simp [fork_card] at hcard

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(),⟨Fin 1,inferInstance,inferInstance,leafLabel⟩,
    ⟨ForkVertex,inferInstance,inferInstance,starLabel⟩,?_⟩
  intro h
  have hh := congrFun h (Finsupp.single 0 1)
  change partitionCount leafLabel (Finsupp.single 0 1) =
    partitionCount starLabel (Finsupp.single 0 1) at hh
  rw [leafCoefficient,starCoefficient] at hh
  omega

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, zeroReadout, zeroReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout,fun j hj => (hj (Subsingleton.elim j i)).elim,rfl,zeroReadout_fails⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.family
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
    owner := `D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "domain","body","fn","arg","fn"]
      stateBinder := 6
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false
    }, {
      path := #["body","body","body","body","body","body","body","body","body","body",
        "domain","body","arg","fn"]
      stateBinder := 7
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator
