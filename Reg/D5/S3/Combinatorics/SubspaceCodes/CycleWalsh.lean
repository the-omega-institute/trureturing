import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SubspaceCodes.CycleWalsh

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators Classical

namespace Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh

open _root_.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
universe u v

abbrev signature : Signature where
  Params := Type u
  State E := Finset E
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)

private def zeroCard : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the cardinality at the source occurrence inside the shared score. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} {V : Type v} [DecidableEq E] [DecidableEq V] [Fintype V]
    (g : Finset E) (codes : Finset (Finset E)) (left right : E → V)
    (_hl : ∀ w, degree g left w = 3) (_hr : ∀ w, degree g right w = 3)
    (_hC : ∀ s ∈ codes, s ⊆ g ∧ (∀ w, Even (degree s left w)) ∧
      (∀ w, Even (degree s right w))),
    let n : ℤ := Fintype.card V
    let score := fun s : Finset E => n * 3 - 2 * (r.readout () E s : ℤ)
    (∑ s ∈ codes, |score s + n - 1|) =
      (∑ s ∈ codes, (score s + n - 1)) +
      2 * ∑ s ∈ codes, (if oneFactor (g \ s) left right then (1 : ℤ) else 0)

private theorem zeroCardRejected : ¬ arena.{u,v}.Law zeroCard := by
  intro h
  let g : Finset (ULift.{u} (Fin 3)) := Finset.univ
  let s : Finset (ULift.{u} (Fin 3)) := {⟨0⟩, ⟨1⟩}
  let ends : ULift.{u} (Fin 3) → ULift.{v} Unit := fun _ => ⟨()⟩
  have hg : ∀ w, degree g ends w = 3 := by
    intro w
    have hw : w = ⟨()⟩ := Subsingleton.elim _ _
    subst w
    decide +kernel
  have hs : ∀ t ∈ ({s} : Finset _), t ⊆ g ∧ (∀ w, Even (degree t ends w)) ∧
      (∀ w, Even (degree t ends w)) := by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst t
    have he : ∀ w, Even (degree s ends w) := by
      intro w
      have hw : w = ⟨()⟩ := Subsingleton.elim _ _
      subst w
      exact ⟨1, by decide +kernel⟩
    exact ⟨Finset.subset_univ _, he, he⟩
  have hm : oneFactor (g \ s) ends ends := by
    have hd : ∀ w, degree (g \ s) ends w = 1 := by
      intro w
      have hw : w = ⟨()⟩ := Subsingleton.elim _ _
      subst w
      decide +kernel
    exact ⟨hd, hd⟩
  have hz := h g {s} ends ends hg hg hs
  change (∑ t ∈ ({s} : Finset _), |(Fintype.card (ULift.{v} Unit) : ℤ) * 3 - 2 * 0 +
      Fintype.card (ULift.{v} Unit) - 1|) =
    (∑ t ∈ ({s} : Finset _), ((Fintype.card (ULift.{v} Unit) : ℤ) * 3 - 2 * 0 +
      Fintype.card (ULift.{v} Unit) - 1)) +
    2 * ∑ t ∈ ({s} : Finset _), (if oneFactor (g \ t) ends ends then (1 : ℤ) else 0) at hz
  simp [hm] at hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨ULift.{u} Unit, ∅, {⟨()⟩}, ?_⟩
  change (∅ : Finset (ULift.{u} Unit)).card ≠ ({⟨()⟩} : Finset (ULift.{u} Unit)).card
  simp

def cardFamily : Registration arena.{u,v} (type_of% @cubicOneReadout.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubicOneReadout.{u,v}, zeroCard, zeroCardRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroCard, ?_, rfl, zeroCardRejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def cardRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubicOneReadout.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.cubicOneReadout.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value", "body", "arg", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem singleRoleSensitivity
    (A : Arena) (hRole : Subsingleton A.signature.Role) (hAnchor : IsEmpty A.signature.Anchor)
    (actual rejected : Realization A.signature) (hAnchorEq : actual.anchor = rejected.anchor)
    (hRejected : ¬ A.Law rejected) : Sensitivity A actual := by
  constructor
  · intro i
    exact ⟨rejected, fun j h => (h (hRole.elim j i)).elim, hAnchorEq, hRejected⟩
  · intro i
    exact (hAnchor.false i).elim

private abbrev absSignature : Signature where
  Params := Unit
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def absActual : Realization absSignature :=
  realize absSignature (fun _ _ x => |x|) (fun e => nomatch e)

private def absZero : Realization absSignature :=
  realize absSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem absDependence : ObservationalDependence absSignature absActual :=
  fun _ => ⟨(), 0, 1, by change |(0 : ℤ)| ≠ |(1 : ℤ)|; decide +kernel⟩

namespace EndpointAbs

abbrev arena : Arena where
  signature := absSignature
  Law r := ∀ (x low : ℤ) (_h : x = low ∨ low + 2 ≤ x),
    r.readout () () (x - low - 1) = x - low - 1 + 2 * (if x = low then 1 else 0)

private theorem rejected : ¬ arena.Law absZero := by
  intro h
  have ht := h 0 0 (Or.inl rfl)
  change (0 : ℤ) = -1 + 2 * (if (0 : ℤ) = 0 then 1 else 0) at ht
  norm_num at ht

def family : Registration arena (type_of% @endpointAbs) where
  actual := absActual
  bridge := Iff.rfl
  variation := ⟨@endpointAbs, absZero, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance absActual absZero rfl rejected
  dependence := absDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpointAbs) (Realization absSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.endpointAbs.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.EndpointAbs.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize absSignature (fun _ _ x => |x|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EndpointAbs

namespace EndpointAbsSum

abbrev arena : Arena where
  signature := absSignature
  Law r := ∀ {α : Type u} (codes : Finset α) (x : α → ℤ) (low : ℤ)
    (_h : ∀ a ∈ codes, x a = low ∨ low + 2 ≤ x a),
    (∑ a ∈ codes, r.readout () () (x a - low - 1)) =
      (∑ a ∈ codes, (x a - low - 1)) + 2 * ∑ a ∈ codes, (if x a = low then 1 else 0)

private theorem rejected : ¬ arena.{u}.Law absZero := by
  intro h
  have ht := h ({ULift.up ()} : Finset (ULift.{u} Unit)) (fun _ => 0) 0
    (fun _ _ => Or.inl rfl)
  change (∑ _a ∈ ({ULift.up ()} : Finset (ULift.{u} Unit)), (0 : ℤ)) = _ at ht
  norm_num at ht

def family : Registration arena.{u} (type_of% @endpointAbsSum.{u}) where
  actual := absActual
  bridge := Iff.rfl
  variation := ⟨@endpointAbsSum.{u}, absZero, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance absActual absZero rfl rejected
  dependence := absDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpointAbsSum.{u}) (Realization absSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.endpointAbsSum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.EndpointAbsSum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize absSignature (fun _ _ x => |x|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EndpointAbsSum

namespace DegreeSum

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} {V : Type v} [DecidableEq V] [Fintype V]
    (s : Finset E) (f : E → V), (∑ w : V, degree s f w) = r.readout () E s

private theorem rejected : ¬ arena.{u,v}.Law zeroCard := by
  intro h
  have ht := h ({ULift.up ()} : Finset (ULift.{u} Unit)) (fun _ => (ULift.up () : ULift.{v} Unit))
  rw [degreeSum] at ht
  change ({ULift.up ()} : Finset (ULift.{u} Unit)).card = 0 at ht
  simp at ht

def family : Registration arena.{u,v} (type_of% @degreeSum.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@degreeSum.{u,v}, zeroCard, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance actual zeroCard rfl rejected
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degreeSum.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.degreeSum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.DegreeSum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DegreeSum

namespace EvenDegree

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def boundDecision : (d : ℕ) → Decidable (d ≤ 2)
  | 0 => isTrue (by decide)
  | 1 => isTrue (by decide)
  | 2 => isTrue (by decide)
  | n + 3 => isFalse (by omega)

private def actual : Realization signature :=
  realize signature (fun _ _ d => @decide (d ≤ 2) (boundDecision d)) (fun e => nomatch e)

private def alwaysFalse : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d : ℕ} (_hd : d ≤ 3) (_he : Even d), r.readout () () d = true

private theorem bridge : (type_of% @evenDegree_at_most_two) ↔ arena.Law actual := by
  simp only [actual, realize, decide_eq_true_eq]

private theorem rejected : ¬ arena.Law alwaysFalse := by
  intro h
  have ht := @h 0 (by decide) ⟨0, rfl⟩
  exact Bool.noConfusion ht

def family : Registration arena (type_of% @evenDegree_at_most_two) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (fun {d} => @evenDegree_at_most_two d), alwaysFalse, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance actual alwaysFalse rfl rejected
  dependence := fun _ => ⟨(), 0, 3, by
    change @decide (0 ≤ 2) (boundDecision 0) ≠ @decide (3 ≤ 2) (boundDecision 3)
    decide +kernel⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evenDegree_at_most_two) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.evenDegree_at_most_two.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.EvenDegree.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => @decide (d ≤ 2) (boundDecision d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenDegree

/-- A vertex degree readout fixes the edge set and incidence map in each fiber. -/
private abbrev degreeSignature : Signature where
  Params := Σ (E : Type u) (V : Type v) (_ : DecidableEq V) (_ : Finset E), E → V
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def degreeActual : Realization degreeSignature.{u,v} :=
  realize degreeSignature (fun _ p w => @degree p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 w) (fun e => nomatch e)

private def degreeOne : Realization degreeSignature.{u,v} :=
  realize degreeSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem degreeDependence : ObservationalDependence degreeSignature.{u,v} degreeActual := by
  intro i
  cases i
  exact ⟨⟨ULift.{u} Unit, ULift.{v} Bool, inferInstance, {⟨()⟩}, fun _ => ⟨false⟩⟩,
    ⟨false⟩, ⟨true⟩, by decide +kernel⟩

namespace DegreeSubset

abbrev arena : Arena where
  signature := degreeSignature.{u,v}
  Law r := ∀ {E : Type u} {V : Type v} [DecidableEq V] {s g : Finset E}
    (_hs : s ⊆ g) (f : E → V) (w : V),
    r.readout () ⟨E, V, inferInstance, s, f⟩ w ≤ degree g f w

private theorem rejected : ¬ arena.{u,v}.Law degreeOne := by
  intro h
  have ht := @h (ULift.{u} Unit) (ULift.{v} Unit) inferInstance ∅ ∅ (Finset.Subset.refl ∅)
    (fun _ => ⟨()⟩) ⟨()⟩
  change 1 ≤ 0 at ht
  exact Nat.not_succ_le_zero 0 ht

def family : Registration arena.{u,v} (type_of% @degOfSsubset.{u,v}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@degOfSsubset.{u,v}, degreeOne, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance degreeActual degreeOne rfl rejected
  dependence := degreeDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degOfSsubset.{u,v}) (Realization degreeSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.degOfSsubset.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.DegreeSubset.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature.{u,v} (fun _ p w => @degree p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[0, 1, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DegreeSubset

namespace DegreeComplement

abbrev arena : Arena where
  signature := degreeSignature.{u,v}
  Law r := ∀ {E : Type u} {V : Type v} [DecidableEq E] [DecidableEq V] {s g : Finset E}
    (_hs : s ⊆ g) (f : E → V) (w : V),
    degree (g \ s) f w + r.readout () ⟨E, V, inferInstance, s, f⟩ w = degree g f w

private theorem rejected : ¬ arena.{u,v}.Law degreeOne := by
  intro h
  have ht := @h (ULift.{u} Unit) (ULift.{v} Unit) inferInstance inferInstance ∅ ∅
    (Finset.Subset.refl ∅) (fun _ => ⟨()⟩) ⟨()⟩
  change 1 = 0 at ht
  contradiction

def family : Registration arena.{u,v} (type_of% @degreeComplement.{u,v}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@degreeComplement.{u,v}, degreeOne, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance degreeActual degreeOne rfl rejected
  dependence := degreeDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degreeComplement.{u,v}) (Realization degreeSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.degreeComplement.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.DegreeComplement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature.{u,v} (fun _ p w => @degree p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[0, 1, 4, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DegreeComplement

private abbrev Edges := ULift.{u} (Fin 3)
private abbrev Vertex := ULift.{v} Unit

private def allEdges : Finset Edges.{u} := Finset.univ
private def twoEdges : Finset Edges.{u} := {⟨0⟩, ⟨1⟩}
private def constantIncidence : Edges.{u} → Vertex.{v} := fun _ => ⟨()⟩

private theorem degreeThree (w : Vertex.{v}) : degree allEdges.{u} constantIncidence w = 3 := by
  have hw : w = ⟨()⟩ := Subsingleton.elim _ _
  subst w
  decide +kernel

private theorem degreeTwo (w : Vertex.{v}) : degree twoEdges.{u} constantIncidence w = 2 := by
  have hw : w = ⟨()⟩ := Subsingleton.elim _ _
  subst w
  decide +kernel

private theorem twoSubset : twoEdges.{u} ⊆ allEdges.{u} := Finset.subset_univ _

private theorem degreeEven (w : Vertex.{v}) : Even (degree twoEdges.{u} constantIncidence w) :=
  ⟨1, degreeTwo w⟩

namespace AllTwo

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} {V : Type v} [DecidableEq V] [Fintype V] {s g : Finset E}
    (_hs : s ⊆ g) (f : E → V)
    (_hg : ∀ w, degree g f w = 3) (_he : ∀ w, Even (degree s f w)),
    (∀ w, degree s f w = 2) ↔ r.readout () E s = 2 * Fintype.card V

private theorem rejected : ¬ arena.{u,v}.Law zeroCard := by
  intro h
  have ht := (h twoSubset.{u} constantIncidence.{u,v} degreeThree degreeEven).mp degreeTwo
  change 0 = 2 * Fintype.card Vertex.{v} at ht
  simp [Vertex] at ht

def family : Registration arena.{u,v} (type_of% @allTwo_iff_card.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@allTwo_iff_card.{u,v}, zeroCard, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance actual zeroCard rfl rejected
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@allTwo_iff_card.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.allTwo_iff_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.AllTwo.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AllTwo

namespace CubicEndpoint

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} {V : Type v} [DecidableEq E] [DecidableEq V] [Fintype V] {s g : Finset E}
    (_hs : s ⊆ g) (left right : E → V)
    (_hl : ∀ w, degree g left w = 3) (_hr : ∀ w, degree g right w = 3)
    (_el : ∀ w, Even (degree s left w)) (_er : ∀ w, Even (degree s right w)),
    r.readout () E s = 2 * Fintype.card V ↔ oneFactor (g \ s) left right

private theorem rejected : ¬ arena.{u,v}.Law zeroCard := by
  intro h
  have hm : oneFactor (allEdges.{u} \ twoEdges.{u}) constantIncidence.{u,v}
      constantIncidence.{u,v} := by
    have hd (w : Vertex.{v}) : degree (allEdges.{u} \ twoEdges.{u}) constantIncidence w = 1 := by
      have hh := degreeComplement twoSubset.{u} constantIncidence w
      rw [degreeTwo, degreeThree] at hh
      omega
    exact ⟨hd, hd⟩
  have ht := (h twoSubset.{u} constantIncidence.{u,v} constantIncidence.{u,v}
    degreeThree degreeThree degreeEven degreeEven).mpr hm
  change 0 = 2 * Fintype.card Vertex.{v} at ht
  simp [Vertex] at ht

def family : Registration arena.{u,v} (type_of% @cubicEndpoint_iff_oneFactor.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubicEndpoint_iff_oneFactor.{u,v}, zeroCard, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance actual zeroCard rfl rejected
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubicEndpoint_iff_oneFactor.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.cubicEndpoint_iff_oneFactor.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.CubicEndpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CubicEndpoint

namespace PortPair

private abbrev signature : Signature where
  Params := Unit
  State _ := Option (Fin 3)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ p => portPair p 0) (fun e => nomatch e)

private def alwaysFalse : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (a b c : Bool) (_h : (a.toNat + b.toNat + c.toNat) % 2 = 0),
    ∃! p, r.readout () () p = a ∧ portPair p 1 = b ∧ portPair p 2 = c

private theorem rejected : ¬ arena.Law alwaysFalse := by
  intro h
  obtain ⟨_, hp, _⟩ := h true true false (by decide)
  exact Bool.noConfusion hp.1

def family : Registration arena (type_of% @portPair_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@portPair_unique, alwaysFalse, rejected⟩
  sensitivity := singleRoleSensitivity arena inferInstance inferInstance actual alwaysFalse rfl rejected
  dependence := fun _ => ⟨(), none, some 1, by change portPair none 0 ≠ portPair (some 1) 0; decide +kernel⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@portPair_unique) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.portPair_unique.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.PortPair.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => portPair p 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "fn",
        "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PortPair

end
end Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
