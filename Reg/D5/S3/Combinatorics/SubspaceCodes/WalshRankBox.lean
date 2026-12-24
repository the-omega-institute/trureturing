import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped BigOperators
namespace Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox

open _root_.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
noncomputable section
universe u v

private local instance : IsStrictOrderedRing (ULift.{u} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)

-- Parameters follow the dependency order of each selected source operand.
-- Each readout applies that operand to its final argument, the state.
-- The field and index universes are independent in the source theorems.
set_option linter.checkUnivs false in
private abbrev WidthParams :=
  Σ R : Type u, Σ _ : Field R, Σ ι : Type v, Σ _ : Finset ι, Finset ι

private abbrev widthSignature : Signature where
  Params := WidthParams.{u,v}
  State p := p.2.2.1 → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def widthReadout : ∀ (_ : Unit) (p : WidthParams.{u,v}), (p.2.2.1 → p.1) → p.1 :=
  fun _ p v => @width p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 v

set_option linter.checkUnivs false in
private abbrev CostParams :=
  Σ R : Type u, Σ _ : Field R, Σ _ : LinearOrder R,
    Σ ι : Type v, Σ _ : Finset ι, Σ _ : Finset ι, Σ _ : ι → R, ι → R

private abbrev costSignature : Signature where
  Params := CostParams.{u,v}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def costReadout : ∀ (_ : Unit) (p : CostParams.{u,v}), p.1 → p.1 :=
  fun _ p t => @cost p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 t

set_option linter.checkUnivs false in
private abbrev SumParams :=
  Σ R : Type u, Σ _ : Field R, Σ ι : Type v, Σ _ : DecidableEq ι, Σ _ : Finset ι, Finset ι

private abbrev sumSignature : Signature where
  Params := SumParams.{u,v}
  State p := (p.2.2.1 ⊕ p.2.2.1) → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def sumReadout : ∀ (_ : Unit) (p : SumParams.{u,v}),
    ((p.2.2.1 ⊕ p.2.2.1) → p.1) → p.1 :=
  fun _ p f =>
    letI : Field p.1 := p.2.1
    ∑ i ∈ @taggedPool p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2, f i

-- A single-role intervention changes the law while the empty anchor family is fixed.
private theorem oneRole (A : Arena) (actual bad : Realization A.signature)
    (role : A.signature.Role = Unit) (anchor : A.signature.Anchor = Empty)
    (rejected : ¬ A.Law bad) : Sensitivity A actual := by
  constructor
  · intro r
    refine ⟨bad, ?_, ?_, rejected⟩
    · intro j hj
      have : Subsingleton A.signature.Role := role ▸ inferInstanceAs (Subsingleton Unit)
      exact (hj (Subsingleton.elim _ _)).elim
    · funext a
      exact (cast anchor a).elim
  · intro a
    exact (cast anchor a).elim

-- Replacing the selected readout by -1 refutes each law at empty label sets.
-- Dependence of the actual readouts uses a singleton top set and empty bottom set.
private def widthBad : Realization widthSignature.{u,v} :=
  realize _ (fun _ p _ => letI : Field p.1 := p.2.1; -1) (fun e => nomatch e)

private theorem widthDependence :
    ObservationalDependence widthSignature.{u,v}
      (realize widthSignature.{u,v} widthReadout (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, inferInstance, ULift.{v} Unit, {⟨()⟩}, ∅⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  intro eq
  have he := congrArg ULift.down eq
  simp [widthReadout, width, realize] at he

abbrev width_ge_costArena : Arena where
  signature := widthSignature.{u,v}
  Law r := ∀ {R : Type u} [field : Field R] [LinearOrder R] [IsStrictOrderedRing R] {ι : Type v} [DecidableEq ι] (top bottom : Finset ι)
    (l u v : ι → R) (t : R) (_hcard : top.card = bottom.card)
    (_hlo : ∀ i ∈ top, l i ≤ v i) (_hhi : ∀ i ∈ bottom, v i ≤ u i)
    (_ht : ∀ i ∈ top, t ≤ v i) (_hb : ∀ i ∈ bottom, v i ≤ t),
   cost top bottom l u t ≤ (r.readout () ⟨R, field, ι, top, bottom⟩ v)

private theorem width_ge_costRejected : ¬ width_ge_costArena.{u,v}.Law widthBad.{u,v} := by
  intro h
  have hz := h (R := ULift.{u} ℚ) (ι := ULift.{v} Unit) ∅ ∅ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 rfl (by simp) (by simp) (by simp) (by simp)
  have bad := hz
  simp [realize, widthBad, cost] at bad
  exact (by norm_num : ¬ ((1 : ℚ) ≤ 0)) bad

def width_ge_costFamily : Registration width_ge_costArena.{u,v} (type_of% @width_ge_cost.{u,v}) where
  actual := realize widthSignature.{u,v} widthReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@width_ge_cost.{u,v}, widthBad, width_ge_costRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl width_ge_costRejected
  dependence := widthDependence

def width_ge_costRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@width_ge_cost.{u,v}) (Realization widthSignature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.width_ge_cost.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.width_ge_costFamily
  realizationSource := none
  generated := false
  arena := .source ⟨width_ge_costArena⟩
  objectArena := .source ⟨width_ge_costArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source width_ge_costArena ⟨width_ge_costFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature.{u,v} widthReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev width_clamp_eq_costArena : Arena where
  signature := widthSignature.{u,v}
  Law r := ∀ {R : Type u} [field : Field R] [LinearOrder R] [IsStrictOrderedRing R] {ι : Type v} [DecidableEq ι]
    (top bottom : Finset ι) (l u : ι → R) (c : R)
    (_hcard : top.card = bottom.card)
    (_ht : ∀ i ∈ top, c ≤ u i) (_hb : ∀ i ∈ bottom, l i ≤ c)
    (_hbox : ∀ i, l i ≤ u i),
   (r.readout () ⟨R, field, ι, top, bottom⟩ (fun i => clamp (l i) (u i) c)) = cost top bottom l u c

private theorem width_clamp_eq_costRejected : ¬ width_clamp_eq_costArena.{u,v}.Law widthBad.{u,v} := by
  intro h
  have hz := h (R := ULift.{u} ℚ) (ι := ULift.{v} Unit) ∅ ∅ (fun _ => 0) (fun _ => 0) 0 rfl (by simp) (by simp) (by simp)
  have bad := hz
  simp [realize, widthBad, cost] at bad

def width_clamp_eq_costFamily : Registration width_clamp_eq_costArena.{u,v} (type_of% @width_clamp_eq_cost.{u,v}) where
  actual := realize widthSignature.{u,v} widthReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@width_clamp_eq_cost.{u,v}, widthBad, width_clamp_eq_costRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl width_clamp_eq_costRejected
  dependence := widthDependence

def width_clamp_eq_costRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@width_clamp_eq_cost.{u,v}) (Realization widthSignature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.width_clamp_eq_cost.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.width_clamp_eq_costFamily
  realizationSource := none
  generated := false
  arena := .source ⟨width_clamp_eq_costArena⟩
  objectArena := .source ⟨width_clamp_eq_costArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source width_clamp_eq_costArena ⟨width_clamp_eq_costFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature.{u,v} widthReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev clamp_minimizes_rank_widthArena : Arena where
  signature := widthSignature.{u,v}
  Law r := ∀ {R : Type u} [field : Field R] [LinearOrder R] [IsStrictOrderedRing R] {ι : Type v} [DecidableEq ι]
    (top bottom : Finset ι) (l u v : ι → R) (c t : R)
    (_hcard : top.card = bottom.card)
    (_hbox : ∀ i, l i ≤ u i) (_hv : ∀ i, l i ≤ v i ∧ v i ≤ u i)
    (_ht : ∀ i ∈ top, c ≤ u i) (_hb : ∀ i ∈ bottom, l i ≤ c)
    (_hvt : ∀ i ∈ top, t ≤ v i) (_hvb : ∀ i ∈ bottom, v i ≤ t)
    (_hmin : cost top bottom l u c ≤ cost top bottom l u t),
   width top bottom (fun i => clamp (l i) (u i) c) ≤ (r.readout () ⟨R, field, ι, top, bottom⟩ v)

private theorem clamp_minimizes_rank_widthRejected : ¬ clamp_minimizes_rank_widthArena.{u,v}.Law widthBad.{u,v} := by
  intro h
  have hz := h (R := ULift.{u} ℚ) (ι := ULift.{v} Unit) ∅ ∅ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 rfl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have bad := hz
  simp [realize, widthBad, width] at bad
  exact (by norm_num : ¬ ((1 : ℚ) ≤ 0)) bad

def clamp_minimizes_rank_widthFamily : Registration clamp_minimizes_rank_widthArena.{u,v} (type_of% @clamp_minimizes_rank_width.{u,v}) where
  actual := realize widthSignature.{u,v} widthReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@clamp_minimizes_rank_width.{u,v}, widthBad, clamp_minimizes_rank_widthRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl clamp_minimizes_rank_widthRejected
  dependence := widthDependence

def clamp_minimizes_rank_widthRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clamp_minimizes_rank_width.{u,v}) (Realization widthSignature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.clamp_minimizes_rank_width.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.clamp_minimizes_rank_widthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨clamp_minimizes_rank_widthArena⟩
  objectArena := .source ⟨clamp_minimizes_rank_widthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source clamp_minimizes_rank_widthArena ⟨clamp_minimizes_rank_widthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature.{u,v} widthReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def sumBad : Realization sumSignature.{u,v} :=
  realize _ (fun _ p _ => letI : Field p.1 := p.2.1; -1) (fun e => nomatch e)

private theorem sumDependence :
    ObservationalDependence sumSignature.{u,v}
      (realize sumSignature.{u,v} sumReadout (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, inferInstance, ULift.{v} Unit, inferInstance, {⟨()⟩}, ∅⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  intro eq
  have he := congrArg ULift.down eq
  simp [sumReadout, taggedPool, realize] at he

abbrev sum_taggedPoolArena : Arena where
  signature := sumSignature.{u,v}
  Law r := ∀ {R : Type u} [field : Field R] {ι : Type v} [deq : DecidableEq ι] (top bottom : Finset ι)
    (f : ι ⊕ ι → R),
   (r.readout () ⟨R, field, ι, deq, top, bottom⟩ f) =
      (∑ i ∈ top, f (Sum.inl i)) + ∑ i ∈ bottom, f (Sum.inr i)

private theorem sum_taggedPoolRejected : ¬ sum_taggedPoolArena.{u,v}.Law sumBad.{u,v} := by
  intro h
  have hz := h (R := ULift.{u} ℚ) (ι := ULift.{v} Unit) ∅ ∅ (fun _ => 0)
  have bad := hz
  simp [realize, sumBad] at bad

def sum_taggedPoolFamily : Registration sum_taggedPoolArena.{u,v} (type_of% @sum_taggedPool.{u,v}) where
  actual := realize sumSignature.{u,v} sumReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@sum_taggedPool.{u,v}, sumBad, sum_taggedPoolRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl sum_taggedPoolRejected
  dependence := sumDependence

def sum_taggedPoolRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_taggedPool.{u,v}) (Realization sumSignature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.sum_taggedPool.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.sum_taggedPoolFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sum_taggedPoolArena⟩
  objectArena := .source ⟨sum_taggedPoolArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sum_taggedPoolArena ⟨sum_taggedPoolFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sumSignature.{u,v} sumReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
    definition := none
    coordinates := #[0, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def costBad : Realization costSignature.{u,v} :=
  realize _ (fun _ p _ => letI : Field p.1 := p.2.1; -1) (fun e => nomatch e)

private theorem costDependence :
    ObservationalDependence costSignature.{u,v}
      (realize costSignature.{u,v} costReadout (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, inferInstance, inferInstance, ULift.{v} Unit, {⟨()⟩}, ∅, fun _ => 0, fun _ => 0⟩, 0, (-1), ?_⟩
  intro eq
  have he := congrArg ULift.down eq
  simp [costReadout, cost, realize] at he

abbrev cost_as_pooled_hingesArena : Arena where
  signature := costSignature.{u,v}
  Law r := ∀ {R : Type u} [field : Field R] [order : LinearOrder R] [IsStrictOrderedRing R] {ι : Type v} [DecidableEq ι]
    (top bottom : Finset ι) (l u : ι → R) (t : R),
   (r.readout () ⟨R, field, order, ι, top, bottom, l, u⟩ t) =
      (∑ i ∈ taggedPool top bottom, max (Sum.elim l u i - t) 0) +
      (bottom.card:R)*t - ∑ i ∈ bottom, u i

private theorem cost_as_pooled_hingesRejected : ¬ cost_as_pooled_hingesArena.{u,v}.Law costBad.{u,v} := by
  intro h
  have hz := h (R := ULift.{u} ℚ) (ι := ULift.{v} Unit) ∅ ∅ (fun _ => 0) (fun _ => 0) 0
  have bad := hz
  simp [realize, costBad] at bad

def cost_as_pooled_hingesFamily : Registration cost_as_pooled_hingesArena.{u,v} (type_of% @cost_as_pooled_hinges.{u,v}) where
  actual := realize costSignature.{u,v} costReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cost_as_pooled_hinges.{u,v}, costBad, cost_as_pooled_hingesRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl cost_as_pooled_hingesRejected
  dependence := costDependence

def cost_as_pooled_hingesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cost_as_pooled_hinges.{u,v}) (Realization costSignature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.cost_as_pooled_hinges.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.cost_as_pooled_hingesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cost_as_pooled_hingesArena⟩
  objectArena := .source ⟨cost_as_pooled_hingesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cost_as_pooled_hingesArena ⟨cost_as_pooled_hingesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature.{u,v} costReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
    definition := none
    coordinates := #[0, 4, 6, 7, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev pooled_cost_minArena : Arena where
  signature := costSignature.{u,v}
  Law r := ∀ {R : Type u} [field : Field R] [order : LinearOrder R] [IsStrictOrderedRing R] {ι : Type v} [DecidableEq ι]
    (top bottom : Finset ι) (l u : ι → R)
    (high low : Finset (ι ⊕ ι)) (c t : R)
    (_hdis : Disjoint high low) (_hpool : high ∪ low = taggedPool top bottom)
    (_hcard : high.card = bottom.card)
    (_hh : ∀ i ∈ high, c ≤ Sum.elim l u i)
    (_hl : ∀ i ∈ low, Sum.elim l u i ≤ c),
   (r.readout () ⟨R, field, order, ι, top, bottom, l, u⟩ c) =
      (∑ i ∈ high, Sum.elim l u i) - ∑ i ∈ bottom, u i ∧
    cost top bottom l u c ≤ cost top bottom l u t

private theorem pooled_cost_minRejected : ¬ pooled_cost_minArena.{u,v}.Law costBad.{u,v} := by
  intro h
  have hz := h (R := ULift.{u} ℚ) (ι := ULift.{v} Unit) ∅ ∅ (fun _ => 0) (fun _ => 0) ∅ ∅ 0 0 (by simp) (by simp [taggedPool]) rfl (by simp) (by simp)
  have bad := hz.1
  simp [realize, costBad] at bad

def pooled_cost_minFamily : Registration pooled_cost_minArena.{u,v} (type_of% @pooled_cost_min.{u,v}) where
  actual := realize costSignature.{u,v} costReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@pooled_cost_min.{u,v}, costBad, pooled_cost_minRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl pooled_cost_minRejected
  dependence := costDependence

def pooled_cost_minRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pooled_cost_min.{u,v}) (Realization costSignature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.pooled_cost_min.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.pooled_cost_minFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pooled_cost_minArena⟩
  objectArena := .source ⟨pooled_cost_minArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pooled_cost_minArena ⟨pooled_cost_minFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature.{u,v} costReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
    definition := none
    coordinates := #[0, 4, 6, 7, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev ordered_rank_box_optimumArena : Arena where
  signature := widthSignature.{u,v}
  Law r := ∀ {R : Type u} [field : Field R] [LinearOrder R] [IsStrictOrderedRing R] {ι : Type v} [DecidableEq ι]
    (top bottom : Finset ι) (l u v : ι → R)
    (high low : Finset (ι ⊕ ι)) (c t : R)
    (_hcard : top.card = bottom.card)
    (_hbox : ∀ i, l i ≤ u i) (_hv : ∀ i, l i ≤ v i ∧ v i ≤ u i)
    (_ht : ∀ i ∈ top, c ≤ u i) (_hb : ∀ i ∈ bottom, l i ≤ c)
    (_hvt : ∀ i ∈ top, t ≤ v i) (_hvb : ∀ i ∈ bottom, v i ≤ t)
    (_hdis : Disjoint high low) (_hpool : high ∪ low = taggedPool top bottom)
    (_hhalf : high.card = bottom.card)
    (_hh : ∀ i ∈ high, c ≤ Sum.elim l u i)
    (_hl : ∀ i ∈ low, Sum.elim l u i ≤ c),
   width top bottom (fun i => clamp (l i) (u i) c) =
      (∑ i ∈ high, Sum.elim l u i) - (∑ i ∈ bottom, u i) ∧
    width top bottom (fun i => clamp (l i) (u i) c) ≤ (r.readout () ⟨R, field, ι, top, bottom⟩ v)

private theorem ordered_rank_box_optimumRejected : ¬ ordered_rank_box_optimumArena.{u,v}.Law widthBad.{u,v} := by
  intro h
  have hz := h (R := ULift.{u} ℚ) (ι := ULift.{v} Unit) ∅ ∅ (fun _ => 0) (fun _ => 0) (fun _ => 0) ∅ ∅ 0 0 rfl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [taggedPool]) rfl (by simp) (by simp)
  have bad := hz.2
  simp [realize, widthBad, width] at bad
  exact (by norm_num : ¬ ((1 : ℚ) ≤ 0)) bad

def ordered_rank_box_optimumFamily : Registration ordered_rank_box_optimumArena.{u,v} (type_of% @ordered_rank_box_optimum.{u,v}) where
  actual := realize widthSignature.{u,v} widthReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@ordered_rank_box_optimum.{u,v}, widthBad, ordered_rank_box_optimumRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl ordered_rank_box_optimumRejected
  dependence := widthDependence

def ordered_rank_box_optimumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_rank_box_optimum.{u,v}) (Realization widthSignature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.ordered_rank_box_optimum.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox.ordered_rank_box_optimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨ordered_rank_box_optimumArena⟩
  objectArena := .source ⟨ordered_rank_box_optimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ordered_rank_box_optimumArena ⟨ordered_rank_box_optimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature.{u,v} widthReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
