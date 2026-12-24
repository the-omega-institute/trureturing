import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate
import Reg.Support.FiniteAffine.RankAndConstants
import Reg.Support.FiniteAffine.OperationLaws

/-! The identity action is observed by reading the output cell at a given input cell. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine (eval identity eval_identity)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev cellSignature : Signature :=
  signature Unit (fun _ => Cell) (fun _ => Cell)

private def actual : Realization cellSignature :=
  realize cellSignature (fun _ _ x => eval identity x) (fun e => nomatch e)

private def rejected : Realization cellSignature :=
  realize cellSignature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := cellSignature
  Law O := ∀ x : Cell, O.readout () () x = x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro bad
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst (bad (1, 1, 1)))

private theorem actual_dependence : ObservationalDependence cellSignature actual := by
  intro i
  cases i
  refine ⟨(), (0, 0, 0), (1, 1, 1), ?_⟩
  change eval identity (0, 0, 0) ≠ eval identity (1, 1, 1)
  simp only [eval_identity]
  decide

def family : Registration arena (type_of% @eval_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_identity, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_identity) (Realization cellSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.eval_identity.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cellSignature (fun _ _ x => eval identity x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Idempotents

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private def fixedPoint : {f : Affine // comp f f = f} := ⟨identity, by decide +kernel⟩

private def resetPoint : {f : Affine // comp f f = f} :=
  ⟨constant (0,0,0), by decide +kernel⟩

private abbrev compositionSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => Affine)

private def compositionActual : Realization compositionSignature :=
  realize compositionSignature (fun _ _ f => comp f f) (fun e => nomatch e)

private def compositionErased : Realization compositionSignature :=
  realize compositionSignature (fun _ _ _ => identity) (fun e => nomatch e)

private abbrev compositionArena : Arena where
  signature := compositionSignature
  Law O := Fintype.card {f : Affine // O.readout () () f = f} = 125

private theorem composition_rejected : ¬ compositionArena.Law compositionErased := by
  intro bad
  let e : {f : Affine // compositionErased.readout () () f = f} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨identity, rfl⟩
      left_inv := fun f => Subtype.ext f.property
      right_inv := fun _ => rfl }
  change Fintype.card {f : Affine // compositionErased.readout () () f = f} = 125 at bad
  rw [Fintype.card_congr e, Fintype.card_unit] at bad
  exact (by decide : (1 : ℕ) ≠ 125) bad

private theorem composition_dependence : ObservationalDependence compositionSignature compositionActual := by
  intro role
  refine ⟨(), fixedPoint.val, resetPoint.val, ?_⟩
  change comp fixedPoint.val fixedPoint.val ≠ comp resetPoint.val resetPoint.val
  rw [fixedPoint.property, resetPoint.property]
  decide +kernel

def compositionFamily : Registration compositionArena (type_of% @idempotents_card) where
  actual := compositionActual
  bridge := Iff.rfl
  variation := ⟨@idempotents_card, compositionErased, composition_rejected⟩
  sensitivity := sensitivity compositionArena.Law compositionActual compositionErased composition_rejected
  dependence := composition_dependence

def totalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotents_card) (Realization compositionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.idempotents_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Idempotents.compositionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compositionArena⟩
  objectArena := .source ⟨compositionArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source compositionArena ⟨compositionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compositionSignature (fun _ _ f => comp f f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rankSignature : Signature :=
  signature Unit (fun _ => {f : Affine // comp f f = f}) (fun _ => ℕ)

private def rankActual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f.val) (fun e => nomatch e)

private def rankErased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev rankArena : Arena where
  signature := rankSignature
  Law O := ∀ r : Fin 4,
    Fintype.card {f : {f : Affine // comp f f = f} // O.readout () () f = r.val} =
      Nat.choose 3 r.val * 4 ^ (3 - r.val)

private theorem rank_rejected : ¬ rankArena.Law rankErased := by
  intro bad
  have h := bad 3
  let e : {f : {f : Affine // comp f f = f} // (0 : ℕ) = 3} ≃ Empty :=
    { toFun := fun f => False.elim ((by decide : (0 : ℕ) ≠ 3) f.property)
      invFun := Empty.elim
      left_inv := fun f => False.elim ((by decide : (0 : ℕ) ≠ 3) f.property)
      right_inv := fun x => nomatch x }
  change Fintype.card {f : {f : Affine // comp f f = f} // (0 : ℕ) = 3} = 1 at h
  rw [Fintype.card_congr e, Fintype.card_empty] at h
  exact Nat.zero_ne_one h

private theorem rank_dependence : ObservationalDependence rankSignature rankActual := by
  intro role
  refine ⟨(), fixedPoint, resetPoint, ?_⟩
  change rank fixedPoint.val ≠ rank resetPoint.val
  decide +kernel

def rankFamily : Registration rankArena (type_of% @idempotents_by_rank) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@idempotents_by_rank, rankErased, rank_rejected⟩
  sensitivity := sensitivity rankArena.Law rankActual rankErased rank_rejected
  dependence := rank_dependence

def byRankAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotents_by_rank) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.idempotents_by_rank.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Idempotents.rankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rankArena ⟨rankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature (fun _ _ f => rank f.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Idempotents

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.TwoProbes

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
  (Affine eval addCell constant identity two_probe_reconstruct eq_iff_two_probes)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev probeSignature : Signature where
  Params := Unit
  State _ := Affine
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Cell
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization probeSignature :=
  realize probeSignature (fun role => match role with
    | true => fun _ f => eval f (1, 1, 1)
    | false => fun _ f => eval f (0, 0, 0))
    (fun e => nomatch e)

private def replaced (role : Bool) (value : Cell) : Realization probeSignature :=
  realize probeSignature (fun r p f => if r = role then value else actual.readout r p f)
    (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence probeSignature actual := by
  intro role
  refine ⟨(), constant (0, 0, 0), constant (1, 0, 0), ?_⟩
  cases role <;> decide +kernel

private theorem fixed_elsewhere (role : Bool) (value : Cell) (other : Bool) (different : other ≠ role) :
    actual.readout other = (replaced role value).readout other := by
  funext p f
  simp [replaced, realize, different]

private abbrev reconstructArena : Arena where
  signature := probeSignature
  Law O := ∀ f : Affine,
    (⟨addCell (O.readout true () f) (O.readout false () f), O.readout false () f⟩ : Affine) = f

private theorem reconstruct_rejected (role : Bool) :
    ¬ reconstructArena.Law (replaced role (1, 0, 0)) := by
  intro law
  have atZero := law (constant (0, 0, 0))
  cases role <;> revert atZero <;> decide +kernel

def reconstructFamily : Registration reconstructArena (type_of% two_probe_reconstruct) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_probe_reconstruct, replaced true (1, 0, 0), reconstruct_rejected true⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨replaced role (1, 0, 0), fixed_elsewhere role (1, 0, 0), rfl,
        reconstruct_rejected role⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def reconstructAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    two_probe_reconstruct (Realization probeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.two_probe_reconstruct.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.TwoProbes.reconstructFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reconstructArena⟩
  objectArena := .source ⟨reconstructArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source reconstructArena ⟨reconstructFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize probeSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    -- The compiled Fintype Bool lists true before false. The false readout is
    -- used twice, so a single replacement changes both uses of that probe.
    readouts := #[
      { path := #["body", "fn", "arg", "fn", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "fn", "arg", "fn", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev equalityArena : Arena where
  signature := probeSignature
  Law O := ∀ g f : Affine,
    g = f ↔ O.readout false () g = O.readout false () f ∧ O.readout true () g = O.readout true () f

private theorem equality_rejected (role : Bool) :
    ¬ equalityArena.Law (replaced role (0, 0, 0)) := by
  intro law
  cases role
  · have eq := (law identity (constant (1, 1, 1))).2 (by decide +kernel)
    revert eq
    decide +kernel
  · have eq := (law identity (constant (0, 0, 0))).2 (by decide +kernel)
    revert eq
    decide +kernel

def equalityFamily : Registration equalityArena (type_of% eq_iff_two_probes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨eq_iff_two_probes, replaced true (0, 0, 0), equality_rejected true⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨replaced role (0, 0, 0), fixed_elsewhere role (0, 0, 0), rfl,
        equality_rejected role⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def equalityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    eq_iff_two_probes (Realization probeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.eq_iff_two_probes.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.TwoProbes.equalityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨equalityArena⟩
  objectArena := .source ⟨equalityArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source equalityArena ⟨equalityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize probeSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    -- Each selected observation is applied to both affine states in the law.
    readouts := #[
      { path := #["body", "body", "arg", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.TwoProbes

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankStratum

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev rankSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => ℕ)

private def actual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e)

private def erased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := rankSignature
  Law O := ∀ r : ℕ,
    Fintype.card {f : Affine // O.readout () () f = r} = Nat.choose 3 r * 3 ^ r * 64

private theorem erasure_rejected : ¬ arena.Law erased := by
  intro bad
  have h := bad 3
  change Fintype.card {f : Affine // (0 : ℕ) = 3} = 1728 at h
  let : IsEmpty {f : Affine // (0 : ℕ) = 3} :=
    ⟨fun f => Nat.zero_ne_add_one (n := 2) f.property⟩
  rw [Fintype.card_of_isEmpty] at h
  exact (by decide : (0 : ℕ) ≠ 1728) h

private theorem depends_on_rank : ObservationalDependence rankSignature actual := by
  intro role
  cases role
  refine ⟨(), identity, constant (0, 0, 0), ?_⟩
  change rank identity ≠ rank (constant (0, 0, 0))
  decide +kernel

def family : Registration arena (type_of% @rank_stratum_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_stratum_card, erased, erasure_rejected⟩
  sensitivity := sensitivity arena.Law actual erased erasure_rejected
  dependence := depends_on_rank

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_stratum_card) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.rank_stratum_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankStratum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankStratum
