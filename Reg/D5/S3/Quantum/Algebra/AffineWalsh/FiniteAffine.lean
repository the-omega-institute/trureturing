import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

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

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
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

private theorem depends_on_rank : ObservationalDependence rankSignature actual := by
  intro role
  cases role
  refine ⟨(), identity, constant (0, 0, 0), ?_⟩
  change rank identity ≠ rank (constant (0, 0, 0))
  decide +kernel

private abbrev fiberArena : Arena where
  signature := rankSignature
  Law O := ∀ (f : Affine) {y : Cell}, y ∈ Set.range (eval f) →
    Fintype.card {x : Cell // eval f x = y} = 4 ^ (3 - O.readout () () f)

private theorem fiber_erasure_rejected : ¬ fiberArena.Law erased := by
  intro bad
  let y : Cell := (0, 0, 0)
  have hy : y ∈ Set.range (eval identity) := ⟨y, eval_identity y⟩
  have hErased := bad identity hy
  have hActual := fiber_card identity hy
  change Fintype.card {x : Cell // eval identity x = y} = 64 at hErased
  change Fintype.card {x : Cell // eval identity x = y} = 1 at hActual
  exact (by decide : (1 : ℕ) ≠ 64) (hActual.symm.trans hErased)

def fiberFamily : Registration fiberArena (type_of% @fiber_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fiber_card, erased, fiber_erasure_rejected⟩
  sensitivity := sensitivity fiberArena.Law actual erased fiber_erasure_rejected
  dependence := depends_on_rank

def fiberAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiber_card) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.fiber_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality.fiberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fiberArena⟩
  objectArena := .source ⟨fiberArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source fiberArena ⟨fiberFamily⟩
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
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev imageArena : Arena where
  signature := rankSignature
  Law O := ∀ f : Affine, (Finset.univ.image (eval f)).card = 4 ^ O.readout () () f

private theorem image_erasure_rejected : ¬ imageArena.Law erased := by
  intro bad
  have hErased := bad identity
  have hActual := image_card identity
  change (Finset.univ.image (eval identity)).card = 1 at hErased
  change (Finset.univ.image (eval identity)).card = 64 at hActual
  exact (by decide : (64 : ℕ) ≠ 1) (hActual.symm.trans hErased)

def imageFamily : Registration imageArena (type_of% @image_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@image_card, erased, image_erasure_rejected⟩
  sensitivity := sensitivity imageArena.Law actual erased image_erasure_rejected
  dependence := depends_on_rank

def imageAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@image_card) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.image_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality.imageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨imageArena⟩
  objectArena := .source ⟨imageArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source imageArena ⟨imageFamily⟩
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
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.CompositionSupport

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev supportSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Finset (Fin 3))

private def actual : Realization supportSignature :=
  realize supportSignature (fun _ g f => support (comp g f)) (fun e => nomatch e)

private def erased : Realization supportSignature :=
  realize supportSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := supportSignature
  Law O := ∀ g f : Affine, O.readout () g f = support g ∩ support f

private theorem erasure_rejected : ¬ arena.Law erased := by
  intro bad
  have h := bad identity identity
  change ∅ = support identity ∩ support identity at h
  exact (by decide +kernel : (∅ : Finset (Fin 3)) ≠ support identity ∩ support identity) h

private theorem depends_on_support : ObservationalDependence supportSignature actual := by
  intro role
  cases role
  refine ⟨identity, identity, constant (0, 0, 0), ?_⟩
  change support (comp identity identity) ≠ support (comp identity (constant (0, 0, 0)))
  decide +kernel

def family : Registration arena (type_of% @support_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@support_comp, erased, erasure_rejected⟩
  sensitivity := sensitivity arena.Law actual erased erasure_rejected
  dependence := depends_on_support

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@support_comp) (Realization supportSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.support_comp.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.CompositionSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature (fun _ g f => support (comp g f)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.CompositionSupport

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev zeroCell : Cell := (0, 0, 0)
private abbrev otherCell : Cell := (1, 0, 0)

private abbrev outputSignature : Signature :=
  signature Affine (fun _ => Cell) (fun _ => Cell)

private def outputActual : Realization outputSignature :=
  realize outputSignature (fun _ f x => eval f x) (fun e => nomatch e)

private def outputErased : Realization outputSignature :=
  realize outputSignature (fun _ _ _ => zeroCell) (fun e => nomatch e)

private abbrev compConstantArena : Arena where
  signature := outputSignature
  Law O := ∀ (f : Affine) (x : Cell), comp f (constant x) = constant (O.readout () f x)

private theorem comp_constant_erasure_rejected : ¬ compConstantArena.Law outputErased := by
  intro bad
  have h := bad identity otherCell
  rw [comp_constant, eval_identity] at h
  exact (by decide +kernel : constant otherCell ≠ constant zeroCell) h

private theorem output_dependence : ObservationalDependence outputSignature outputActual := by
  intro role
  cases role
  refine ⟨identity, zeroCell, otherCell, ?_⟩
  change eval identity zeroCell ≠ eval identity otherCell
  simp only [eval_identity]
  decide

def compConstantFamily : Registration compConstantArena (type_of% @comp_constant) where
  actual := outputActual
  bridge := Iff.rfl
  variation := ⟨@comp_constant, outputErased, comp_constant_erasure_rejected⟩
  sensitivity := sensitivity compConstantArena.Law outputActual outputErased
    comp_constant_erasure_rejected
  dependence := output_dependence

def compConstantAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comp_constant) (Realization outputSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.comp_constant.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants.compConstantFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compConstantArena⟩
  objectArena := .source ⟨compConstantArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source compConstantArena ⟨compConstantFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outputSignature (fun _ f x => eval f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev leftZeroSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Affine)

private def leftZeroActual : Realization leftZeroSignature :=
  realize leftZeroSignature (fun _ f g => comp f g) (fun e => nomatch e)

private def leftZeroErased : Realization leftZeroSignature :=
  realize leftZeroSignature (fun _ _ _ => constant zeroCell) (fun e => nomatch e)

private abbrev leftZeroArena : Arena where
  signature := leftZeroSignature
  Law O := ∀ f : Affine, (∀ g : Affine, O.readout () f g = f) ↔ ∃ x, f = constant x

private theorem left_zero_erasure_rejected : ¬ leftZeroArena.Law leftZeroErased := by
  intro bad
  have h := ((bad (constant otherCell)).2 ⟨otherCell, rfl⟩) identity
  exact (by decide +kernel : constant zeroCell ≠ constant otherCell) h

private theorem left_zero_dependence : ObservationalDependence leftZeroSignature leftZeroActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant zeroCell, ?_⟩
  change comp identity identity ≠ comp identity (constant zeroCell)
  decide +kernel

def leftZeroFamily : Registration leftZeroArena (type_of% @left_zero_iff) where
  actual := leftZeroActual
  bridge := Iff.rfl
  variation := ⟨@left_zero_iff, leftZeroErased, left_zero_erasure_rejected⟩
  sensitivity := sensitivity leftZeroArena.Law leftZeroActual leftZeroErased
    left_zero_erasure_rejected
  dependence := left_zero_dependence

def leftZeroAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@left_zero_iff) (Realization leftZeroSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.left_zero_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants.leftZeroFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leftZeroArena⟩
  objectArena := .source ⟨leftZeroArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source leftZeroArena ⟨leftZeroFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leftZeroSignature (fun _ f g => comp f g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev idealSignature : Signature :=
  signature Affine (fun _ => Cell) (fun _ => Affine)

private def idealActual : Realization idealSignature :=
  realize idealSignature (fun _ f x => comp f (constant x)) (fun e => nomatch e)

private def idealErased : Realization idealSignature :=
  realize idealSignature (fun _ _ _ => identity) (fun e => nomatch e)

private abbrev idealArena : Arena where
  signature := idealSignature
  Law O :=
    (∀ f x, O.readout () f x ∈ Set.range constant ∧
      comp (constant x) f ∈ Set.range constant) ∧
    ∀ I : Set Affine, I.Nonempty →
      (∀ f g, g ∈ I → comp f g ∈ I) →
      (∀ f g, f ∈ I → comp f g ∈ I) → Set.range constant ⊆ I

private theorem ideal_erasure_rejected : ¬ idealArena.Law idealErased := by
  intro bad
  have h := (bad.1 identity zeroCell).1
  change identity ∈ Set.range constant at h
  obtain ⟨x, hx⟩ := h
  have hScale := congrArg (fun f : Affine => f.scale.1) hx
  exact (by decide : (0 : Fin 4) ≠ 1) hScale

private theorem ideal_dependence : ObservationalDependence idealSignature idealActual := by
  intro role
  cases role
  refine ⟨identity, zeroCell, otherCell, ?_⟩
  change comp identity (constant zeroCell) ≠ comp identity (constant otherCell)
  simp only [comp_constant, eval_identity]
  decide +kernel

def idealFamily : Registration idealArena (type_of% @constant_ideal) where
  actual := idealActual
  bridge := Iff.rfl
  variation := ⟨@constant_ideal, idealErased, ideal_erasure_rejected⟩
  sensitivity := sensitivity idealArena.Law idealActual idealErased ideal_erasure_rejected
  dependence := ideal_dependence

def idealAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@constant_ideal) (Realization idealSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.constant_ideal.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants.idealFamily
  realizationSource := none
  generated := false
  arena := .source ⟨idealArena⟩
  objectArena := .source ⟨idealArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source idealArena ⟨idealFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize idealSignature (fun _ f x => comp f (constant x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev compRankSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => ℕ)

private def compRankActual : Realization compRankSignature :=
  realize compRankSignature (fun _ g f => rank (comp g f)) (fun e => nomatch e)

private def compRankErased : Realization compRankSignature :=
  realize compRankSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev compRankArena : Arena where
  signature := compRankSignature
  Law O := ∀ g f : Affine, O.readout () g f ≤ min (rank g) (rank f)

private theorem comp_rank_erasure_rejected : ¬ compRankArena.Law compRankErased := by
  intro bad
  have h := bad (constant (0, 0, 0)) identity
  change (1 : ℕ) ≤ 0 at h
  exact (by decide : ¬ (1 : ℕ) ≤ 0) h

private theorem comp_rank_dependence : ObservationalDependence compRankSignature compRankActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant (0, 0, 0), ?_⟩
  change rank (comp identity identity) ≠ rank (comp identity (constant (0, 0, 0)))
  decide +kernel

def compRankFamily : Registration compRankArena (type_of% @rank_comp_le) where
  actual := compRankActual
  bridge := Iff.rfl
  variation := ⟨@rank_comp_le, compRankErased, comp_rank_erasure_rejected⟩
  sensitivity := sensitivity compRankArena.Law compRankActual compRankErased
    comp_rank_erasure_rejected
  dependence := comp_rank_dependence

def compRankAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_comp_le) (Realization compRankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.rank_comp_le.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws.compRankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compRankArena⟩
  objectArena := .source ⟨compRankArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source compRankArena ⟨compRankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compRankSignature (fun _ g f => rank (comp g f)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev compSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Affine)

private def compActual : Realization compSignature :=
  realize compSignature (fun _ g f => comp g f) (fun e => nomatch e)

private def compErased : Realization compSignature :=
  realize compSignature (fun _ _ _ => identity) (fun e => nomatch e)

private abbrev rankDropArena : Arena where
  signature := compSignature
  Law O := ∀ g f : Affine, rank (comp g f) < rank f →
    ¬ Function.Injective (eval (O.readout () g f))

private theorem rank_drop_erasure_rejected : ¬ rankDropArena.Law compErased := by
  intro bad
  have hRank : rank (comp (constant (0, 0, 0)) identity) < rank identity := by decide +kernel
  have h := bad (constant (0, 0, 0)) identity hRank
  change ¬ Function.Injective (eval identity) at h
  apply h
  intro x y hxy
  simpa only [eval_identity] using hxy

private theorem comp_dependence : ObservationalDependence compSignature compActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant (0, 0, 0), ?_⟩
  change comp identity identity ≠ comp identity (constant (0, 0, 0))
  decide +kernel

def rankDropFamily : Registration rankDropArena (type_of% @rank_drop_noninjective) where
  actual := compActual
  bridge := Iff.rfl
  variation := ⟨@rank_drop_noninjective, compErased, rank_drop_erasure_rejected⟩
  sensitivity := sensitivity rankDropArena.Law compActual compErased rank_drop_erasure_rejected
  dependence := comp_dependence

def rankDropAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_drop_noninjective) (Realization compSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.rank_drop_noninjective.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws.rankDropFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankDropArena⟩
  objectArena := .source ⟨rankDropArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rankDropArena ⟨rankDropFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compSignature (fun _ g f => comp g f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rankSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => ℕ)

private def rankActual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e)

private def rankErased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev bijectiveArena : Arena where
  signature := rankSignature
  Law O := ∀ f : Affine, Function.Bijective (eval f) ↔ O.readout () () f = 3

private theorem rank_erasure_rejected : ¬ bijectiveArena.Law rankErased := by
  intro bad
  have hActual := (eval_bijective_iff_rank_three identity).2 (by decide +kernel)
  have h := (bad identity).1 hActual
  exact (by decide : (0 : ℕ) ≠ 3) h

private theorem rank_dependence : ObservationalDependence rankSignature rankActual := by
  intro role
  cases role
  refine ⟨(), identity, constant (0, 0, 0), ?_⟩
  change rank identity ≠ rank (constant (0, 0, 0))
  decide +kernel

def bijectiveFamily : Registration bijectiveArena (type_of% @eval_bijective_iff_rank_three) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@eval_bijective_iff_rank_three, rankErased, rank_erasure_rejected⟩
  sensitivity := sensitivity bijectiveArena.Law rankActual rankErased rank_erasure_rejected
  dependence := rank_dependence

def bijectiveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_bijective_iff_rank_three) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.eval_bijective_iff_rank_three.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws.bijectiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨bijectiveArena⟩
  objectArena := .source ⟨bijectiveArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source bijectiveArena ⟨bijectiveFamily⟩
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
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open private digitAt from D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine

set_option autoImplicit false

noncomputable section

private abbrev zeroCell : Cell := (0, 0, 0)
private abbrev otherCell : Cell := (1, 0, 0)

private abbrev inverseSignature : Signature :=
  signature Unit (fun _ => Arrow) (fun _ => Arrow)

private def inverseActual : Realization inverseSignature :=
  realize inverseSignature (fun _ _ f => Arrow.inv f) (fun e => nomatch e)

private def inverseErased : Realization inverseSignature :=
  realize inverseSignature (fun _ _ _ => Arrow.id zeroCell) (fun e => nomatch e)

private abbrev inverseArena : Arena where
  signature := inverseSignature
  Law O := ∀ f : Arrow,
    Arrow.comp (Arrow.id f.target) f = some f ∧ Arrow.comp f (Arrow.id f.source) = some f ∧
    Arrow.comp (O.readout () () f) f = some (Arrow.id f.source) ∧
    Arrow.comp f (Arrow.inv f) = some (Arrow.id f.target)

private theorem inverse_erasure_rejected : ¬ inverseArena.Law inverseErased := by
  intro bad
  let f : Arrow := ⟨zeroCell, otherCell⟩
  have h := (bad f).2.2.1
  change Arrow.comp (Arrow.id zeroCell) f = some (Arrow.id zeroCell) at h
  exact (by decide +kernel : Arrow.comp (Arrow.id zeroCell) f ≠ some (Arrow.id zeroCell)) h

private theorem inverse_dependence : ObservationalDependence inverseSignature inverseActual := by
  intro role
  cases role
  refine ⟨(), Arrow.id zeroCell, Arrow.id otherCell, ?_⟩
  change Arrow.inv (Arrow.id zeroCell) ≠ Arrow.inv (Arrow.id otherCell)
  decide +kernel

def inverseFamily : Registration inverseArena (type_of% @Arrow.identities_and_inverses) where
  actual := inverseActual
  bridge := Iff.rfl
  variation := ⟨@Arrow.identities_and_inverses, inverseErased, inverse_erasure_rejected⟩
  sensitivity := sensitivity inverseArena.Law inverseActual inverseErased inverse_erasure_rejected
  dependence := inverse_dependence

def inverseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Arrow.identities_and_inverses) (Realization inverseSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Arrow.identities_and_inverses.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.inverseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source inverseArena ⟨inverseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize inverseSignature (fun _ _ f => Arrow.inv f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev arrowCompSignature : Signature :=
  signature Arrow (fun _ => Arrow) (fun _ => Option Arrow)

private def arrowCompActual : Realization arrowCompSignature :=
  realize arrowCompSignature (fun _ g f => Arrow.comp g f) (fun e => nomatch e)

private def arrowCompErased : Realization arrowCompSignature :=
  realize arrowCompSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arrowAssocArena : Arena where
  signature := arrowCompSignature
  Law O := ∀ h g f : Arrow,
    (Arrow.comp h g).bind (fun j => Arrow.comp j f) = (O.readout () g f).bind (Arrow.comp h)

private theorem arrow_assoc_erasure_rejected : ¬ arrowAssocArena.Law arrowCompErased := by
  intro bad
  let a := Arrow.id zeroCell
  have h := bad a a a
  change some a = (none : Option Arrow) at h
  exact (by decide +kernel : some a ≠ (none : Option Arrow)) h

private theorem arrow_comp_dependence : ObservationalDependence arrowCompSignature arrowCompActual := by
  intro role
  cases role
  refine ⟨Arrow.id zeroCell, Arrow.id zeroCell, Arrow.id otherCell, ?_⟩
  change Arrow.comp (Arrow.id zeroCell) (Arrow.id zeroCell) ≠
    Arrow.comp (Arrow.id zeroCell) (Arrow.id otherCell)
  decide +kernel

def arrowAssocFamily : Registration arrowAssocArena (type_of% @Arrow.comp_assoc) where
  actual := arrowCompActual
  bridge := Iff.rfl
  variation := ⟨@Arrow.comp_assoc, arrowCompErased, arrow_assoc_erasure_rejected⟩
  sensitivity := sensitivity arrowAssocArena.Law arrowCompActual arrowCompErased
    arrow_assoc_erasure_rejected
  dependence := arrow_comp_dependence

def arrowAssocAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Arrow.comp_assoc) (Realization arrowCompSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Arrow.comp_assoc.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.arrowAssocFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arrowAssocArena⟩
  objectArena := .source ⟨arrowAssocArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arrowAssocArena ⟨arrowAssocFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arrowCompSignature (fun _ g f => Arrow.comp g f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev affineCompSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Affine)

private def affineCompActual : Realization affineCompSignature :=
  realize affineCompSignature (fun _ g f => comp g f) (fun e => nomatch e)

private def affineCompErased : Realization affineCompSignature :=
  realize affineCompSignature (fun _ _ _ => constant zeroCell) (fun e => nomatch e)

private abbrev affineAssocArena : Arena where
  signature := affineCompSignature
  Law O := ∀ h g f : Affine, comp (comp h g) f = comp h (O.readout () g f)

private theorem affine_assoc_erasure_rejected : ¬ affineAssocArena.Law affineCompErased := by
  intro bad
  have h := bad identity identity identity
  change identity = constant zeroCell at h
  exact (by decide +kernel : identity ≠ constant zeroCell) h

private theorem affine_comp_dependence : ObservationalDependence affineCompSignature affineCompActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant zeroCell, ?_⟩
  change comp identity identity ≠ comp identity (constant zeroCell)
  decide +kernel

def affineAssocFamily : Registration affineAssocArena (type_of% @comp_assoc) where
  actual := affineCompActual
  bridge := Iff.rfl
  variation := ⟨@comp_assoc, affineCompErased, affine_assoc_erasure_rejected⟩
  sensitivity := sensitivity affineAssocArena.Law affineCompActual affineCompErased
    affine_assoc_erasure_rejected
  dependence := affine_comp_dependence

def affineAssocAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comp_assoc) (Realization affineCompSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.comp_assoc.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.affineAssocFamily
  realizationSource := none
  generated := false
  arena := .source ⟨affineAssocArena⟩
  objectArena := .source ⟨affineAssocArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source affineAssocArena ⟨affineAssocFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize affineCompSignature (fun _ g f => comp g f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rankSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => ℕ)

private def rankActual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e)

private def rankErased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev unitArena : Arena where
  signature := rankSignature
  Law O := ∀ f : Affine, IsUnit f ↔ O.readout () () f = 3

private theorem unit_rank_erasure_rejected : ¬ unitArena.Law rankErased := by
  intro bad
  have hUnit : IsUnit identity := isUnit_one
  have h := (bad identity).1 hUnit
  exact (by decide : (0 : ℕ) ≠ 3) h

private theorem rank_dependence : ObservationalDependence rankSignature rankActual := by
  intro role
  cases role
  refine ⟨(), identity, constant zeroCell, ?_⟩
  change rank identity ≠ rank (constant zeroCell)
  decide +kernel

def unitRankFamily : Registration unitArena (type_of% @isUnit_iff_rank_three) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@isUnit_iff_rank_three, rankErased, unit_rank_erasure_rejected⟩
  sensitivity := sensitivity unitArena.Law rankActual rankErased unit_rank_erasure_rejected
  dependence := rank_dependence

def unitRankAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isUnit_iff_rank_three) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.isUnit_iff_rank_three.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.unitRankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unitArena⟩
  objectArena := .source ⟨unitArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source unitArena ⟨unitRankFamily⟩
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
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev squareSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => Affine)

private def squareActual : Realization squareSignature :=
  realize squareSignature (fun _ _ f => comp f f) (fun e => nomatch e)

private def squareErased : Realization squareSignature :=
  realize squareSignature (fun _ _ _ => identity) (fun e => nomatch e)

private abbrev idempotentArena : Arena where
  signature := squareSignature
  Law O := ∀ f : Affine, O.readout () () f = f ↔
    ∀ i : Fin 3, digitAt f.scale i = 0 ∨ (digitAt f.scale i = 1 ∧ digitAt f.shift i = 0)

private theorem square_erasure_rejected : ¬ idempotentArena.Law squareErased := by
  intro bad
  let f := constant zeroCell
  have hCoordinates := (idempotent_iff f).1 (by decide +kernel)
  have h := (bad f).2 hCoordinates
  exact (by decide +kernel : identity ≠ f) h

private theorem square_dependence : ObservationalDependence squareSignature squareActual := by
  intro role
  cases role
  refine ⟨(), identity, constant zeroCell, ?_⟩
  change comp identity identity ≠ comp (constant zeroCell) (constant zeroCell)
  decide +kernel

def idempotentFamily : Registration idempotentArena (type_of% @idempotent_iff) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨@idempotent_iff, squareErased, square_erasure_rejected⟩
  sensitivity := sensitivity idempotentArena.Law squareActual squareErased square_erasure_rejected
  dependence := square_dependence

def idempotentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_iff) (Realization squareSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.idempotent_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.idempotentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨idempotentArena⟩
  objectArena := .source ⟨idempotentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source idempotentArena ⟨idempotentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ _ f => comp f f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.ActionComposition

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev actionSignature : Signature :=
  signature (Σ _ : Affine, Affine) (fun _ => Cell) (fun _ => Cell)

private def actual : Realization actionSignature :=
  realize actionSignature (fun _ p x => eval (comp p.1 p.2) x) (fun e => nomatch e)

private def erased : Realization actionSignature :=
  realize actionSignature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := actionSignature
  Law O := ∀ (g f : Affine) (x : Cell), O.readout () ⟨g, f⟩ x = eval g (eval f x)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hit := law identity identity (1, 0, 0)
  change (0, 0, 0) = eval identity (eval identity (1, 0, 0)) at hit
  simp only [eval_identity] at hit
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst hit)

private theorem actual_depends : ObservationalDependence actionSignature actual := by
  intro _
  refine ⟨⟨identity, identity⟩, (0, 0, 0), (1, 0, 0), ?_⟩
  change eval (comp identity identity) (0, 0, 0) ≠ eval (comp identity identity) (1, 0, 0)
  simp only [eval_comp, eval_identity]
  decide

def family : Registration arena (type_of% @eval_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_comp, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_comp) (Realization actionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.eval_comp.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.ActionComposition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actionSignature (fun _ p x => eval (comp p.1 p.2) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.ActionComposition

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixComposition

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell CellMatrix forwardAffine)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev matrixSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => CellMatrix)

private def actual : Realization matrixSignature :=
  realize matrixSignature
    (fun _ g f => forwardAffine g.scale g.shift * forwardAffine f.scale f.shift)
    (fun e => nomatch e)

private def erased : Realization matrixSignature :=
  realize matrixSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := matrixSignature
  Law O := ∀ g f : Affine,
    O.readout () g f = forwardAffine (comp g f).scale (comp g f).shift

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hit := law identity identity
  change (0 : CellMatrix) = forwardAffine (comp identity identity).scale
    (comp identity identity).shift at hit
  rw [← forwardAffine_mul, forwardAffine_identity, one_mul] at hit
  exact zero_ne_one hit

private theorem actual_depends : ObservationalDependence matrixSignature actual := by
  intro _
  let origin : Cell := (0, 0, 0)
  let reset := constant (1, 0, 0)
  refine ⟨identity, identity, reset, ?_⟩
  change forwardAffine identity.scale identity.shift * forwardAffine identity.scale identity.shift ≠
    forwardAffine identity.scale identity.shift * forwardAffine reset.scale reset.shift
  simp only [forwardAffine_identity, one_mul]
  intro equal
  exact (by decide +kernel :
    (1 : CellMatrix) origin origin ≠ forwardAffine reset.scale reset.shift origin origin)
    (congrFun (congrFun equal origin) origin)

def family : Registration arena (type_of% @forwardAffine_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forwardAffine_mul, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forwardAffine_mul) (Realization matrixSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.forwardAffine_mul.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixComposition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature
    (fun _ g f => forwardAffine g.scale g.shift * forwardAffine f.scale f.shift)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixComposition

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixIdentity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell CellMatrix forwardAffine)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev matrixSignature : Signature :=
  signature Unit (fun _ => Cell) (fun _ => CellMatrix)

private def actual : Realization matrixSignature :=
  realize matrixSignature (fun _ _ b => forwardAffine identity.scale b) (fun e => nomatch e)

private def erased : Realization matrixSignature :=
  realize matrixSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := matrixSignature
  Law O := O.readout () () identity.shift = 1

private theorem erased_fails : ¬ arena.Law erased :=
  zero_ne_one

private theorem actual_depends : ObservationalDependence matrixSignature actual := by
  intro _
  refine ⟨(), (0, 0, 0), (1, 0, 0), ?_⟩
  change forwardAffine identity.scale (0, 0, 0) ≠ forwardAffine identity.scale (1, 0, 0)
  intro equal
  exact (by decide +kernel :
    forwardAffine identity.scale (0, 0, 0) (0, 0, 0) (0, 0, 0) ≠
    forwardAffine identity.scale (1, 0, 0) (0, 0, 0) (0, 0, 0))
    (congrFun (congrFun equal (0, 0, 0)) (0, 0, 0))

def family : Registration arena (type_of% @forwardAffine_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forwardAffine_identity, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forwardAffine_identity) (Realization matrixSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.forwardAffine_identity.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature (fun _ _ b => forwardAffine identity.scale b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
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

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixIdentity
