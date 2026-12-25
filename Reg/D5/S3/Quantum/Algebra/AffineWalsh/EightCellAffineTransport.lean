import D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.EightCellCoupling
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open scoped D5.S3.Quantum.Algebra.AffineWalsh

set_option autoImplicit false
set_option relaxedAutoImplicit false

open private neighboringShearEquiv transport intoSplit diagonal_split_exact from D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport

noncomputable section

private abbrev StateMonoid := Submonoid (Function.End EightCellCoupling.State)

namespace LaneIndex

private abbrev laneSignature : Signature :=
  signature Unit (fun _ => Fin 24) (fun _ => Nat)

private def laneReadout : Realization laneSignature :=
  realize laneSignature (fun _ _ i => i.val) (fun e => nomatch e)

private def emptyLane : Realization laneSignature :=
  realize laneSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem lane_depends : ObservationalDependence laneSignature laneReadout := by
  rintro ⟨⟩
  exact ⟨(), 0, 1, by decide +kernel⟩

private abbrev arena : Arena where
  signature := laneSignature
  Law R := ∀ (c : Fin 8) (j : Fin 3), R.readout () () (laneIndex (c, j)) = c.val + 8 * j.val

private theorem erased_fails : ¬ arena.Law emptyLane := by
  intro h
  exact Nat.zero_ne_one (h 1 0)

def family : Registration arena (type_of% @laneIndex_value) where
  actual := laneReadout
  bridge := Iff.rfl
  variation := ⟨@laneIndex_value, emptyLane, erased_fails⟩
  sensitivity := sensitivity arena.Law laneReadout emptyLane erased_fails
  dependence := lane_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@laneIndex_value) (Realization laneSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellCoupling.laneIndex_value.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport.LaneIndex.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize laneSignature laneReadout.readout laneReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end LaneIndex

namespace ActionTransport

private abbrev stateSignature : Signature :=
  signature (Fin 8 → FiniteAffine.Affine) (fun _ => EightCellCoupling.State)
    (fun _ => Lanes)

private def stateReadout : Realization stateSignature :=
  realize stateSignature (fun _ f x => coordinates (action f x)) (fun e => nomatch e)

private def zeroState : Realization stateSignature :=
  realize stateSignature (fun _ _ _ => coordinates (fun _ => (0,0,0))) (fun e => nomatch e)

private theorem state_depends : ObservationalDependence stateSignature stateReadout := by
  rintro ⟨⟩
  let zero : EightCellCoupling.State := fun _ => (0,0,0)
  let one : EightCellCoupling.State := fun _ => (1,1,1)
  refine ⟨fun _ => FiniteAffine.identity, zero, one, ?_⟩
  intro eq
  have e := coordinates.injective eq
  have p := congrArg (fun s : EightCellCoupling.State => (s 0).1) e
  change (FiniteAffine.eval FiniteAffine.identity (0,0,0)).1 =
    (FiniteAffine.eval FiniteAffine.identity (1,1,1)).1 at p
  simp only [FiniteAffine.eval_identity] at p
  exact (by decide : (0 : Fin 4) ≠ 1) p

private abbrev arena : Arena where
  signature := stateSignature
  Law R := ∀ (f : Fin 8 → FiniteAffine.Affine) (x : EightCellCoupling.State) (i : Fin 24),
      R.readout () f x i =
        chapterAffineCoordinates (f (laneIndex.symm i).1) (laneIndex.symm i).2 (coordinates x i)

private theorem erased_fails : ¬ arena.Law zeroState := by
  intro h
  let f : Fin 8 → FiniteAffine.Affine := fun _ => FiniteAffine.identity
  let x : EightCellCoupling.State := fun _ => (1,1,1)
  have eq := (h f x 0).trans (action_transport f x 0).symm
  change coordinates (fun _ => (0,0,0)) 0 = coordinates (action f x) 0 at eq
  have p := fieldDigit.injective (show fieldDigit 0 = fieldDigit 1 from eq)
  exact (by decide : (0 : Fin 4) ≠ 1) p

def family : Registration arena (type_of% @action_transport) where
  actual := stateReadout
  bridge := Iff.rfl
  variation := ⟨@action_transport, zeroState, erased_fails⟩
  sensitivity := sensitivity arena.Law stateReadout zeroState erased_fails
  dependence := state_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@action_transport) (Realization stateSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellCoupling.action_transport.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport.ActionTransport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stateSignature stateReadout.readout stateReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end ActionTransport

namespace NeighboringShear

private abbrev shearSignature : Signature :=
  signature Unit (fun _ => EightCellCoupling.State) (fun _ => EightCellCoupling.State)

private def shearReadout : Realization shearSignature :=
  realize shearSignature (fun _ _ x => neighboringShear x) (fun e => nomatch e)

private def zeroShear : Realization shearSignature :=
  realize shearSignature (fun _ _ _ => coordinates.symm (fun _ => 0)) (fun e => nomatch e)

private def sampleZero : EightCellCoupling.State := coordinates.symm (fun _ => 0)

private def sampleOne : EightCellCoupling.State := coordinates.symm (fun _ => 1)

private theorem shear_depends : ObservationalDependence shearSignature shearReadout := by
  rintro ⟨⟩
  refine ⟨(), sampleZero, sampleOne, ?_⟩
  intro eq
  have h := congrArg (fun x : EightCellCoupling.State => coordinates x 1) eq
  change coordinates (neighboringShear sampleZero) 1 =
    coordinates (neighboringShear sampleOne) 1 at h
  rw [(neighboringShear_lanes sampleZero).2 1 (by decide),
    (neighboringShear_lanes sampleOne).2 1 (by decide)] at h
  simp [sampleZero, sampleOne] at h

private abbrev arena : Arena where
  signature := shearSignature
  Law R := ∀ x : EightCellCoupling.State,
      coordinates (R.readout () () x) 0 = coordinates x 0 + coordinates x 1 ∧
      ∀ i : Fin 24, i ≠ 0 → coordinates (neighboringShear x) i = coordinates x i

private theorem erased_fails : ¬ arena.Law zeroShear := by
  intro h
  let x : EightCellCoupling.State := coordinates.symm (fun i => if i = 0 then 1 else 0)
  have eq := (h x).1
  change coordinates (coordinates.symm (fun _ => 0)) 0 = coordinates x 0 + coordinates x 1 at eq
  simp [x] at eq

def family : Registration arena (type_of% @neighboringShear_lanes) where
  actual := shearReadout
  bridge := Iff.rfl
  variation := ⟨@neighboringShear_lanes, zeroShear, erased_fails⟩
  sensitivity := sensitivity arena.Law shearReadout zeroShear erased_fails
  dependence := shear_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@neighboringShear_lanes) (Realization shearSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellCoupling.neighboringShear_lanes.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport.NeighboringShear.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shearSignature shearReadout.readout shearReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end NeighboringShear

namespace StrictStateMonoid

private abbrev ltSignature : Signature :=
  signature Unit (fun _ => StateMonoid) (fun _ => StateMonoid → Prop)

private def ltReadout : Realization ltSignature :=
  realize ltSignature (fun _ _ S T => S < T) (fun e => nomatch e)

private def emptyLt : Realization ltSignature :=
  realize ltSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem lt_depends : ObservationalDependence ltSignature ltReadout := by
  rintro ⟨⟩
  refine ⟨(), base, shearClosure, ?_⟩
  intro eq
  have h := congrFun eq shearClosure
  exact (lt_irrefl shearClosure) (Eq.mp h base_lt_shearClosure)

private abbrev arena : Arena where
  signature := ltSignature
  Law R := R.readout () () base shearClosure

private theorem erased_fails : ¬ arena.Law emptyLt := by
  intro h
  exact h

def family : Registration arena (type_of% @base_lt_shearClosure) where
  actual := ltReadout
  bridge := Iff.rfl
  variation := ⟨@base_lt_shearClosure, emptyLt, erased_fails⟩
  sensitivity := sensitivity arena.Law ltReadout emptyLt erased_fails
  dependence := lt_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@base_lt_shearClosure) (Realization ltSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellCoupling.base_lt_shearClosure.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport.StrictStateMonoid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ltSignature ltReadout.readout ltReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end StrictStateMonoid

namespace UnchangedConjugation

private abbrev conjugationSignature : Signature :=
  signature Unit (fun _ => EightCellCoupling.State ≃ EightCellCoupling.State) (fun _ => StateMonoid)

private def conjugated : Realization conjugationSignature :=
  realize conjugationSignature (fun _ _ e => base.map (transport e).toMonoidHom)
    (fun e => nomatch e)

private def actionUnchanged : Realization conjugationSignature :=
  realize conjugationSignature (fun _ _ _ => base) (fun e => nomatch e)

private theorem conjugatedAction_has_cross_lane_map :
    ∃ f ∈ conjugatedAction, f ∉ base := by
  obtain ⟨f, hf, hCross⟩ :=
    CoupledLaneGenerators.shearConjugate_has_cross_lane_map (ι := Fin 22) (K := Scalar)
  refine ⟨intoSplit.symm f, ⟨f, hf, rfl⟩, ?_⟩
  intro hb
  apply hCross
  rw [← diagonal_split_exact]
  exact ⟨intoSplit.symm f, hb, intoSplit.apply_symm_apply f⟩

private theorem action_ne_base : conjugatedAction ≠ base := by
  intro eq
  obtain ⟨f, hf, hnot⟩ := conjugatedAction_has_cross_lane_map
  exact hnot (eq ▸ hf)

private theorem conjugation_depends : ObservationalDependence conjugationSignature conjugated := by
  rintro ⟨⟩
  refine ⟨(), neighboringShearEquiv, Equiv.refl _, ?_⟩
  intro eq
  change base.map (transport neighboringShearEquiv).toMonoidHom =
    base.map (transport (Equiv.refl EightCellCoupling.State)).toMonoidHom at eq
  change base.map (transport neighboringShearEquiv).toMonoidHom =
    base.map (MonoidHom.id (Function.End EightCellCoupling.State)) at eq
  exact action_ne_base (conjugatedAction_eq_original_conjugate.trans
    (eq.trans (Submonoid.map_id base)))

private abbrev arena : Arena where
  signature := conjugationSignature
  Law R := conjugatedAction = R.readout () () neighboringShearEquiv

private theorem erased_fails : ¬ arena.Law actionUnchanged := by
  intro h
  exact action_ne_base h

def family : Registration arena (type_of% @conjugatedAction_eq_original_conjugate) where
  actual := conjugated
  bridge := Iff.rfl
  variation := ⟨@conjugatedAction_eq_original_conjugate, actionUnchanged, erased_fails⟩
  sensitivity := sensitivity arena.Law conjugated actionUnchanged erased_fails
  dependence := conjugation_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjugatedAction_eq_original_conjugate) (Realization conjugationSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellCoupling.conjugatedAction_eq_original_conjugate.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport.UnchangedConjugation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize conjugationSignature conjugated.readout conjugated.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end UnchangedConjugation

namespace ExchangeTransport

private abbrev SplitState := Scalar × Scalar × (Fin 22 → Scalar)

private abbrev SplitMonoid := Submonoid (Function.End SplitState)

private def originalClosure : StateMonoid :=
  Submonoid.closure (insert neighboringExchange (base : Set (Function.End EightCellCoupling.State)))

private def modelClosure : SplitMonoid :=
  Submonoid.closure (insert (CoupledLaneGenerators.exchange : Function.End SplitState)
    CoupledLaneGenerators.diagonalMaps)

private abbrev exchangeSignature : Signature :=
  signature Unit (fun _ => StateMonoid) (fun _ => SplitMonoid)

private def mapReadout : Realization exchangeSignature :=
  realize exchangeSignature (fun _ _ S => S.map intoSplit.toMonoidHom) (fun e => nomatch e)

private def bottomReadout : Realization exchangeSignature :=
  realize exchangeSignature (fun _ _ _ => ⊥) (fun e => nomatch e)

private theorem modelClosure_ne_bot : modelClosure ≠ ⊥ := by
  intro h
  have member : (CoupledLaneGenerators.exchange : Function.End SplitState) ∈ modelClosure :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  rw [h, Submonoid.mem_bot] at member
  have different := congrArg (fun f : Function.End SplitState => (f (0, 1, fun _ => 0)).1) member
  exact one_ne_zero different

private theorem map_depends : ObservationalDependence exchangeSignature mapReadout := by
  rintro ⟨⟩
  refine ⟨(), originalClosure, ⊥, ?_⟩
  intro h
  change originalClosure.map intoSplit.toMonoidHom = (⊥ : StateMonoid).map intoSplit.toMonoidHom at h
  rw [Submonoid.map_bot] at h
  exact modelClosure_ne_bot (exchangeClosure_transport.symm.trans h)

private abbrev arena : Arena where
  signature := exchangeSignature
  Law R := R.readout () () originalClosure = modelClosure

private theorem erased_fails : ¬ arena.Law bottomReadout := by
  intro h
  exact modelClosure_ne_bot h.symm

def family : Registration arena (type_of% @exchangeClosure_transport) where
  actual := mapReadout
  bridge := Iff.rfl
  variation := ⟨@exchangeClosure_transport, bottomReadout, erased_fails⟩
  sensitivity := sensitivity arena.Law mapReadout bottomReadout erased_fails
  dependence := map_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exchangeClosure_transport) (Realization exchangeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellCoupling.exchangeClosure_transport.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport.ExchangeTransport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exchangeSignature mapReadout.readout mapReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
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
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end ExchangeTransport

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.EightCellAffineTransport
