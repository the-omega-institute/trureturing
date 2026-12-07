import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the supplied base labeling at the length-sixteen attachment clause. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Type (fun V => V → ℤ) (fun V => V → ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ g => g) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
        (Fintype.card V = 4 →
          ∃ h, WeightedSum.UnshiftedAttachment 4 G (R.readout () V g)
            (WeightedSum.cycles 1 16) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 L) h) →
          4 ≤ Fintype.card V ∧ 16 ≤ L)) ∧
    (let G : Digraph (Fin 4) := ⊥
     let g : Fin 4 → ℤ := fun i => i.val + 1
     Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
       ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 16) h)

private theorem zero_fails : ¬ arena.Law zero := by
  intro h
  let G : Digraph (Fin 4) := ⊥
  let g (i : Fin 4) : ℤ := i.val + 1
  have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
  obtain ⟨_, hh⟩ := (h.1 G g hG (edgeless_ddm 4)).1 (by simp)
  have inj := hh.2.2.2.1.1.injOn
  let a : Fin 4 ⊕ WeightedSum.Positions 1 16 := .inl 0
  let b : Fin 4 ⊕ WeightedSum.Positions 1 16 := .inl 1
  have hab : a = b := inj (Set.mem_univ a) (Set.mem_univ b) rfl
  exact (by decide : (0 : Fin 4) ≠ 1) (Sum.inl.inj hab)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨Fin 4, (fun i => i.val + 1), (fun _ => 0), ?_⟩
  intro h
  have h0 : (1 : ℤ) = 0 := congrFun h (0 : Fin 4)
  omega

def family : Registration arena (type_of% @oneCycle_fourNode_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨oneCycle_fourNode_minimum, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneCycle_fourNode_minimum) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum.oneCycle_fourNode_minimum
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ g => g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum
