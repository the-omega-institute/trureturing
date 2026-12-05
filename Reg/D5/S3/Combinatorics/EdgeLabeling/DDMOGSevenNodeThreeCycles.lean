import D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the supplied base labeling at the length-eight attachment clause. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles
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
        (Fintype.card V = 8 ∨ Fintype.card V = 9 →
          ∃ h, WeightedSum.UnshiftedAttachment 7 G (R.readout () V g)
            (WeightedSum.cycles 3 8) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 7 G g (WeightedSum.cycles 3 L) h) →
          7 ≤ Fintype.card V ∧ 8 ≤ L)) ∧
    (∃ (G : Digraph (Fin 8)) (g : Fin 8 → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        ∃ h, WeightedSum.UnshiftedAttachment 7 G g (WeightedSum.cycles 3 8) h)

private theorem zero_fails : ¬ arena.Law zero := by
  intro h
  let G : Digraph (Fin 8) := ⊥
  let g (i : Fin 8) : ℤ := i.val + 1
  have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
  obtain ⟨_, hh⟩ := (h.1 G g hG (edgeless_ddm 8)).1 (Or.inl (by simp))
  have inj := hh.2.2.2.1.1.injOn
  let a : Fin 8 ⊕ WeightedSum.Positions 3 8 := .inl 0
  let b : Fin 8 ⊕ WeightedSum.Positions 3 8 := .inl 1
  have hab : a = b := inj (Set.mem_univ a) (Set.mem_univ b) rfl
  exact (by decide : (0 : Fin 8) ≠ 1) (Sum.inl.inj hab)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨Fin 8, (fun i => i.val + 1), (fun _ => 0), ?_⟩
  intro h
  have h0 : (1 : ℤ) = 0 := congrFun h (0 : Fin 8)
  omega

def family : Registration arena (type_of% @threeCycles_sevenNode_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨threeCycles_sevenNode_minimum, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeCycles_sevenNode_minimum) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles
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

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles
