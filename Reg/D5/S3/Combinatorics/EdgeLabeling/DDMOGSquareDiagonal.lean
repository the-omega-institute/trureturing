import D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the supplied base labeling in the universal square attainment clause. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal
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
    ∀ s : ℕ, 0 < s →
      (∀ p : ℕ,
        (∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ),
          Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
            ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles p 4) h) ↔ s ≤ p) ∧
      (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
        Std.Asymm G.Adj → IsDDMLabeling G g →
          (∀ p : ℕ, s ≤ p → 2 * s - 1 ≤ Fintype.card V →
            ∃ h, WeightedSum.UnshiftedAttachment s G (R.readout () V g)
              (WeightedSum.cycles p 4) h) ∧
          (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
            ∃ h, WeightedSum.UnshiftedAttachment s G g (WeightedSum.cycles s L) h) → 4 ≤ L))

private theorem zero_fails : ¬ arena.Law zero := by
  intro h
  let G : Digraph (Fin 3) := ⊥
  let g (i : Fin 3) : ℤ := i.val + 1
  have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
  obtain ⟨_, hh⟩ := ((h 2 (by decide)).2 G g hG (edgeless_ddm 3)).1 2 (by decide) (by decide)
  have inj := hh.2.2.2.1.1.injOn
  let a : Fin 3 ⊕ WeightedSum.Positions 2 4 := .inl 0
  let b : Fin 3 ⊕ WeightedSum.Positions 2 4 := .inl 1
  have hab : a = b := inj (Set.mem_univ a) (Set.mem_univ b) rfl
  exact (by decide : (0 : Fin 3) ≠ 1) (Sum.inl.inj hab)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨Fin 3, (fun i => i.val + 1), (fun _ => 0), ?_⟩
  intro h
  have h0 : (1 : ℤ) = 0 := congrFun h (0 : Fin 3)
  omega

def family : Registration arena (type_of% @square_ornaments_and_diagonal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨square_ornaments_and_diagonal, zero, zero_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@square_ornaments_and_diagonal) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal.square_ornaments_and_diagonal
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal
