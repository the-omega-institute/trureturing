import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the high-label assignment in the characterization of an unshifted attachment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum

open Finset LeanInformationAudit
open scoped BigOperators
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Type (fun W => W → ℤ) (fun W => W → ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {V W : Type} [Fintype V] [Fintype W] {s : ℕ} {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g →
      (UnshiftedAttachment s G g H h ↔
        Set.BijOn (R.readout () W h) Set.univ
          (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
        Std.Asymm G.Adj ∧ Std.Asymm H.Adj ∧
        (∀ x, weight H h x = 0 ∨ ∃ v, |weight H h x| = g v) ∧
        (∀ v, (∑ x, if weight H h x = g v then h x else 0) =
          ∑ x, if weight H h x = -g v then h x else 0) ∧
        ((univ.image fun x => |weight H h x|).erase 0).card = s)

private theorem zero_fails : ¬ arena.Law zero := by
  classical
  intro hall
  have hg := edgeless_ddm 0
  let h : Fin 1 → ℤ := fun i => i.val + 1
  have hh : Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card (Fin 0) : ℤ) + 1)
        ((Fintype.card (Fin 0) : ℤ) + Fintype.card (Fin 1))) := by
    simpa [IsConsecutiveLabeling, h] using (edgeless_ddm 1).1
  have weight_zero (x : Fin 1) : weight (⊥ : Digraph (Fin 1)) h x = 0 :=
    DDMOGSparsest24.weight_eq_zero (edgeless_ddm 1) x
  have attaches : UnshiftedAttachment 0 (⊥ : Digraph (Fin 0))
      (fun i => i.val + 1) (⊥ : Digraph (Fin 1)) h := by
    apply (unshiftedAttachment_iff hg).mpr
    refine ⟨hh, asymm_def.mpr (by simp), asymm_def.mpr (by simp), ?_, ?_, ?_⟩
    · exact fun x => Or.inl (weight_zero x)
    · intro v
      exact Fin.elim0 v
    · simp [weight_zero]
  have hbad := ((hall hg).mp attaches).1.mapsTo (Set.mem_univ (0 : Fin 1))
  change (0 : ℤ) ∈ Set.Icc 1 1 at hbad
  exact (by decide : ¬ (1 : ℤ) ≤ 0) hbad.1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨Fin 1, (fun _ => 1), (fun _ => 0), ?_⟩
  intro h
  exact (by decide : (1 : ℤ) ≠ 0) (congrFun h 0)

def attachmentFamily : Registration arena (type_of% @unshiftedAttachment_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unshiftedAttachment_iff, zero, zero_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def attachmentRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unshiftedAttachment_iff) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum.unshiftedAttachment_iff
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum.attachmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨attachmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace FixedRows

private abbrev RowParams := Σ _ : ℕ, ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature RowParams
    (fun p => Positions p.1 p.2 → ℤ) (fun p => Positions p.1 p.2 → ℤ)
private def actual : Realization signature :=
  realize signature (fun _ _ o => o) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {V : Type} [Fintype V] {p L : ℕ} [NeZero L] {s : ℕ}
    {G : Digraph V} {g : V → ℤ}, 3 ≤ L → Std.Asymm G.Adj → IsDDMLabeling G g →
    ∀ (o : Positions p L → ℤ),
      CycleLabelAt s (Fintype.card V) (Q.readout () ⟨p,L⟩ o) ↔
        UnshiftedAttachment s G g (cycles p L) (shiftedLabels (Fintype.card V) o)

private def square : Fin 1 × Fin 4 ≃ Fin (1 * 4) :=
  finProdFinEquiv.trans (Equiv.swap 1 2)

private theorem square_at : CycleLabelAt 1 1 (oneBased square) := by
  apply (cycleLabelAt_iff (s := 1) (by decide : 3 ≤ 4) 1 square).mpr
  refine ⟨by decide, ?_, by decide⟩
  unfold Balanced
  decide

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hG : Std.Asymm (⊥ : Digraph (Fin 1)).Adj := asymm_def.mpr (by simp)
  have hg := edgeless_ddm 1
  have h := (cycleLabelAt_iff_attachment (by decide : 3 ≤ 4) hG hg (oneBased square)).mp
    (by simpa using square_at)
  have bad := (law (by decide : 3 ≤ 4) hG hg (oneBased square)).mpr h
  have hb := bad.1.mapsTo (Set.mem_univ (0,0))
  change (0 : ℤ) ∈ Set.Icc 1 4 at hb
  exact (by decide : ¬ ((0 : ℤ) ∈ Set.Icc 1 4)) hb

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1,4⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  exact (by decide : (0 : ℤ) ≠ 1) (congrFun h (0,0))

def family : Registration arena (type_of% @cycleLabelAt_iff_attachment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cycleLabelAt_iff_attachment, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cycleLabelAt_iff_attachment) (Realization signature) Unit Unit where
  unitName := .str ``cycleLabelAt_iff_attachment "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ o => o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedRows

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
