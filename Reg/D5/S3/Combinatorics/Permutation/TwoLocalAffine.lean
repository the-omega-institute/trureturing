import D5.S3.Combinatorics.Permutation.TwoLocalAffine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Permutation.TwoLocalAffine

open _root_.D5.S3.Combinatorics.Permutation.TwoLocalAffine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

universe u v

private abbrev Test := ULift.{u} (Fin 3)

private def axis (j : Fin 3) : Word Test.{u} := fun i => if i.down = j then 1 else 0

private def swap : Equiv.Perm (Word Test.{u}) := Equiv.swap 0 (axis 0)

private theorem swap_ne_one : swap.{u} ≠ 1 := by
  intro h
  have hv := congrArg (fun p : Equiv.Perm (Word Test.{u}) => p 0 ⟨0⟩) h
  have hzero : swap.{u} 0 = axis 0 := Equiv.swap_apply_left _ _
  rw [hzero] at hv
  have : (1 : ZMod 2) = 0 := hv
  exact one_ne_zero this

private theorem swap_not_affine : ¬ ∃ A : Word Test.{u} ≃ᵃ[ZMod 2] Word Test.{u},
    A.toEquiv = swap := by
  rintro ⟨A, hA⟩
  have hA' : ∀ x, A x = swap x := fun x =>
    congrArg (fun p : Equiv.Perm (Word Test.{u}) => p x) hA
  have h0 : A 0 = axis 0 := (hA' 0).trans (Equiv.swap_apply_left _ _)
  have hx : A (axis 1) = axis 1 := (hA' _).trans (by decide)
  have hy : A (axis 2) = axis 2 := (hA' _).trans (by decide)
  have hxy : A (axis 1 + axis 2) = axis 1 + axis 2 := (hA' _).trans (by decide)
  have ha : A (axis 1 + axis 2) = A.linear (axis 1) + A (axis 2) :=
    A.map_vadd (axis 2) (axis 1)
  have hb : A (axis 1) = A.linear (axis 1) + A 0 := by
    simpa only [vadd_eq_add, add_zero] using A.map_vadd 0 (axis 1)
  rw [hx, h0] at hb
  rw [hxy, hy] at ha
  have hc := congrArg (fun w : Word Test.{u} => w ⟨0⟩) (add_right_cancel ha.symm)
  have hd := congrArg (fun w : Word Test.{u} => w ⟨0⟩) hb
  simp [axis, hc] at hd

private theorem local_one (I : Type u) : TwoLocal (1 : Equiv.Perm (Word I)) :=
  fun o => ⟨o, o, Prod.fst, fun _ => rfl⟩

noncomputable section

namespace Local

private abbrev Perms (I : Type u) := Equiv.Perm (Word I)
private abbrev sig := signature (Type u) Perms Perms

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ e => e) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [Finite I] (e : Equiv.Perm (Word I)),
    TwoLocal (R.readout () I e) → ∃ A : Word I ≃ᵃ[ZMod 2] Word I, A.toEquiv = e

private theorem bad : ¬ arena.{u}.Law erased.{u} := fun h =>
  swap_not_affine (h swap (local_one Test))

def source : Registration arena.{u} (type_of% @two_local_affine.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_local_affine.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨Test, swap, 1, swap_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_local_affine.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``two_local_affine "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.TwoLocalAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Local

namespace Relative

private abbrev Families (U : Type v) := Set (Equiv.Perm U)
private abbrev sig := signature (Type v) Families Families

private def actual : Realization sig.{v} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

private def erased : Realization sig.{v} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{v}
  Law R := ∀ {U : Type v} {I : Type u} [Finite I] (input output : U ≃ Word I)
    (s : Set (Equiv.Perm U)) (r : Equiv.Perm U) (_ : r ∈ s)
    (_ : ∀ p ∈ R.readout () U s, TwoLocal (relabel input output p)),
    AffineGroupBound input (Subgroup.closure ((fun p => r⁻¹ * p) '' s)) ∧
      AffineGroupBound output (Subgroup.closure ((fun p => p * r⁻¹) '' s))

private theorem bad : ¬ arena.{u,v}.Law erased.{v} := by
  intro h
  let W := Word Test.{v}
  let chart : W ≃ Word Test.{u} :=
    Equiv.arrowCongr (Equiv.ulift.trans Equiv.ulift.symm) (Equiv.refl _)
  let badPerm := chart.symm.permCongr swap.{u}
  let s : Set (Equiv.Perm W) := {1, badPerm}
  have hmem : 1 ∈ s := by simp [s]
  have hlocal : ∀ p ∈ erased.{v}.readout () W s,
      TwoLocal (relabel chart chart p) :=
    fun _ hp => hp.elim
  have hs : badPerm ∈ (fun p : Equiv.Perm W => (1 : Equiv.Perm W)⁻¹ * p) '' s :=
    ⟨badPerm, by simp [s], by simp⟩
  obtain ⟨⟨A, hA⟩, _⟩ :=
    (h chart chart s 1 hmem hlocal).1 badPerm (Subgroup.subset_closure hs)
  exact swap_not_affine ⟨A, by simpa [badPerm, ← Equiv.permCongr_symm] using hA⟩

def source : Registration arena.{u,v} (type_of% @relative_groups.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@relative_groups.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨ULift.{v} Unit, ∅, Set.univ, ?_⟩
    exact Set.empty_ne_univ

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@relative_groups.{u,v}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``relative_groups "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.TwoLocalAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Relative

end

end Reg.D5.S3.Combinatorics.Permutation.TwoLocalAffine
