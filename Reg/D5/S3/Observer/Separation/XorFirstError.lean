import D5.S3.Observer.Separation.XorFirstError
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration of the first-error ambiguity law. -/

namespace Reg.D5.S3.Observer.Separation.XorFirstError

open _root_.D5.S3.Observer.Separation.XorFirstError
open _root_.D5.S3.Observer.Separation.XorSampleTeaching (Blocks wordEquiv)
open _root_.D5.S3.Observer.Separation.CapacitySensitiveSupport (sensitive)
open _root_.D5.S3.Observer.Separation.BooleanBlockTeacher (ChangesToward Nearest)
open _root_.D5.S3.Observer.Separation.BooleanBlockRowRadius (rowDistance)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

set_option linter.checkUnivs false in
private abbrev Params := Σ _X : Type u, Type u

private abbrev Point (P : Params.{u}) := P.1 × P.2

private abbrev sig := signature Params.{u} Point Point

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ q => q) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ q => Classical.choice ⟨q⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R :=
    ∀ {X Y : Type u} [Fintype X] [Fintype Y]
      (a : X → Bool) (b : Y → Bool) (_ha : TwoPerFiber a) (_hb : RightFibers b) (q : X × Y),
      ((initial a b).predict (wordEquiv X Y q) ≠ (xorTable a b).predict (wordEquiv X Y q)) →
      let s := initial a b
      let t := xorTable a b
      let r := rival a b q
      let w := wordEquiv X Y (R.readout () ⟨X, Y⟩ q)
      (∀ i, i ∈ sensitive t.predict ∧ i ∈ sensitive r.predict) ∧
      r.predict ≠ t.predict ∧ r.predict w = t.predict w ∧
      (∀ p, s.predict p = t.predict p → r.predict p = t.predict p) ∧
      rowDistance s t = 3 ∧ rowDistance s r = 1 ∧
      (Nearest s t ∧ ∀ z : State X Y, z.predict = t.predict → Nearest s z → z = t) ∧
      (Nearest s r ∧ ∀ z : State X Y, z.predict = r.predict → Nearest s z → z = r) ∧
      (∀ m, (ChangesToward s t w m ↔ m = .inr ()) ∧
        (ChangesToward s r w m ↔ m = .inl (b q.2)))

private abbrev Side := ULift.{u} (Fin 4)

private def pairLabel (a b : Side.{u}) (x : Side.{u}) : Bool :=
  decide (x = a ∨ x = b)

private theorem chosenPair (p q : Side.{u}) (hne : p ≠ q) :
    ∃ f : Side.{u} → Bool, TwoPerFiber f ∧ f p = true ∧ f q = false := by
  have hcard : Fintype.card Side.{u} = 4 := by simp
  classical
  let F : Finset Side.{u} := {p, q}
  have hc : F.card = 2 := Finset.card_pair hne
  let C := (Finset.univ : Finset Side.{u}) \ F
  have hC : C.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, hcard, hc]
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < C.card)
  have hxp : x ≠ p := by
    intro he
    exact (Finset.mem_sdiff.mp hx).2 (he.symm ▸ Finset.mem_insert_self _ _)
  have hxq : x ≠ q := by
    intro he
    exact (Finset.mem_sdiff.mp hx).2 (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hyp : y ≠ p := by
    intro he
    exact (Finset.mem_sdiff.mp hy).2 (he.symm ▸ Finset.mem_insert_self _ _)
  refine ⟨pairLabel p x, ?_, by simp [pairLabel], by simp [pairLabel, hne.symm, hxq.symm]⟩
  intro c
  cases c
  · exact ⟨q, y, fun he => (Finset.mem_sdiff.mp hy).2
      (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      by simp [pairLabel, hne.symm, hxq.symm], by simp [pairLabel, hyp, hxy.symm]⟩
  · exact ⟨p, x, hxp.symm, by simp [pairLabel], by simp [pairLabel]⟩

private theorem bad : ¬ arena.{u}.Law erased.{u} := by
  intro h
  let q : Side.{u} × Side.{u} := ⟨⟨0⟩, ⟨0⟩⟩
  let e : Side.{u} × Side.{u} := erased.{u}.readout () ⟨Side.{u}, Side.{u}⟩ q
  obtain ⟨p, hp, hne⟩ : ∃ p : Side.{u} × Side.{u}, e = p ∧
      ∃ z : Side.{u} × Side.{u}, z.1 ≠ p.1 ∧ z.2 ≠ p.2 := by
    refine ⟨e, rfl, (⟨e.1.down + 1⟩, ⟨e.2.down + 1⟩), ?_, ?_⟩
    · intro eq
      have he := congrArg ULift.down eq
      have := Fin.val_lt_of_le (n := 4) e.1.down (le_refl 4)
      have h' := congrArg Fin.val he
      simp only [Fin.val_add, Fin.val_one] at h'
      omega
    · intro eq
      have he := congrArg ULift.down eq
      have := Fin.val_lt_of_le (n := 4) e.2.down (le_refl 4)
      have h' := congrArg Fin.val he
      simp only [Fin.val_add, Fin.val_one] at h'
      omega
  obtain ⟨z, hz₁, hz₂⟩ := hne
  obtain ⟨a, ha, ha₁, ha₀⟩ := chosenPair p.1 z.1 hz₁.symm
  obtain ⟨b, hb, hb₁, hb₀⟩ := chosenPair p.2 z.2 hz₂.symm
  have hbad : (initial a b).predict (wordEquiv _ _ z) ≠
      (xorTable a b).predict (wordEquiv _ _ z) := by
    intro he
    have hh := congrFun he ()
    change (!(a z.1 || b z.2)) = (a z.1 ^^ b z.2) at hh
    simp [ha₀, hb₀] at hh
  have erasedSame : erased.{u}.readout () ⟨Side.{u}, Side.{u}⟩ z = p := by
    rw [← hp]
    change Classical.choice (show Nonempty (Side.{u} × Side.{u}) from ⟨z⟩) =
      Classical.choice (show Nonempty (Side.{u} × Side.{u}) from ⟨q⟩)
    rfl
  have moves := (h a b ha ⟨⟨z.2, hb₀⟩, hb true⟩ z hbad).2.2.2.2.2.2.2.2 (.inr ())
  have right := moves.1.mpr rfl
  rw [erasedSame] at right
  apply right
  change (!(a p.1 || b p.2)) = (a p.1 ^^ b p.2)
  simp [ha₁, hb₁]

def source : Registration arena.{u} (type_of% @first_error_ambiguity.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@first_error_ambiguity.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨⟨Side.{u}, Side.{u}⟩, (⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨0⟩), ?_⟩
    intro he
    have hf : (0 : Fin 4) = 1 := congrArg (fun q : Side.{u} × Side.{u} => q.1.down) he
    exact (by decide : (0 : Fin 4) ≠ 1) hf

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@first_error_ambiguity.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``first_error_ambiguity "audit"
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
  readout := some (realize sig (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.XorFirstError
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Observer.Separation.XorFirstError
