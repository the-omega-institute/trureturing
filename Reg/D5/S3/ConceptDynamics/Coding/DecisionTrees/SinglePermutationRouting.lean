import D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registrations of the three single-permutation routing laws. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

private abbrev Row := ULift.{u} (Fin 6)
private abbrev Color := ULift.{v} (Fin 6)
private def code (i : Row.{u}) : Color.{v} := ⟨i.down⟩
private def model : Routes Row.{u} Color.{v} :=
  ⟨code, code, ⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨0⟩⟩

private theorem code_inj : Function.Injective code.{u, v} := by
  intro x y h
  exact ULift.ext (congrArg (fun z : Color.{v} => z.down) h)

private theorem fiber_cap (d : Color.{v}) :
    (Finset.univ.filter fun x => code.{u, v} x = d).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact code_inj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

private theorem sparse : Sparse code.{u, v} := by
  constructor
  · intro d
    simpa [Row] using fiber_cap.{u, v} d
  · intro d e
    let L := Finset.univ.filter (fun x => code.{u, v} x = d)
    let R := Finset.univ.filter (fun x => code.{u, v} x = e)
    have he : (Finset.univ.filter fun x => code.{u, v} x = d ∨ code.{u, v} x = e) = L ∪ R := by
      ext x
      simp [L, R]
    rw [he]
    have hc := (Finset.card_union_le L R).trans (Nat.add_le_add (fiber_cap d) (fiber_cap e))
    simpa [Row] using hc.trans (show 1 + 1 ≤ 4 from by decide)

private def leftInput : World model.{u, v} :=
  ⟨Equiv.refl _, by unfold Admissible model code; decide +revert⟩

private def rightInput : World model.{u, v} :=
  ⟨Equiv.swap ⟨0⟩ ⟨1⟩, by unfold Admissible model code; decide +revert⟩

private theorem hard : Hard model.{u, v} :=
  ⟨⟨leftInput, rfl⟩, ⟨rightInput, rfl⟩, by decide, by decide, by decide, by decide, by decide⟩

private abbrev natSig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def natActual : Realization natSig :=
  realize natSig (fun _ _ n => n) (fun e => nomatch e)
private def natRejected : Realization natSig :=
  realize natSig (fun _ _ _ => 0) (fun e => nomatch e)

namespace Collision

private abbrev sig := signature (Type u) Finset Finset
private def actual : Realization sig.{u} := realize sig (fun _ _ A => A) (fun e => nomatch e)
private def rejected : Realization sig.{u} := realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law S :=
    ∀ {I : Type u} {Y : Type v} [Fintype I] [DecidableEq I] [DecidableEq Y]
      (R : Routes I Y), Sparse R.left → Sparse R.right → Hard R →
      ∀ (A : Finset I), A.card ≤ 2 →
      (R.b ∉ S.readout () I A → ∃ p q : World R,
        R.left (p.val R.a) = R.d ∧ R.left (q.val R.a) = R.d ∧
        fixedRead A p = fixedRead A q ∧ target R p ≠ target R q) ∧
      (R.c ∉ A → ∃ p q : World R,
        R.right (p.val R.t) = R.d ∧ R.right (q.val R.t) = R.d ∧
        fixedRead A p = fixedRead A q ∧ target R p ≠ target R q) ∧
      (R.b ∈ A → R.c ∈ A → ∃ p q : World R,
        R.left (p.val R.a) = R.d ∧ R.right (q.val R.t) = R.d ∧
        fixedRead A p = fixedRead A q ∧ target R p ≠ target R q)

private theorem bad : ¬ arena.{u, v}.Law rejected := by
  intro H
  let R := model.{u, v}
  have he := H R sparse sparse hard {R.b} (by simp)
  obtain ⟨p, q, hp, hq, hRead, hne⟩ := he.1 (by simp [rejected, realize])
  have hb : p.val R.b = q.val R.b := congrFun hRead ⟨R.b, by simp⟩
  apply hne
  simp [target, hp, hq, hb]

def source : Registration arena.{u, v} (type_of% @collisions.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@collisions.{u, v}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨Row.{u}, ∅, {⟨0⟩}, by simp [actual, realize]⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@collisions.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``collisions "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ A => A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "domain", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Collision

namespace FixedBudget

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := natSig
  Law R :=
    ∀ {I : Type u} {Y : Type v} [Fintype I] [DecidableEq I] [DecidableEq Y]
      (D : Routes I Y), Sparse D.left → Sparse D.right → ∀ k : ℕ,
      Fixed D 3 ∧ (Fixed D 2 ↔ ¬ Hard D) ∧
        (Hard D → (Fixed D k ↔ 3 ≤ R.readout () () k))

private theorem bad : ¬ arena.{u, v}.Law natRejected := by
  intro H
  have h := H model.{u, v} sparse sparse 3
  have h' := (h.2.2 hard).mp h.1
  change 3 ≤ (0 : ℕ) at h'
  omega

def source : Registration arena.{u, v} (type_of% @fixed_budget.{u, v}) where
  actual := natActual
  bridge := Iff.rfl
  variation := ⟨@fixed_budget.{u, v}, natRejected, bad⟩
  sensitivity := sensitivity arena.Law natActual natRejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_budget.{u, v}) (Realization natSig) Unit Unit where
  unitName := .str ``fixed_budget "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natSig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedBudget

namespace AdaptiveBudget

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := natSig
  Law R :=
    ∀ {I : Type u} {Y : Type v} [Fintype I] [DecidableEq I] [DecidableEq Y]
      (D : Routes I Y), Sparse D.left → Sparse D.right → ∀ k : ℕ,
      Adaptive D 2 ∧ (Hard D → (Adaptive D k ↔ 2 ≤ R.readout () () k))

private theorem bad : ¬ arena.{u, v}.Law natRejected := by
  intro H
  have h := H model.{u, v} sparse sparse 2
  have h' := (h.2 hard).mp h.1
  change 2 ≤ (0 : ℕ) at h'
  omega

def source : Registration arena.{u, v} (type_of% @adaptive_budget.{u, v}) where
  actual := natActual
  bridge := Iff.rfl
  variation := ⟨@adaptive_budget.{u, v}, natRejected, bad⟩
  sensitivity := sensitivity arena.Law natActual natRejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adaptive_budget.{u, v}) (Realization natSig) Unit Unit where
  unitName := .str ``adaptive_budget "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natSig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdaptiveBudget
end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting
