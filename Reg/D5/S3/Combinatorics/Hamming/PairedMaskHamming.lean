import D5.S3.Combinatorics.Hamming.PairedMaskHamming
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming

open _root_.D5.S3.Combinatorics.Hamming.PairedMaskHamming
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u

noncomputable section

private def zeroSummary : Summary := ⟨fun _ => 0, 0, 0⟩

private def emptyMask : Row → ℕ := fun _ => 0

namespace Binary

private abbrev signature : Signature where
  Params := Row → ℕ
  State := fun _ => Row → ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ h g => binaryBound h g) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private def arena : Arena where
  signature := signature
  Law z := ∀ {I : Type u} [Fintype I] (h g : Row → ℕ)
    (_hh : ∑ r, h r = Fintype.card I) (_hg : ∑ r, g r = Fintype.card I),
    (∀ x y : I × Bool → Bool, histogram x = h → histogram y = g →
      z.readout () h g ≤ hammingDist x y) ∧
    (∃ x y : I × Bool → Bool, histogram x = h ∧ histogram y = g ∧
      hammingDist x y = binaryBound h g)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let x : ULift.{u} Empty × Bool → Bool := fun _ => false
  have hx : histogram x = emptyMask := by funext r; simp [histogram, emptyMask]
  have hf : ∑ r, emptyMask r = Fintype.card (ULift.{u} Empty) := by simp [emptyMask]
  have bad := (h emptyMask emptyMask hf hf).1 x x hx hx
  rw [hammingDist_self] at bad
  exact Nat.not_succ_le_zero 0 bad

def family : Registration arena.{u} (type_of% (@binary_minimum.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@binary_minimum.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j diff
      exact (diff (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    let unmarked : Unit × Bool → Bool := fun _ => false
    let marked : Unit × Bool → Bool := fun _ => true
    refine ⟨histogram unmarked, histogram unmarked, histogram marked, ?_⟩
    change binaryBound (histogram unmarked) (histogram unmarked) ≠
      binaryBound (histogram unmarked) (histogram marked)
    simp [binaryBound,histogram,unmarked,marked,Nat.dist]

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@binary_minimum.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Binary.unit
  realizationName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Binary.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.PairedMaskHamming
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[
    { name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

#print axioms registration

end Binary

namespace Paired

private abbrev signature : Signature where
  Params := Summary
  State := fun _ => Summary
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ s t => bound s t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private def arena : Arena where
  signature := signature
  Law z := ∀ {I : Type u} [Fintype I] (s t : Summary)
    (_hs : Feasible (Fintype.card I) s) (_ht : Feasible (Fintype.card I) t),
    (∀ x y : I × Bool → Color, Realizes x s → Realizes y t →
      z.readout () s t ≤ hammingDist x y) ∧
    (∃ x y : I × Bool → Color, Realizes x s ∧ Realizes y t ∧
      hammingDist x y = bound s t) ∧
    2 ∣ binaryBound s.h t.h + imbalance s.K s.O t.K t.O

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let x : ULift.{u} Empty × Bool → Color := fun _ => none
  have hx : Realizes x zeroSummary := by
    simp [Realizes, zeroSummary, histogram, count, funext_iff]
  have hf : Feasible (Fintype.card (ULift.{u} Empty)) zeroSummary := by
    simp [Feasible, zeroSummary, freeCount]
  have bad := (h zeroSummary zeroSummary hf hf).1 x x hx hx
  rw [hammingDist_self] at bad
  exact Nat.not_succ_le_zero 0 bad

def family : Registration arena.{u} (type_of% (@minimum_distance.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimum_distance.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j diff
      exact (diff (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    let summary (x : Unit × Bool → Color) : Summary :=
      ⟨histogram (mask x), count x (some true), count x (some false)⟩
    let unmarked := summary (fun _ => some true)
    let marked := summary (fun _ => none)
    refine ⟨unmarked, unmarked, marked, ?_⟩
    change bound unmarked unmarked ≠ bound unmarked marked
    simp [bound,completionBound,binaryBound,imbalance,histogram,count,mask,
      unmarked,marked,summary,Nat.dist]

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@minimum_distance.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Paired.unit
  realizationName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Paired.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.PairedMaskHamming
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[
    { name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

#print axioms registration

end Paired

namespace Fixed

private abbrev signature : Signature where
  Params := Σ J : Type u, Σ _ : Fintype J, J → Bool
  State := fun p => p.1 → Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p y => @hammingDist p.1 (fun _ => Bool) p.2.1 (fun _ => inferInstance) p.2.2 y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law z := ∀ {J : Type u} [f : Fintype J] (x y : J → Bool) (k o k' o' : ℕ)
    (_hx : k + o = (∑ i, if x i = false then 1 else 0))
    (_hy : k' + o' = (∑ i, if y i = false then 1 else 0)),
    (∀ v w : J → Color, mask v = x → mask w = y →
      count v (some true) = k → count v (some false) = o →
      count w (some true) = k' → count w (some false) = o' →
      completionBound (z.readout () ⟨J, f, x⟩ y) k o k' o' ≤ hammingDist v w) ∧
    (∃ v w : J → Color, mask v = x ∧ mask w = y ∧
      count v (some true) = k ∧ count v (some false) = o ∧
      count w (some true) = k' ∧ count w (some false) = o' ∧
      hammingDist v w = completionBound (hammingDist x y) k o k' o') ∧
    2 ∣ hammingDist x y + imbalance k o k' o'

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let x : ULift.{u} Empty → Bool := fun _ => true
  let v : ULift.{u} Empty → Color := fun _ => none
  have hx : 0 + 0 = ∑ i, if x i = false then 1 else 0 := by simp
  have hv : mask v = x := rfl
  have hk : count v (some true) = 0 := by simp [count]
  have ho : count v (some false) = 0 := by simp [count]
  have bad := (h x x 0 0 0 0 hx hx).1 v v hv hv hk ho hk ho
  rw [hammingDist_self] at bad
  exact Nat.not_succ_le_zero 0 (le_trans (le_max_left _ _) bad)

def family : Registration arena.{u} (type_of% (@fixed_mask_minimum.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_mask_minimum.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j diff
      exact (diff (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} Unit, inferInstance, fun _ => false⟩, fun _ => false, fun _ => true, ?_⟩
    simp [actual, realize, hammingDist]
    exact (by decide : (0 : ℕ) ≠ 1)

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@fixed_mask_minimum.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Fixed.unit
  realizationName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Fixed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.PairedMaskHamming
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[
    { name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

#print axioms registration

end Fixed

namespace Feasibility

private abbrev signature : Signature where
  Params := Σ I : Type u, Σ _ : Fintype I, Summary
  State := fun p => p.1 × Bool → Color
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p x => @decide (@Realizes p.1 p.2.1 x p.2.2) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law z := ∀ {I : Type u} [f : Fintype I] (s : Summary),
    Feasible (Fintype.card I) s ↔ ∃ x : I × Bool → Color, z.readout () ⟨I, f, s⟩ x = true

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hf : Feasible (Fintype.card (ULift.{u} Empty)) zeroSummary := by
    simp [Feasible, zeroSummary, freeCount]
  obtain ⟨x, hx⟩ := (h zeroSummary).mp hf
  exact Bool.false_ne_true hx

def family : Registration arena.{u} (type_of% (@feasible_iff.{u})) where
  actual := actual
  bridge := by simp only [arena,actual,realize,decide_eq_true_eq]
  variation := ⟨by simpa only [arena,actual,realize,decide_eq_true_eq] using (@feasible_iff.{u}), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j diff
      exact (diff (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    let s : Summary := ⟨fun r => if r = (true,true) then 1 else 0, 0, 0⟩
    let a : ULift.{u} Unit × Bool → Color := fun _ => none
    let b : ULift.{u} Unit × Bool → Color := fun _ => some true
    have ha : Realizes a s := by
      simp [Realizes, s, histogram, count, mask, a, funext_iff, eq_comm]
    have hb : ¬Realizes b s := by
      intro h
      have e := h.2.1
      simp [count, s, b] at e
    refine ⟨⟨ULift.{u} Unit,inferInstance,s⟩,a,b,?_⟩
    simp [actual, realize,ha,hb]
    exact (by decide : true ≠ false)

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@feasible_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Feasibility.unit
  realizationName := `Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming.Feasibility.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.PairedMaskHamming
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[
    { name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

#print axioms registration

end Feasibility

end
end Reg.D5.S3.Combinatorics.Hamming.PairedMaskHamming
