import D5.S3.Observer.Separation.BooleanBlockTeacher
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Observer.Separation.BooleanBlockTeacher

open _root_.D5.S3.Observer.Separation.BooleanBlockTeacher
open _root_.D5.S3.Observer.Separation.BooleanBlockRowRadius
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (Realized)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def rejected := realize sig (fun _ _ _ => 0) (fun q => nomatch q)

namespace Alphabet

private def actual := realize sig (fun _ _ n => Nat.succ n) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)] [Nonempty J]
    (_ : ∀ i, 2 ≤ Fintype.card (X i)) (k : ℕ),
    (HintFeasible (X := X) (fun _ : J → Bool => ()) k ↔ Fintype.card I + Fintype.card J ≤ k) ∧
    (HintFeasible (X := X) (id : (J → Bool) → J → Bool) k ↔ R.readout () () (Fintype.card I) ≤ k)

private theorem bad : ¬ arena.{u,v,w}.Law rejected := by
  intro H
  let X : ULift.{u} Unit → Type w := fun _ => ULift.{w} Bool
  have h (i : ULift.{u} Unit) : 2 ≤ Fintype.card (X i) := by simp [X]
  have h0 := (H (J := ULift.{v} Unit) (X := X) h 0).2.mpr (show (0 : ℕ) ≤ 0 from le_rfl)
  have hh := (hint_thresholds (J := ULift.{v} Unit) h 0).2.mp h0
  omega

def source : Registration arena.{u,v,w} (type_of% @hint_thresholds.{u,v,w}) where
  actual := realize sig (fun _ _ n => Nat.succ n) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@hint_thresholds.{u,v,w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.succ_ne_succ_iff.mpr Nat.zero_ne_one⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@hint_thresholds.{u,v,w}) (Realization sig) Unit Unit where
  unitName := .str ``hint_thresholds "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => Nat.succ n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Alphabet

namespace Distance

private def actual := realize sig (fun _ _ n => n) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    (s : Tables I X J) (f : Realized X (J → Bool)),
    ∃ t : Tables I X J, t.predict = f.val ∧
      (∀ (state : ℕ → Tables I X J) (n : ℕ), state 0 = s → (state n).predict = f.val →
        rowDistance s t ≤ pathCost state (R.readout () () n)) ∧
      ∀ (schedule : ℕ → ∀ i, X i),
        (∀ x N, (∀ n ≥ N, (run t s schedule n).predict x ≠ f.val x) →
          ∃ n ≥ N, schedule n = x) →
        ∃ n, (run t s schedule n).predict = f.val ∧ pathCost (run t s schedule) n = rowDistance s t

private theorem bad : ¬ arena.{u,v,w}.Law rejected := by
  intro H
  let X : ULift.{u} Unit → Type w := fun _ => ULift.{w} Bool
  have hsize (i : ULift.{u} Unit) : 2 ≤ Fintype.card (X i) := by simp [X]
  obtain ⟨s, f, hf⟩ := (sharp_radius (J := ULift.{v} Unit) hsize 0).2
  obtain ⟨t, ht, hd, _⟩ := H s f
  let state (n : ℕ) := if n = 0 then s else t
  have h := hd state 1 (by simp [state]) (by simpa [state] using ht)
  change rowDistance s t ≤ pathCost state 0 at h
  have hb := hf t ht
  have hp : 1 < rowBound X (ULift.{v} Unit) := by simp [rowBound, X]
  have h0 : pathCost state 0 = 0 := by simp [pathCost]
  omega

def source : Registration arena.{u,v,w} (type_of% @shortest_correction.{u,v,w}) where
  actual := realize sig (fun _ _ n => n) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@shortest_correction.{u,v,w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@shortest_correction.{u,v,w}) (Realization sig) Unit Unit where
  unitName := .str ``shortest_correction "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distance

namespace Allowance

private def actual := realize sig (fun _ _ n => n) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    {s t : Tables I X J} (_ : Nearest s t)
    (x : ∀ i, X i) (m : Move I J) (k : ℕ),
    FitsAllowance s t x m (R.readout () () k) ↔ 2 ≤ k ∨
      ∃ r : Tables I X J, r.predict = t.predict ∧ ChangesToward s r x m ∧
        rowDistance s r ≤ rowDistance s t + k

private theorem bad : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let s : Tables I X J := ⟨fun _ _ => false, fun _ _ => false⟩
  have hd : rowDistance s s = 0 := by simp [rowDistance]
  have hn : Nearest s s := by intro r _; rw [hd]; exact Nat.zero_le _
  have hf := (h hn (fun _ => ⟨()⟩) (.inl ⟨()⟩) 2).mpr (Or.inl le_rfl)
  change FitsAllowance s s _ _ 0 at hf
  obtain ⟨r, _, hr⟩ := hf
  omega

def source : Registration arena.{u,v,w} (type_of% @fits_allowance_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fits_allowance_iff.{u,v,w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fits_allowance_iff.{u,v,w}) (Realization sig) Unit Unit where
  unitName := .str ``fits_allowance_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Allowance

namespace OneExtra

private def actual := realize sig (fun _ _ n => n) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)] [Nonempty J]
    (q hole : ∀ i, X i) (i : I) (_ : q i ≠ hole i) (_ : ∀ j ≠ i, q j = hole j),
    ∃ (s t z : Tables I X J),
      q ≠ hole ∧ t.predict hole ≠ z.predict hole ∧
      (∀ x, x ≠ hole → t.predict x = z.predict x) ∧
      s.predict q ≠ t.predict q ∧ Nearest s t ∧ Nearest s z ∧
      (∀ k, (∃ m, FitsAllowance s t q m k ∧ FitsAllowance s z q m k) ↔
        1 ≤ R.readout () () k) ∧
      (∀ m t' z', t'.predict = t.predict → z'.predict = z.predict →
        Nearest s t' → Nearest s z' →
        ChangesToward s t' q m → ¬ ChangesToward s z' q m)

private theorem bad : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Bool
  let q : ∀ i : I, X i := fun _ => ⟨true⟩
  let p : ∀ i : I, X i := fun _ => ⟨false⟩
  let i : I := ⟨()⟩
  have hoff (j : I) (hn : j ≠ i) : q j = p j := (hn (Subsingleton.elim _ _)).elim
  obtain ⟨s, t, z, _, _, _, _, ht, hz, hb, _⟩ := h (J := J) q p i (by decide) hoff
  let m : Move I J := .inl ⟨()⟩
  have h0 := (hb 2).mp ⟨m, (fits_allowance_iff ht q m 2).mpr (Or.inl le_rfl),
    (fits_allowance_iff hz q m 2).mpr (Or.inl le_rfl)⟩
  exact (show ¬ (1 : ℕ) ≤ 0 by decide) h0

def source : Registration arena.{u,v,w} (type_of% @withheld_pair_allowance.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@withheld_pair_allowance.{u,v,w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@withheld_pair_allowance.{u,v,w}) (Realization sig) Unit Unit where
  unitName := .str ``withheld_pair_allowance "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "arg", "arg", "arg", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneExtra

namespace TwoExtra

private def actual := realize sig (fun _ _ n => n) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {K : Type u} {L : Type v} [Fintype K] [Fintype L]
    (_ : Even (Fintype.card K)) (_ : 4 ≤ Fintype.card K) (_ : 2 ≤ Fintype.card L),
    ∃ (s t z : Tables Unit (fun _ : Unit => K) L) (q hole : Unit → K),
      q ≠ hole ∧ t.predict hole ≠ z.predict hole ∧
      (∀ x, x ≠ hole → t.predict x = z.predict x) ∧
      s.predict q ≠ t.predict q ∧ Nearest s t ∧ Nearest s z ∧
      ∀ k, (∃ m, FitsAllowance s t q m k ∧ FitsAllowance s z q m k) ↔
        2 ≤ R.readout () () k

private theorem bad : ¬ arena.{u,v}.Law rejected := by
  intro h
  let K := ULift.{u} (Fin 4)
  let L := ULift.{v} Bool
  have he : Even (Fintype.card K) := by exact ⟨2, by simp [K]⟩
  have hk : 4 ≤ Fintype.card K := by simp [K]
  have hl : 2 ≤ Fintype.card L := by simp [L]
  obtain ⟨s, t, z, q, _, _, _, _, _, ht, hz, hb⟩ := h he hk hl
  let m : Move Unit L := .inl ()
  have h0 := (hb 2).mp ⟨m, (fits_allowance_iff ht q m 2).mpr (Or.inl le_rfl),
    (fits_allowance_iff hz q m 2).mpr (Or.inl le_rfl)⟩
  exact (show ¬ (2 : ℕ) ≤ 0 by decide) h0

def source : Registration arena.{u,v} (type_of% @withheld_pair_sharp_two.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@withheld_pair_sharp_two.{u,v}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@withheld_pair_sharp_two.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``withheld_pair_sharp_two "audit"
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
  readout := some (realize sig (fun _ _ n => n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoExtra

end



namespace EditedRow

universe u v w

open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, (Σ _J : Type v, I → Type w)

private abbrev State (P : Params.{u,v,w}) := Tables P.1 P.2.2 P.2.1

set_option linter.checkUnivs false in
private abbrev sig := _root_.Reg.Support.UniverseSingleReadout.signature Params.{u,v,w} State State

private def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ _ B => B) (fun e => nomatch e)

private def erased : Realization sig.{u,v,w} :=
  realize sig (fun _ _ _ => ⟨fun _ _ => false, fun _ _ => false⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law R := ∀ {I : Type u} {J : Type v} {X : I → Type w}
    (s : Tables I X J) (x : ∀ i, X i) (m : Move I J),
    rows (flip s x m) (address s x m) = !(rows (R.readout () ⟨I,J,X⟩ s) (address s x m))

private theorem bad : ¬ arena.{u,v,w}.Law erased.{u,v,w} := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let q : (i : I) → X i := fun _ => ⟨()⟩
  let m : Move I J := .inl ⟨()⟩
  let s : Tables I X J := ⟨fun _ _ => true, fun _ _ => true⟩
  have hh := h s q m
  rw [rows_flip_same] at hh
  exact Bool.false_ne_true hh

private theorem depends : ObservationalDependence sig.{u,v,w} actual.{u,v,w} := by
  intro _
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let P : Params.{u,v,w} := ⟨I, J, X⟩
  refine ⟨P, ⟨fun _ _ => false, fun _ _ => false⟩, ⟨fun _ _ => true, fun _ _ => true⟩, ?_⟩
  intro he
  have hb := congrArg (fun B : State P => B.hidden ⟨()⟩ ⟨()⟩) he
  exact Bool.false_ne_true hb

def source : Registration arena.{u,v,w} (type_of% @rows_flip_same.{u,v,w}) where
  actual := actual.{u,v,w}
  bridge := Iff.rfl
  variation := ⟨@rows_flip_same.{u,v,w}, erased.{u,v,w}, bad⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual.{u,v,w} erased.{u,v,w} bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rows_flip_same.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``rows_flip_same "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end EditedRow

namespace OtherRows

universe u v w

open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, (Σ _J : Type v, I → Type w)

private abbrev State (P : Params.{u,v,w}) := Tables P.1 P.2.2 P.2.1

set_option linter.checkUnivs false in
private abbrev sig := _root_.Reg.Support.UniverseSingleReadout.signature Params.{u,v,w} State State

private def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ _ B => B) (fun e => nomatch e)

private def erased : Realization sig.{u,v,w} :=
  realize sig (fun _ _ _ => ⟨fun _ _ => false, fun _ _ => false⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law R := ∀ {I : Type u} {J : Type v} {X : I → Type w}
    (s : Tables I X J) (x : ∀ i, X i) (m : Move I J) (a : Address X J) (_ : a ≠ address s x m),
    rows (flip s x m) a = rows (R.readout () ⟨I,J,X⟩ s) a

private theorem bad : ¬ arena.{u,v,w}.Law erased.{u,v,w} := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let q : (i : I) → X i := fun _ => ⟨()⟩
  let m : Move I J := .inl ⟨()⟩
  let s : Tables I X J := ⟨fun _ _ => true, fun _ _ => true⟩
  let ar : Address X J := .inr (⟨()⟩, fun _ => false)
  have hn : ar ≠ address s q m := by decide
  have hh := h s q m ar hn
  rw [rows_flip_other s q m ar hn] at hh
  exact (by decide : true ≠ false) hh

private theorem depends : ObservationalDependence sig.{u,v,w} actual.{u,v,w} := by
  intro _
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let P : Params.{u,v,w} := ⟨I, J, X⟩
  refine ⟨P, ⟨fun _ _ => false, fun _ _ => false⟩, ⟨fun _ _ => true, fun _ _ => true⟩, ?_⟩
  intro he
  have hb := congrArg (fun B : State P => B.hidden ⟨()⟩ ⟨()⟩) he
  exact Bool.false_ne_true hb

def source : Registration arena.{u,v,w} (type_of% @rows_flip_other.{u,v,w}) where
  actual := actual.{u,v,w}
  bridge := Iff.rfl
  variation := ⟨@rows_flip_other.{u,v,w}, erased.{u,v,w}, bad⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual.{u,v,w} erased.{u,v,w} bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rows_flip_other.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``rows_flip_other "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end OtherRows

namespace Descent

universe u v w

open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, (Σ _J : Type v, I → Type w)

private abbrev State (P : Params.{u,v,w}) := Tables P.1 P.2.2 P.2.1

set_option linter.checkUnivs false in
private abbrev sig := _root_.Reg.Support.UniverseSingleReadout.signature Params.{u,v,w} State State

private def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ _ B => B) (fun e => nomatch e)

private def erased : Realization sig.{u,v,w} :=
  realize sig (fun _ _ _ => ⟨fun _ _ => false, fun _ _ => false⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law R := ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    {s t : Tables I X J} {x : ∀ i, X i} {m : Move I J}
    (_ : ChangesToward s t x m),
    rowDistance (flip s x m) t + 1 = rowDistance s (R.readout () ⟨I,J,X⟩ t)

private theorem bad : ¬ arena.{u,v,w}.Law erased.{u,v,w} := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let q : (i : I) → X i := fun _ => ⟨()⟩
  let m : Move I J := .inl ⟨()⟩
  let s : Tables I X J := ⟨fun _ _ => false, fun _ _ => false⟩
  let t : Tables I X J := ⟨fun _ _ => true, fun _ _ => false⟩
  have hp : ChangesToward s t q m := Bool.false_ne_true
  have hh := h hp
  change rowDistance (flip s q m) t + 1 = rowDistance s s at hh
  rw [show rowDistance s s = 0 by simp [rowDistance]] at hh
  omega

private theorem depends : ObservationalDependence sig.{u,v,w} actual.{u,v,w} := by
  intro _
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let P : Params.{u,v,w} := ⟨I, J, X⟩
  refine ⟨P, ⟨fun _ _ => false, fun _ _ => false⟩, ⟨fun _ _ => true, fun _ _ => true⟩, ?_⟩
  intro he
  have hb := congrArg (fun B : State P => B.hidden ⟨()⟩ ⟨()⟩) he
  exact Bool.false_ne_true hb

def source : Registration arena.{u,v,w} (type_of% @progress.{u,v,w}) where
  actual := actual.{u,v,w}
  bridge := Iff.rfl
  variation := ⟨@progress.{u,v,w}, erased.{u,v,w}, bad⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual.{u,v,w} erased.{u,v,w} bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@progress.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``progress "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Descent

end Reg.D5.S3.Observer.Separation.BooleanBlockTeacher
