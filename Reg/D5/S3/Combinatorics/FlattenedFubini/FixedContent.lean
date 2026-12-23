import D5.S3.Combinatorics.FlattenedFubini.FixedContent
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of fixed-content run-count attainability. -/

namespace Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent

open _root_.D5.S3.Combinatorics.FlattenedFubini.FixedContent
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section Observations

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ m : ℕ, Fin m → ℕ) (fun p => Fin p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p i => p.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, fun i => i.val + 1⟩, 0, 1, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

theorem noReducedZero {m : ℕ} {w : List ℕ} (hn : w ≠ []) :
    ¬ HasReducedContent (fun _ : Fin m => 0) w := by
  rintro ⟨g, _, hc, hs⟩
  cases w with
  | nil => exact hn rfl
  | cons x xs =>
    obtain ⟨i, hi⟩ := hs x (by simp)
    have hm : g i ∈ x :: xs := by simp [hi]
    exact Nat.ne_of_gt (List.count_pos_iff.mpr hm) (hc i)

private theorem noneAttains {r : ℕ} : ¬ CompetitionAttains (fun _ : Fin 1 => 0) r := by
  rintro ⟨w, hn, _, hc, _⟩
  exact noReducedZero hn hc

private theorem oneFeasible : Feasible (fun _ : Fin 1 => 0) 1 :=
  ⟨le_rfl, le_rfl, by omega⟩

namespace Criterion

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m r : ℕ} (a : Fin m → ℕ), (∀ i, 0 < R.readout () ⟨m, a⟩ i) →
    (CompetitionAttains a r ↔ Feasible a r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hr := h (m := 1) (r := 1) (fun _ => 0) (fun _ => Nat.zero_lt_succ 0)
  exact noneAttains (hr.mpr oneFeasible)

def family : Registration arena (type_of% (@competition_attains_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@competition_attains_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@competition_attains_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.Criterion.unit
  realizationName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.Criterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FlattenedFubini.FixedContent
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "domain", "body", "arg"]
      stateBinder := 3, functionOperand := false
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace Extrema

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (a : Fin m → ℕ), 1 ≤ m → (∀ i, 0 < R.readout () ⟨m, a⟩ i) →
    ∃ Rmax : ℕ, Feasible a Rmax ∧ (∀ s, Feasible a s → s ≤ Rmax) ∧
      ∀ s, CompetitionAttains a s ↔ 1 ≤ s ∧ s ≤ Rmax

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨R, _, hmax, hall⟩ := h (m := 1) (fun _ => 0) le_rfl (fun _ => Nat.zero_lt_succ 0)
  exact noneAttains ((hall 1).mpr ⟨le_rfl, hmax 1 oneFeasible⟩)

def family : Registration arena (type_of% (@competition_run_spectrum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@competition_run_spectrum, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@competition_run_spectrum) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.Extrema.unit
  realizationName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.Extrema.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FlattenedFubini.FixedContent
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "domain", "body", "arg"]
      stateBinder := 3, functionOperand := false
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Extrema

namespace RankMonotonicity

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ m : ℕ, Fin m → ℕ) (fun p => Fin p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p i => rank p.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (a : Fin m → ℕ), (∀ i, 0 < a i) → StrictMono (R.readout () ⟨m, a⟩)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hmono := h (fun _ : Fin 2 => 1) (fun _ => by decide)
  have hlt := hmono (show (0 : Fin 2) < 1 by decide)
  exact Nat.lt_irrefl 0 hlt

def family : Registration arena (type_of% (@rank_strictMono)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_strictMono, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨⟨2, fun _ => 1⟩, 0, 1,
      ((rank_strictMono (fun _ : Fin 2 => 1) (fun _ => by decide))
        (show (0 : Fin 2) < 1 by decide)).ne⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_strictMono) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.RankMonotonicity.unit
  realizationName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.RankMonotonicity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => rank p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FlattenedFubini.FixedContent
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0, functionOperand := true
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RankMonotonicity

namespace RankWord

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ m : ℕ, Fin m → ℕ) (fun p => Fin p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p i => rank p.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (a : Fin m → ℕ), (∀ i, 0 < a i) → ∀ w : List ℕ,
    (IsCompetition w ∧ HasReducedContent a w) ↔
      ∃ v : List (Fin m), v.map (R.readout () ⟨m, a⟩) = w ∧ PackedContent a v

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let a : Fin 1 → ℕ := fun _ => 1
  let v : List (Fin 1) := [0]
  have hv : PackedContent a v := by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp [a, v]
  have ha (i : Fin 1) : 0 < a i := by decide
  have hc := (rank_word_iff a ha (v.map (rank a))).mpr ⟨v, rfl, hv⟩
  obtain ⟨w, hmap, _⟩ := (h a ha (v.map (rank a))).mp hc
  change w.map (fun _ : Fin 1 => 0) = v.map (rank a) at hmap
  have hmem : 1 ∈ w.map (fun _ : Fin 1 => 0) := by
    rw [hmap]
    simp [v, a, rank]
  simp at hmem

def family : Registration arena (type_of% (@rank_word_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_word_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨⟨2, fun _ => 1⟩, 0, 1,
      ((rank_strictMono (fun _ : Fin 2 => 1) (fun _ => by decide))
        (show (0 : Fin 2) < 1 by decide)).ne⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_word_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.RankWord.unit
  realizationName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.RankWord.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => rank p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FlattenedFubini.FixedContent
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0, functionOperand := true
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RankWord

namespace Matching

universe u

open Finset

abbrev signature : Signature where
  Params := Σ n : ℕ, Σ γ : Type u, Fin n → Finset γ
  State := fun p => Fin p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => Finset p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p j => p.2.2 j) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {n : ℕ} {γ : Type u} [DecidableEq γ]
    (pool : Fin n → Finset γ), Antitone pool →
    (∀ j : Fin n, n - j.val ≤ (pool j).card) →
    ∃ f : Fin n → γ, Function.Injective f ∧ ∀ j, f j ∈ R.readout () ⟨n, γ, pool⟩ j

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let x : ULift.{u} ℕ := ⟨0⟩
  let pool : Fin 1 → Finset (ULift.{u} ℕ) := fun _ => {x}
  obtain ⟨f, _, hf⟩ := h pool (fun _ _ _ => le_rfl) (by intro j; simp [pool])
  exact Finset.notMem_empty _ (hf 0)

def family : Registration arena.{u} (type_of% (@nested_matching.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nested_matching, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    let x : ULift.{u} ℕ := ⟨0⟩
    let pool : Fin 2 → Finset (ULift.{u} ℕ) := fun j => if j = 0 then {x} else ∅
    refine ⟨⟨2, ULift.{u} ℕ, pool⟩, 0, 1, ?_⟩
    change pool 0 ≠ pool 1
    simp [pool]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nested_matching.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.Matching.unit
  realizationName := `Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.Matching.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p j => p.2.2 j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FlattenedFubini.FixedContent
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 7, functionOperand := false
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Matching

end Observations

end Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent
