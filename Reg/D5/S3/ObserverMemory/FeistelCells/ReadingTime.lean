import D5.S3.ObserverMemory.FeistelCells.ReadingTime
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the strategy with feedback, of the reading time of three axes as a function of
the public word, and of the round function that a strategy has to read. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.ReadingTime

open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.ReadingTime
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

/-! ### The strategy with feedback -/

private abbrev feedbackSignature := signature ℕ (fun d => List (Bits d)) (fun d => Bits d)

private def feedbackActual : Realization feedbackSignature :=
  realize feedbackSignature (fun _ _ h => feedback h) (fun e => nomatch e)

private def feedbackRejected : Realization feedbackSignature :=
  realize feedbackSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev feedbackArena : Arena where
  signature := feedbackSignature
  Law F := ∀ {d : ℕ} (p n : Bits d),
    (∀ E : ℕ → Bits d, E 0 = p → E 1 = 0 → E 2 = n → E 3 = 0 →
      Resolves gates turn (preset E) p n 5) ∧ Resolves gates turn (F.readout () d) p n 4

/-- With the flux `00` at every tick the private words `2, 3` and `3, 3` of two axes show the same
public words from `p = 01`, `n = 01` for four ticks. -/
private theorem feedback_rejected : ¬ feedbackArena.Law feedbackRejected := by
  intro h
  have h1 := (h (d := 2) ![0, 1] ![0, 1]).2 (a₁ := ![2, 3]) (a₂ := ![3, 3]) (by
    change (play gates turn (fun _ => (0 : Bits 2)) (![0, 1], ![0, 1], ![2, 3]) 4).1 =
      (play gates turn (fun _ => (0 : Bits 2)) (![0, 1], ![0, 1], ![3, 3]) 4).1
    decide +kernel)
  exact absurd (congrFun h1 0) (by decide)

/-- The first flux of the strategy is the public word `p`. -/
private theorem feedback_dependence :
    ObservationalDependence feedbackSignature feedbackActual := by
  intro i
  cases i
  refine ⟨1, [(0 : Bits 1), (0 : Bits 1)], [(0 : Bits 1), (1 : Bits 1)], fun h => ?_⟩
  exact absurd (congrFun h 0 : (0 : ZMod 2) = 1) (by decide)

def feedbackSource : Registration feedbackArena (type_of% @reading_upper_bounds) where
  actual := feedbackActual
  bridge := Iff.rfl
  variation := ⟨reading_upper_bounds, feedbackRejected, feedback_rejected⟩
  sensitivity := sensitivity feedbackArena.Law feedbackActual feedbackRejected feedback_rejected
  dependence := feedback_dependence

def feedbackAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reading_upper_bounds) (Realization feedbackSignature) Unit Unit where
  unitName := .str ``reading_upper_bounds "audit"
  realizationName := ``feedbackSource
  realizationSource := none
  generated := false
  arena := .source ⟨feedbackArena⟩
  objectArena := .source ⟨feedbackArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source feedbackArena ⟨feedbackSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize feedbackSignature feedbackActual.readout feedbackActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ReadingTime
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The reading time for three axes -/

private abbrev threeSignature := signature Unit (fun _ => Bits 3) (fun _ => ℕ)

private def threeActual : Realization threeSignature :=
  realize threeSignature (fun _ _ n => if n = 0 then 3 else 4) (fun e => nomatch e)

private def threeRejected : Realization threeSignature :=
  realize threeSignature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev threeArena : Arena where
  signature := threeSignature
  Law F := ∀ (p n : Bits 3),
    (∀ E : ℕ → Bits 3, E 0 = p → E 1 = 0 → E 2 = n → Resolves gates turn (preset E) p n 4) ∧
    (n = 0 → ∀ E : ℕ → Bits 3, E 0 = p + 1 → E 1 = 1 → Resolves gates turn (preset E) p n 3) ∧
    IsLeast {L | ∃ σ, Resolves gates turn σ p n L} (F.readout () () n) ∧
    IsLeast {L | ∃ E : ℕ → Bits 3, Resolves gates turn (preset E) p n L}
      (if n = 0 then 3 else 4)

/-- Four ticks are not the least number at the public word `000`. -/
private theorem three_rejected : ¬ threeArena.Law threeRejected := by
  intro h
  have h1 := (h 0 0).2.2.1.unique (readingTime_three 0 0).2.2.1
  rw [ite_eq_left rfl] at h1
  exact absurd h1 (by decide)

private theorem three_dependence : ObservationalDependence threeSignature threeActual := by
  intro i
  cases i
  exact ⟨(), (0 : Bits 3), (1 : Bits 3), by decide +kernel⟩

def threeSource : Registration threeArena (type_of% @readingTime_three) where
  actual := threeActual
  bridge := Iff.rfl
  variation := ⟨readingTime_three, threeRejected, three_rejected⟩
  sensitivity := sensitivity threeArena.Law threeActual threeRejected three_rejected
  dependence := three_dependence

def threeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readingTime_three) (Realization threeSignature) Unit Unit where
  unitName := .str ``readingTime_three "audit"
  realizationName := ``threeSource
  realizationSource := none
  generated := false
  arena := .source ⟨threeArena⟩
  objectArena := .source ⟨threeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source threeArena ⟨threeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize threeSignature threeActual.readout threeActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ReadingTime
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The round function that is read on four or more axes -/

private abbrev manySignature := signature ℕ (fun d => Word d) (fun d => Bits d → Bits d)

private def manyActual : Realization manySignature :=
  realize manySignature (fun _ _ u => gates u) (fun e => nomatch e)

private def manyRejected : Realization manySignature :=
  realize manySignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev manyArena : Arena where
  signature := manySignature
  Law F := ∀ {d : ℕ} (_ : 4 ≤ d) (p n : Bits d),
    IsLeast {L | ∃ σ, Resolves (F.readout () d) turn σ p n L} 4 ∧
    (IsLeast {L | ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n L} 4 ∨
      IsLeast {L | ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n L} 5)

/-- With the round function `0` the public words do not depend on the private word. -/
private theorem play_zero {d : ℕ} (σ : List (Bits d) → Bits d) (p n : Bits d) (u u' : Word d) :
    ∀ t : ℕ, (play (fun _ _ => 0) turn σ (p, n, u) t).1 =
        (play (fun _ _ => 0) turn σ (p, n, u') t).1 ∧
      (play (fun _ _ => 0) turn σ (p, n, u) t).2.1 =
        (play (fun _ _ => 0) turn σ (p, n, u') t).2.1 ∧
      (play (fun _ _ => 0) turn σ (p, n, u) t).2.2.1 =
        (play (fun _ _ => 0) turn σ (p, n, u') t).2.2.1
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2, h3⟩ := play_zero σ p n u u' t
    simp only [play, tick, h1, h2, h3, and_self]

private theorem many_rejected : ¬ manyArena.Law manyRejected := by
  intro h
  obtain ⟨σ, hσ⟩ := (h (d := 4) le_rfl 0 0).1.1
  have h1 := hσ (a₁ := 0) (a₂ := 1) (play_zero σ 0 0 0 1 4).1
  exact absurd (congrFun h1 0) (by decide)

private theorem many_dependence : ObservationalDependence manySignature manyActual := by
  intro i
  cases i
  refine ⟨1, (0 : Word 1), (1 : Word 1), fun h => ?_⟩
  exact absurd (congrFun (congrFun h (0 : Bits 1)) 0 : (0 : ZMod 2) = 1) (by decide)

def manySource : Registration manyArena (type_of% @readingTime_of_four_le) where
  actual := manyActual
  bridge := Iff.rfl
  variation := ⟨readingTime_of_four_le, manyRejected, many_rejected⟩
  sensitivity := sensitivity manyArena.Law manyActual manyRejected many_rejected
  dependence := many_dependence

def manyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readingTime_of_four_le) (Realization manySignature) Unit Unit where
  unitName := .str ``readingTime_of_four_le "audit"
  realizationName := ``manySource
  realizationSource := none
  generated := false
  arena := .source ⟨manyArena⟩
  objectArena := .source ⟨manyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source manyArena ⟨manySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize manySignature manyActual.readout manyActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ReadingTime
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "arg",
        "body", "fn", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.ReadingTime
