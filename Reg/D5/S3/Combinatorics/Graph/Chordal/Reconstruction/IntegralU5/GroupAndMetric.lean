import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source observations for generators, word bounds, and the horizontal projection. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

private def letter : U5 := transvection 0 true

private theorem letter_ne_one : letter ≠ 1 := by
  intro h
  have he := congrArg U5.a12 h
  change (1 : ℤ) = 0 at he
  exact one_ne_zero he

private theorem letter_on : IsLetterOn 0 true letter :=
  ⟨1, by simp [letter]⟩

private theorem one_not_conjugate : ¬ IsConjElem (1 : U5) := by
  intro h
  obtain ⟨i, ε, a, b, c, he⟩ := (isConjElem_iff_rankOneLetter 1).1 h
  have hh := congrArg (fun X => horizontal X i) he
  change horizontal (1 : U5) i = horizontal (rectangle i (sign ε) a b c) i at hh
  have hz : horizontal (1 : U5) i = 0 := by fin_cases i <;> rfl
  rw [hz, horizontal_rectangle, ite_eq_left rfl] at hh
  cases ε <;> norm_num [sign] at hh

private theorem letter_length_one : HasWordLenLe 1 letter :=
  ⟨[letter], by decide, by simpa using (show IsConjElem letter from ⟨0, true, letter_on⟩),
    mul_one _⟩

private theorem letter_not_length_zero : ¬ HasWordLenLe 0 letter := by
  intro h
  obtain ⟨w, hw, _, he⟩ := h
  cases w with
  | nil => exact letter_ne_one he.symm
  | cons x xs => simp at hw

private abbrev axisObs : Signature :=
  signature Unit (fun _ => Fin 4) (fun _ => Bool → U5 → Prop)

private def axisActual : Realization axisObs :=
  realize axisObs (fun _ _ i => IsLetterOn i) (fun e => nomatch e)

private def axisFalse : Realization axisObs :=
  realize axisObs (fun _ _ _ _ _ => False) (fun e => nomatch e)

private theorem axisDepends : ObservationalDependence axisObs axisActual := by
  intro r
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : IsLetterOn 0 true letter = IsLetterOn 1 true letter :=
    congrFun (congrFun h true) letter
  obtain ⟨a, b, c, hrect⟩ := (isLetterOn_iff_rectangle 1 true letter).1 (Eq.mp he letter_on)
  have hh := congrArg (fun X => horizontal X 0) hrect
  change (1 : ℤ) = horizontal (rectangle 1 (sign true) a b c) 0 at hh
  rw [horizontal_rectangle, ite_eq_right (by decide : (0 : Fin 4) ≠ 1)] at hh
  exact one_ne_zero hh

private abbrev elementObs : Signature := signature Unit (fun _ => U5) (fun _ => U5)

private def elementActual : Realization elementObs :=
  realize elementObs (fun _ _ x => x) (fun e => nomatch e)

private def elementOne : Realization elementObs :=
  realize elementObs (fun _ _ _ => 1) (fun e => nomatch e)

private theorem elementDepends : ObservationalDependence elementObs elementActual := by
  intro r
  exact ⟨(), letter, 1, letter_ne_one⟩

private abbrev lengthObs : Signature := signature Unit (fun _ => ℕ) (fun _ => U5 → Prop)

private def lengthActual : Realization lengthObs :=
  realize lengthObs (fun _ _ k => HasWordLenLe k) (fun e => nomatch e)

private def lengthFalse : Realization lengthObs :=
  realize lengthObs (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem lengthDepends : ObservationalDependence lengthObs lengthActual := by
  intro r
  refine ⟨(), 1, 0, fun h => ?_⟩
  exact letter_not_length_zero (Eq.mp (congrFun h letter) letter_length_one)

abbrev distanceObs : Signature := signature Unit (fun _ => ℕ) (fun _ => U5 → U5 → Prop)

def distanceActual : Realization distanceObs :=
  realize distanceObs (fun _ _ k => WordDistLe k) (fun e => nomatch e)

def distanceFalse : Realization distanceObs :=
  realize distanceObs (fun _ _ _ _ _ => False) (fun e => nomatch e)

theorem distanceDepends : ObservationalDependence distanceObs distanceActual := by
  intro r
  refine ⟨(), 1, 0, fun h => ?_⟩
  have he : WordDistLe 1 letter 1 = WordDistLe 0 letter 1 := congrFun (congrFun h letter) 1
  have hle : WordDistLe 1 letter 1 := by simpa [WordDistLe] using letter_length_one
  have hzero := Eq.mp he hle
  exact letter_not_length_zero (by simpa [WordDistLe] using hzero)

theorem distanceRefl (k : ℕ) (x : U5) : WordDistLe k x x := by
  simpa [WordDistLe] using wordLen_one k

private abbrev horizontalObs : Signature := signature Unit (fun _ => U5) (fun _ => Fin 4 → ℤ)

private def horizontalActual : Realization horizontalObs :=
  realize horizontalObs (fun _ _ x => horizontal x) (fun e => nomatch e)

private def horizontalOne : Realization horizontalObs :=
  realize horizontalObs (fun _ _ _ _ => 1) (fun e => nomatch e)

private def horizontalZero : Realization horizontalObs :=
  realize horizontalObs (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem horizontalDepends : ObservationalDependence horizontalObs horizontalActual := by
  intro r
  refine ⟨(), letter, 1, fun h => ?_⟩
  have he := congrFun h 0
  change (1 : ℤ) = 0 at he
  exact one_ne_zero he

private abbrev normObs : Signature := signature Unit (fun _ => U5) (fun _ => ℤ)

private def normActual : Realization normObs :=
  realize normObs (fun _ _ x => horizontalNorm x) (fun e => nomatch e)

private def normOne : Realization normObs :=
  realize normObs (fun _ _ _ => 1) (fun e => nomatch e)

private theorem normDepends : ObservationalDependence normObs normActual := by
  intro r
  refine ⟨(), 1, letter, ?_⟩
  change horizontalNorm (1 : U5) ≠ horizontalNorm letter
  decide

namespace isLetterOn_iff_rectangle

private abbrev arena : Arena where
  signature := axisObs
  Law R := ∀ (i : Fin 4) (ε : Bool) (L : U5),
    R.readout () () i ε L ↔ ∃ a b c, L = rectangle i (sign ε) a b c

private theorem rejected : ¬ arena.Law axisFalse := fun h => (h 0 true letter).2 ⟨0, 0, 0, rfl⟩

def source : Registration arena (type_of% @IntegralU5.isLetterOn_iff_rectangle) where
  actual := axisActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.isLetterOn_iff_rectangle, axisFalse, rejected⟩
  sensitivity := sensitivity arena.Law axisActual axisFalse rejected
  dependence := axisDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.isLetterOn_iff_rectangle) (Realization axisObs) Unit Unit where
  unitName := `IntegralU5.isLetterOn_iff_rectangle.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.isLetterOn_iff_rectangle.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axisObs axisActual.readout axisActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end isLetterOn_iff_rectangle

namespace isConjElem_iff_rankOneLetter

private abbrev arena : Arena where
  signature := elementObs
  Law R := ∀ L : U5, IsConjElem (R.readout () () L) ↔ RankOneLetter L

private theorem rejected : ¬ arena.Law elementOne :=
  fun h => one_not_conjugate ((h letter).2 ⟨0, true, 0, 0, 0, rfl⟩)

def source : Registration arena
    (type_of% @IntegralU5.isConjElem_iff_rankOneLetter) where
  actual := elementActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.isConjElem_iff_rankOneLetter, elementOne, rejected⟩
  sensitivity := sensitivity arena.Law elementActual elementOne rejected
  dependence := elementDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.isConjElem_iff_rankOneLetter) (Realization elementObs) Unit Unit where
  unitName := `IntegralU5.isConjElem_iff_rankOneLetter.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.isConjElem_iff_rankOneLetter.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize elementObs elementActual.readout elementActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end isConjElem_iff_rankOneLetter

namespace rectangle_isConjElem

private abbrev signObs : Signature := signature Unit (fun _ => Bool) (fun _ => ℤ)

private def signActual : Realization signObs :=
  realize signObs (fun _ _ ε => sign ε) (fun e => nomatch e)

private def signZero : Realization signObs :=
  realize signObs (fun _ _ _ => 0) (fun e => nomatch e)

private theorem signDepends : ObservationalDependence signObs signActual := by
  intro r
  refine ⟨(), true, false, ?_⟩
  change (1 : ℤ) ≠ -1
  decide

private abbrev arena : Arena where
  signature := signObs
  Law R := ∀ (i : Fin 4) (ε : Bool) (a b c : ℤ),
    IsConjElem (rectangle i (R.readout () () ε) a b c)

private theorem rejected : ¬ arena.Law signZero :=
  fun h => one_not_conjugate (h 0 true 0 0 0)

def source : Registration arena (type_of% @IntegralU5.rectangle_isConjElem) where
  actual := signActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.rectangle_isConjElem, signZero, rejected⟩
  sensitivity := sensitivity arena.Law signActual signZero rejected
  dependence := signDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.rectangle_isConjElem) (Realization signObs) Unit Unit where
  unitName := `IntegralU5.rectangle_isConjElem.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.rectangle_isConjElem.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signObs signActual.readout signActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "fn", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rectangle_isConjElem

namespace wordLen_one

private abbrev arena : Arena where
  signature := lengthObs
  Law R := ∀ k : ℕ, R.readout () () k (1 : U5)

private theorem rejected : ¬ arena.Law lengthFalse := fun h => h 0

def source : Registration arena (type_of% @IntegralU5.wordLen_one) where
  actual := lengthActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.wordLen_one, lengthFalse, rejected⟩
  sensitivity := sensitivity arena.Law lengthActual lengthFalse rejected
  dependence := lengthDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.wordLen_one) (Realization lengthObs) Unit Unit where
  unitName := `IntegralU5.wordLen_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.wordLen_one.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lengthObs lengthActual.readout lengthActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end wordLen_one

namespace wordLen_mul

private abbrev arena : Arena where
  signature := lengthObs
  Law R := ∀ {k m : ℕ} {X Y : U5},
    HasWordLenLe k X → HasWordLenLe m Y → R.readout () () (k + m) (X * Y)

private theorem rejected : ¬ arena.Law lengthFalse := fun h => h (wordLen_one 0) (wordLen_one 0)

def source : Registration arena (type_of% @IntegralU5.wordLen_mul) where
  actual := lengthActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.wordLen_mul, lengthFalse, rejected⟩
  sensitivity := sensitivity arena.Law lengthActual lengthFalse rejected
  dependence := lengthDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.wordLen_mul) (Realization lengthObs) Unit Unit where
  unitName := `IntegralU5.wordLen_mul.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.wordLen_mul.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lengthObs lengthActual.readout lengthActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end wordLen_mul

namespace wordLen_inv

private abbrev arena : Arena where
  signature := lengthObs
  Law R := ∀ {k : ℕ} {X : U5},
    HasWordLenLe k X → R.readout () () k X⁻¹

private theorem rejected : ¬ arena.Law lengthFalse := fun h => h (wordLen_one 0)

def source : Registration arena (type_of% @IntegralU5.wordLen_inv) where
  actual := lengthActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.wordLen_inv, lengthFalse, rejected⟩
  sensitivity := sensitivity arena.Law lengthActual lengthFalse rejected
  dependence := lengthDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.wordLen_inv) (Realization lengthObs) Unit Unit where
  unitName := `IntegralU5.wordLen_inv.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.wordLen_inv.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lengthObs lengthActual.readout lengthActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end wordLen_inv

namespace wordDist_symm

private abbrev arena : Arena where
  signature := distanceObs
  Law R := ∀ (k : ℕ) (X Y : U5),
    WordDistLe k X Y ↔ R.readout () () k Y X

private theorem rejected : ¬ arena.Law distanceFalse := fun h => (h 0 1 1).1 (distanceRefl 0 1)

def source : Registration arena (type_of% @IntegralU5.wordDist_symm) where
  actual := distanceActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.wordDist_symm, distanceFalse, rejected⟩
  sensitivity := sensitivity arena.Law distanceActual distanceFalse rejected
  dependence := distanceDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.wordDist_symm) (Realization distanceObs) Unit Unit where
  unitName := `IntegralU5.wordDist_symm.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.wordDist_symm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distanceObs distanceActual.readout distanceActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end wordDist_symm

namespace wordDist_triangle

private abbrev arena : Arena where
  signature := distanceObs
  Law R := ∀ {k m : ℕ} {X Y Z : U5},
    WordDistLe k X Y → WordDistLe m Y Z → R.readout () () (k + m) X Z

private theorem rejected : ¬ arena.Law distanceFalse :=
  fun h => h (distanceRefl 0 1) (distanceRefl 0 1)

def source : Registration arena (type_of% @IntegralU5.wordDist_triangle) where
  actual := distanceActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.wordDist_triangle, distanceFalse, rejected⟩
  sensitivity := sensitivity arena.Law distanceActual distanceFalse rejected
  dependence := distanceDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.wordDist_triangle) (Realization distanceObs) Unit Unit where
  unitName := `IntegralU5.wordDist_triangle.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.wordDist_triangle.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distanceObs distanceActual.readout distanceActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end wordDist_triangle

namespace wordDist_mul_right

private abbrev arena : Arena where
  signature := distanceObs
  Law R := ∀ (k : ℕ) (X Y Z : U5),
    R.readout () () k (X * Z) (Y * Z) ↔ WordDistLe k X Y

private theorem rejected : ¬ arena.Law distanceFalse := fun h => (h 0 1 1 1).2 (distanceRefl 0 1)

def source : Registration arena (type_of% @IntegralU5.wordDist_mul_right) where
  actual := distanceActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.wordDist_mul_right, distanceFalse, rejected⟩
  sensitivity := sensitivity arena.Law distanceActual distanceFalse rejected
  dependence := distanceDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.wordDist_mul_right) (Realization distanceObs) Unit Unit where
  unitName := `IntegralU5.wordDist_mul_right.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.wordDist_mul_right.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distanceObs distanceActual.readout distanceActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end wordDist_mul_right

namespace horizontal_mul

private abbrev arena : Arena where
  signature := horizontalObs
  Law R := ∀ X Y : U5,
    R.readout () () (X * Y) = horizontal X + horizontal Y

private theorem rejected : ¬ arena.Law horizontalOne := by
  intro h
  have he := congrFun (h 1 1) 0
  change (1 : ℤ) = 0 at he
  exact one_ne_zero he

def source : Registration arena (type_of% @IntegralU5.horizontal_mul) where
  actual := horizontalActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.horizontal_mul, horizontalOne, rejected⟩
  sensitivity := sensitivity arena.Law horizontalActual horizontalOne rejected
  dependence := horizontalDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.horizontal_mul) (Realization horizontalObs) Unit Unit where
  unitName := `IntegralU5.horizontal_mul.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.horizontal_mul.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize horizontalObs horizontalActual.readout horizontalActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end horizontal_mul

namespace horizontal_rectangle

private abbrev arena : Arena where
  signature := horizontalObs
  Law R := ∀ (i : Fin 4) (s a b c : ℤ) (j : Fin 4),
    R.readout () () (rectangle i s a b c) j = if j = i then s else 0

private theorem rejected : ¬ arena.Law horizontalZero := by
  intro h
  have he := h 0 1 0 0 0 0
  change (0 : ℤ) = (if (0 : Fin 4) = 0 then 1 else 0) at he
  exact zero_ne_one (he.trans (ite_eq_left rfl))

def source : Registration arena (type_of% @IntegralU5.horizontal_rectangle) where
  actual := horizontalActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.horizontal_rectangle, horizontalZero, rejected⟩
  sensitivity := sensitivity arena.Law horizontalActual horizontalZero rejected
  dependence := horizontalDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.horizontal_rectangle) (Realization horizontalObs) Unit Unit where
  unitName := `IntegralU5.horizontal_rectangle.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.horizontal_rectangle.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize horizontalObs horizontalActual.readout horizontalActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end horizontal_rectangle

namespace horiz_l1_le_wordLen

private abbrev arena : Arena where
  signature := normObs
  Law R := ∀ {k : ℕ} {X : U5},
    HasWordLenLe k X → R.readout () () X ≤ (k : ℤ)

private theorem rejected : ¬ arena.Law normOne :=
  fun h => (by decide : ¬ (1 : ℤ) ≤ 0) (h (wordLen_one 0))

def source : Registration arena (type_of% @IntegralU5.horiz_l1_le_wordLen) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.horiz_l1_le_wordLen, normOne, rejected⟩
  sensitivity := sensitivity arena.Law normActual normOne rejected
  dependence := normDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.horiz_l1_le_wordLen) (Realization normObs) Unit Unit where
  unitName := `IntegralU5.horiz_l1_le_wordLen.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric.horiz_l1_le_wordLen.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normObs normActual.readout normActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end horiz_l1_le_wordLen

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric
