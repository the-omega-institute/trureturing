import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates

/-! Source observations for horizontal saturation and the three-factor decompositions. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

open Coordinates (productObs productActual productOne productDepends)

/-- A common right fit for the first two rows with nonzero horizontal projection. -/
private theorem firstTwoFit : ∃ Z : U5,
    HasWordLenLe 3 (A * Z) ∧ HasWordLenLe 3 (B * Z) ∧ horizontal Z ≠ 0 := by
  let u := [rectangle 1 (sign false) 0 1 1, rectangle 1 (sign false) 0 0 0,
    rectangle 3 (sign true) 1 0 1]
  let v := [rectangle 3 (sign true) 0 0 0, rectangle 3 (sign true) 0 0 0,
    rectangle 3 (sign true) 1 0 0]
  have hv : HasWordLenLe 3 v.prod := by
    refine ⟨v, by decide, ?_, rfl⟩
    intro L hL
    simp only [v, List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl | rfl | rfl <;> exact rectangle_isConjElem _ true _ _ _
  let Z := B⁻¹ * v.prod⁻¹
  refine ⟨Z, ?_, ?_, ?_⟩
  · refine ⟨u, by decide, ?_, rfl⟩
    intro L hL
    simp only [u, List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact rectangle_isConjElem _ false _ _ _
    · exact rectangle_isConjElem _ false _ _ _
    · exact rectangle_isConjElem _ true _ _ _
  · simpa only [Z, ← mul_assoc, mul_inv_cancel, one_mul] using wordLen_inv hv
  · intro h
    have he := congrFun h 1
    change (-1 : ℤ) = 0 at he
    exact neg_ne_zero.mpr one_ne_zero he

private theorem emptyWordLetters : ∀ L ∈ ([] : List U5), IsConjElem L := by
  simp

namespace neutral_forced_by_horiz

private abbrev arena : Arena where
  signature := productObs
  Law R := ∀ {Z : U5},
    HasWordLenLe 3 (A * Z) → HasWordLenLe 3 (B * Z) →
    HasWordLenLe 3 (R.readout () () C Z) → horizontal Z = 0

private theorem rejected : ¬ arena.Law productOne := by
  intro h
  obtain ⟨Z, ha, hb, hz⟩ := firstTwoFit
  exact hz (h ha hb (wordLen_one 3))

def source : Registration arena (type_of% @IntegralU5.neutral_forced_by_horiz) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.neutral_forced_by_horiz, productOne, rejected⟩
  sensitivity := sensitivity arena.Law productActual productOne rejected
  dependence := productDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.neutral_forced_by_horiz) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.neutral_forced_by_horiz.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation.neutral_forced_by_horiz.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs productActual.readout productActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end neutral_forced_by_horiz

namespace three_factors_A

private abbrev arena : Arena where
  signature := productObs
  Law R := ∀ {Z : U5}, horizontal Z = 0 → ∀ {w : List U5}, w.length ≤ 3 →
    (∀ L ∈ w, IsConjElem L) → w.prod = R.readout () () A Z →
    ∃ x y z : U5, w = [x, y, z] ∧ AxisTwoFourOrders false x y z

private theorem rejected : ¬ arena.Law productOne := by
  intro h
  obtain ⟨x, y, z, hw, _⟩ := h (Z := 1) (w := []) (by
    funext i
    fin_cases i <;> rfl) (by decide) emptyWordLetters rfl
  cases hw

def source : Registration arena (type_of% @IntegralU5.three_factors_A) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.three_factors_A, productOne, rejected⟩
  sensitivity := sensitivity arena.Law productActual productOne rejected
  dependence := productDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.three_factors_A) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.three_factors_A.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation.three_factors_A.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs productActual.readout productActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end three_factors_A

namespace three_factors_B

private abbrev arena : Arena where
  signature := productObs
  Law R := ∀ {Z : U5}, horizontal Z = 0 → ∀ {w : List U5}, w.length ≤ 3 →
    (∀ L ∈ w, IsConjElem L) → w.prod = R.readout () () B Z →
    ∃ x y z : U5, w = [x, y, z] ∧ AxisTwoFourOrders true x y z

private theorem rejected : ¬ arena.Law productOne := by
  intro h
  obtain ⟨x, y, z, hw, _⟩ := h (Z := 1) (w := []) (by
    funext i
    fin_cases i <;> rfl) (by decide) emptyWordLetters rfl
  cases hw

def source : Registration arena (type_of% @IntegralU5.three_factors_B) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.three_factors_B, productOne, rejected⟩
  sensitivity := sensitivity arena.Law productActual productOne rejected
  dependence := productDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.three_factors_B) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.three_factors_B.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation.three_factors_B.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs productActual.readout productActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end three_factors_B

namespace three_factors_C

private abbrev arena : Arena where
  signature := productObs
  Law R := ∀ {Z : U5}, horizontal Z = 0 → ∀ {w : List U5}, w.length ≤ 3 →
    (∀ L ∈ w, IsConjElem L) → w.prod = R.readout () () C Z →
    ∃ x y z : U5, w = [x, y, z] ∧ IsLetterOn 2 true x ∧ IsLetterOn 2 true y ∧
      IsLetterOn 2 true z

private theorem rejected : ¬ arena.Law productOne := by
  intro h
  obtain ⟨x, y, z, hw, _⟩ := h (Z := 1) (w := []) (by
    funext i
    fin_cases i <;> rfl) (by decide) emptyWordLetters rfl
  cases hw

def source : Registration arena (type_of% @IntegralU5.three_factors_C) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.three_factors_C, productOne, rejected⟩
  sensitivity := sensitivity arena.Law productActual productOne rejected
  dependence := productDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.three_factors_C) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.three_factors_C.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation.three_factors_C.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs productActual.readout productActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end three_factors_C

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation
