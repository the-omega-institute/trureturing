import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readouts for horizontal length, pair distance and common right fits in integral U₅. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

namespace Headline
export IntegralU5.MinimumObstruction
  (horiz_l1_le_wordLen two_rows_admit_length_three_fit
    three_row_witness_pairwise_dist_le_six three_row_witness_no_length_three_fit
    integral_u5_min_obstruction_size_three)
end Headline

private abbrev integerObs : Signature := signature Unit (fun _ => U5) (fun _ => ℤ)
private abbrev productObs : Signature := signature Unit (fun _ => U5) (fun _ => U5 → U5)
private abbrev distanceObs : Signature := signature Unit (fun _ => U5) (fun _ => U5 → Prop)

private def normActual : Realization integerObs :=
  realize integerObs (fun _ _ x => horizontalNorm x) (fun e => nomatch e)

private def normBad : Realization integerObs :=
  realize integerObs (fun _ _ _ => 1) (fun e => nomatch e)

private def far : U5 := ⟨7, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def productActual : Realization productObs :=
  realize productObs (fun _ _ x y => x * y) (fun e => nomatch e)

private def productFar : Realization productObs :=
  realize productObs (fun _ _ _ _ => far) (fun e => nomatch e)

private def productOne : Realization productObs :=
  realize productObs (fun _ _ _ _ => 1) (fun e => nomatch e)

private def distanceActual : Realization distanceObs :=
  realize distanceObs (fun _ _ x y => WordDistLe 6 x y) (fun e => nomatch e)

private def distanceBad : Realization distanceObs :=
  realize distanceObs (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem reflexiveWord (X : U5) : WordDistLe 6 X X := by
  simpa [WordDistLe] using (wordLen_one 6)

private theorem normDepends : ObservationalDependence integerObs normActual := by
  intro r
  cases r
  exact ⟨(), 1, far, by decide⟩

private theorem farTooLong : ¬ HasWordLenLe 3 far := by
  intro hf
  have he := IntegralU5.horiz_l1_le_wordLen hf
  have hn : horizontalNorm far = 7 := by decide
  omega

private theorem productDepends : ObservationalDependence productObs productActual := by
  intro r
  refine ⟨(), 1, far, fun h => ?_⟩
  have he : (1 : U5) * 1 = far * 1 := congrFun h 1
  rw [mul_one, mul_one] at he
  have hf := congrArg U5.a12 he
  contradiction

private theorem distanceDepends : ObservationalDependence distanceObs distanceActual := by
  intro r
  refine ⟨(), A, far * A, fun h => ?_⟩
  have he : WordDistLe 6 A A = WordDistLe 6 (far * A) A := congrFun h A
  have hf : WordDistLe 6 (far * A) A := Eq.mp he (reflexiveWord A)
  have hz : HasWordLenLe 6 far := by simpa [WordDistLe, mul_assoc] using hf
  have hb := IntegralU5.horiz_l1_le_wordLen hz
  have hn : horizontalNorm far = 7 := by decide
  omega

private abbrev normArena : Arena where
  signature := integerObs
  Law R := ∀ {k : ℕ} {X : U5}, HasWordLenLe k X → R.readout () () X ≤ (k : ℤ)

private theorem normRejected : ¬ normArena.Law normBad :=
  fun h => (by decide : ¬ (1 : ℤ) ≤ 0) (h (wordLen_one 0))

private abbrev pairArena : Arena where
  signature := productObs
  Law R := ∀ {X Y : U5}, WordDistLe 6 X Y →
    ∃ Z : U5, HasWordLenLe 3 (R.readout () () X Z) ∧ HasWordLenLe 3 (Y * Z)

private theorem pairRejected : ¬ pairArena.Law productFar := by
  intro h
  obtain ⟨_, hbad, _⟩ := h (reflexiveWord 1)
  exact farTooLong hbad

private abbrev distanceArena : Arena where
  signature := distanceObs
  Law R := R.readout () () A B ∧ WordDistLe 6 A C ∧ WordDistLe 6 B C

private theorem distanceRejected : ¬ distanceArena.Law distanceBad :=
  fun h => h.1

private abbrev obstructionArena : Arena where
  signature := productObs
  Law R := ¬ ∃ Z : U5, HasWordLenLe 3 (A * Z) ∧ HasWordLenLe 3 (B * Z) ∧ HasWordLenLe 3 (R.readout () () C Z)

private theorem obstructionRejected : ¬ obstructionArena.Law productOne := by
  intro h
  obtain ⟨Z, ha, hb⟩ :=
    Headline.two_rows_admit_length_three_fit Headline.three_row_witness_pairwise_dist_le_six.1
  exact h ⟨Z, ha, hb, wordLen_one 3⟩

private abbrev minimumArena : Arena where
  signature := productObs
  Law R :=
    (∀ n : ℕ, n ≤ 2 → ∀ X : Fin n → U5, (∀ i j, WordDistLe 6 (X i) (X j)) →
      ∃ Z : U5, ∀ i, HasWordLenLe 3 (R.readout () () (X i) Z)) ∧
    (∃ X : Fin 3 → U5, (∀ i j, WordDistLe 6 (X i) (X j)) ∧
      ¬ ∃ Z : U5, ∀ i, HasWordLenLe 3 (X i * Z))

private theorem minimumRejected : ¬ minimumArena.Law productFar := by
  intro h
  obtain ⟨_, hbad⟩ := h.1 1 (by decide) (fun _ => 1) (fun _ _ => reflexiveWord 1)
  exact farTooLong (hbad 0)

def normFamily : Registration normArena (type_of% @Headline.horiz_l1_le_wordLen) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@Headline.horiz_l1_le_wordLen, normBad, normRejected⟩
  sensitivity := sensitivity normArena.Law normActual normBad normRejected
  dependence := normDepends

def normRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.horiz_l1_le_wordLen) (Realization integerObs) Unit Unit where
  unitName := `IntegralU5.MinimumObstruction.horiz_l1_le_wordLen.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction.normFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normArena⟩
  objectArena := .source ⟨normArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normArena ⟨normFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integerObs (fun _ _ x => horizontalNorm x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def pairFamily : Registration pairArena (type_of% @Headline.two_rows_admit_length_three_fit) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@Headline.two_rows_admit_length_three_fit, productFar, pairRejected⟩
  sensitivity := sensitivity pairArena.Law productActual productFar pairRejected
  dependence := productDepends

def pairRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.two_rows_admit_length_three_fit) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.MinimumObstruction.two_rows_admit_length_three_fit.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs (fun _ _ x y => x * y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def distanceFamily : Registration distanceArena (type_of% @Headline.three_row_witness_pairwise_dist_le_six) where
  actual := distanceActual
  bridge := Iff.rfl
  variation := ⟨@Headline.three_row_witness_pairwise_dist_le_six, distanceBad, distanceRejected⟩
  sensitivity := sensitivity distanceArena.Law distanceActual distanceBad distanceRejected
  dependence := distanceDepends

def distanceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.three_row_witness_pairwise_dist_le_six) (Realization distanceObs) Unit Unit where
  unitName := `IntegralU5.MinimumObstruction.three_row_witness_pairwise_dist_le_six.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction.distanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨distanceArena⟩
  objectArena := .source ⟨distanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source distanceArena ⟨distanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distanceObs (fun _ _ x y => WordDistLe 6 x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def obstructionFamily : Registration obstructionArena (type_of% @Headline.three_row_witness_no_length_three_fit) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@Headline.three_row_witness_no_length_three_fit, productOne, obstructionRejected⟩
  sensitivity := sensitivity obstructionArena.Law productActual productOne obstructionRejected
  dependence := productDepends

def obstructionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.three_row_witness_no_length_three_fit) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.MinimumObstruction.three_row_witness_no_length_three_fit.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction.obstructionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨obstructionArena⟩
  objectArena := .source ⟨obstructionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source obstructionArena ⟨obstructionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs (fun _ _ x y => x * y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def minimumFamily : Registration minimumArena (type_of% @Headline.integral_u5_min_obstruction_size_three) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@Headline.integral_u5_min_obstruction_size_three, productFar, minimumRejected⟩
  sensitivity := sensitivity minimumArena.Law productActual productFar minimumRejected
  dependence := productDepends

def minimumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.integral_u5_min_obstruction_size_three) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.MinimumObstruction.integral_u5_min_obstruction_size_three.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction.minimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena⟩
  objectArena := .source ⟨minimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena ⟨minimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs (fun _ _ x y => x * y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "arg", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
