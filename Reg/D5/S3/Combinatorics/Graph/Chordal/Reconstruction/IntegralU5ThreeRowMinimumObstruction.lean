import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readouts for horizontal length, pair distance and common right fits in integral U₅. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

noncomputable section

namespace Headline
export IntegralU5.MinimumObstruction
  (horiz_l1_le_wordLen two_rows_admit_length_three_fit
    three_row_witness_pairwise_dist_le_six three_row_witness_no_length_three_fit
    integral_u5_min_obstruction_size_three)
end Headline

private abbrev integerObs : Signature := signature Unit (fun _ => U5) (fun _ => ℤ)
private abbrev propObs : Signature := signature Unit (fun _ => U5) (fun _ => Bool)

private def normActual : Realization integerObs :=
  realize integerObs (fun _ _ x => horizontalNorm x) (fun e => nomatch e)

private def normBad : Realization integerObs :=
  realize integerObs (fun _ _ _ => 1) (fun e => nomatch e)

private def fitActual : Realization propObs :=
  realize propObs (fun _ _ x => @decide (HasWordLenLe 3 x) (Classical.propDecidable _)) (fun e => nomatch e)

private def distanceActual : Realization propObs :=
  realize propObs (fun _ _ y => @decide (WordDistLe 6 A y) (Classical.propDecidable _)) (fun e => nomatch e)

private def alwaysFalse : Realization propObs :=
  realize propObs (fun _ _ _ => false) (fun e => nomatch e)

private def alwaysTrue : Realization propObs :=
  realize propObs (fun _ _ _ => true) (fun e => nomatch e)

private def far : U5 := ⟨7, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem reflexiveWord (X : U5) : WordDistLe 6 X X := by
  simpa [WordDistLe] using (wordLen_one 6)

private theorem normDepends : ObservationalDependence integerObs normActual := by
  intro r
  cases r
  exact ⟨(), 1, far, by decide⟩

private theorem fitDepends : ObservationalDependence propObs fitActual := by
  classical
  intro r
  refine ⟨(), 1, far, fun h => ?_⟩
  change @decide (HasWordLenLe 3 (1 : U5)) (Classical.propDecidable _) =
    @decide (HasWordLenLe 3 far) (Classical.propDecidable _) at h
  have hf : HasWordLenLe 3 far := by
    have h₁ : @decide (HasWordLenLe 3 (1 : U5)) (Classical.propDecidable _) = true :=
      decide_eq_true (wordLen_one 3)
    exact of_decide_eq_true (h.symm.trans h₁)
  have he := IntegralU5.horiz_l1_le_wordLen hf
  have hn : horizontalNorm far = 7 := by decide
  omega

private theorem distanceDepends : ObservationalDependence propObs distanceActual := by
  classical
  intro r
  refine ⟨(), A, far⁻¹ * A, fun h => ?_⟩
  change @decide (WordDistLe 6 A A) (Classical.propDecidable _) =
    @decide (WordDistLe 6 A (far⁻¹ * A)) (Classical.propDecidable _) at h
  have hf : WordDistLe 6 A (far⁻¹ * A) := by
    have h₁ : @decide (WordDistLe 6 A A) (Classical.propDecidable _) = true :=
      decide_eq_true (reflexiveWord A)
    exact of_decide_eq_true (h.symm.trans h₁)
  have he : HasWordLenLe 6 far := by simpa [WordDistLe, mul_inv_rev, ← mul_assoc] using hf
  have hb := IntegralU5.horiz_l1_le_wordLen he
  have hn : horizontalNorm far = 7 := by decide
  omega

private abbrev normArena : Arena where
  signature := integerObs
  Law R := ∀ {k : ℕ} {X : U5}, HasWordLenLe k X → R.readout () () X ≤ (k : ℤ)

private theorem normRejected : ¬ normArena.Law normBad :=
  fun h => (by decide : ¬ (1 : ℤ) ≤ 0) (h (wordLen_one 0))

private abbrev pairArena : Arena where
  signature := propObs
  Law R := ∀ {X Y : U5}, WordDistLe 6 X Y →
    ∃ Z : U5, R.readout () () (X * Z) = true ∧ HasWordLenLe 3 (Y * Z)

private theorem pairRejected : ¬ pairArena.Law alwaysFalse := by
  intro h
  obtain ⟨_, hbad, _⟩ := h (reflexiveWord 1)
  exact Bool.false_ne_true hbad

private abbrev distanceArena : Arena where
  signature := propObs
  Law R := R.readout () () B = true ∧ WordDistLe 6 A C ∧ WordDistLe 6 B C

private theorem distanceRejected : ¬ distanceArena.Law alwaysFalse :=
  fun h => Bool.false_ne_true h.1

private abbrev obstructionArena : Arena where
  signature := propObs
  Law R := ¬ ∃ Z : U5, HasWordLenLe 3 (A * Z) ∧ HasWordLenLe 3 (B * Z) ∧ R.readout () () (C * Z) = true

private theorem obstructionRejected : ¬ obstructionArena.Law alwaysTrue := by
  intro h
  obtain ⟨Z, ha, hb⟩ :=
    Headline.two_rows_admit_length_three_fit Headline.three_row_witness_pairwise_dist_le_six.1
  exact h ⟨Z, ha, hb, rfl⟩

private abbrev minimumArena : Arena where
  signature := propObs
  Law R :=
    (∀ n : ℕ, n ≤ 2 → ∀ X : Fin n → U5, (∀ i j, WordDistLe 6 (X i) (X j)) →
      ∃ Z : U5, ∀ i, R.readout () () (X i * Z) = true) ∧
    (∃ X : Fin 3 → U5, (∀ i j, WordDistLe 6 (X i) (X j)) ∧
      ¬ ∃ Z : U5, ∀ i, HasWordLenLe 3 (X i * Z))

private theorem minimumRejected : ¬ minimumArena.Law alwaysFalse := by
  intro h
  obtain ⟨_, hbad⟩ := h.1 1 (by decide) (fun _ => 1) (fun _ _ => reflexiveWord 1)
  exact Bool.false_ne_true (hbad 0)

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
  actual := fitActual
  bridge := by simp [fitActual, realize]
  variation := ⟨by simpa [pairArena, fitActual, realize] using @Headline.two_rows_admit_length_three_fit, alwaysFalse, pairRejected⟩
  sensitivity := sensitivity pairArena.Law fitActual alwaysFalse pairRejected
  dependence := fitDepends

def pairRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.two_rows_admit_length_three_fit) (Realization propObs) Unit Unit where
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
  readout := some (realize propObs (fun _ _ x => @decide (HasWordLenLe 3 x) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def distanceFamily : Registration distanceArena (type_of% @Headline.three_row_witness_pairwise_dist_le_six) where
  actual := distanceActual
  bridge := by simp [distanceActual, realize]
  variation := ⟨by simpa [distanceArena, distanceActual, realize] using @Headline.three_row_witness_pairwise_dist_le_six, alwaysFalse, distanceRejected⟩
  sensitivity := sensitivity distanceArena.Law distanceActual alwaysFalse distanceRejected
  dependence := distanceDepends

def distanceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.three_row_witness_pairwise_dist_le_six) (Realization propObs) Unit Unit where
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
  readout := some (realize propObs (fun _ _ x => @decide (WordDistLe 6 A x) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def obstructionFamily : Registration obstructionArena (type_of% @Headline.three_row_witness_no_length_three_fit) where
  actual := fitActual
  bridge := by simp [fitActual, realize]
  variation := ⟨by simpa [obstructionArena, fitActual, realize] using @Headline.three_row_witness_no_length_three_fit, alwaysTrue, obstructionRejected⟩
  sensitivity := sensitivity obstructionArena.Law fitActual alwaysTrue obstructionRejected
  dependence := fitDepends

def obstructionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.three_row_witness_no_length_three_fit) (Realization propObs) Unit Unit where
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
  readout := some (realize propObs (fun _ _ x => @decide (HasWordLenLe 3 x) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def minimumFamily : Registration minimumArena (type_of% @Headline.integral_u5_min_obstruction_size_three) where
  actual := fitActual
  bridge := by simp [fitActual, realize]
  variation := ⟨by simpa [minimumArena, fitActual, realize] using @Headline.integral_u5_min_obstruction_size_three, alwaysFalse, minimumRejected⟩
  sensitivity := sensitivity minimumArena.Law fitActual alwaysFalse minimumRejected
  dependence := fitDepends

def minimumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Headline.integral_u5_min_obstruction_size_three) (Realization propObs) Unit Unit where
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
  readout := some (realize propObs (fun _ _ x => @decide (HasWordLenLe 3 x) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5ThreeRowMinimumObstruction
