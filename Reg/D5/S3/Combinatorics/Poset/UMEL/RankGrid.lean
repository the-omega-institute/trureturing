import D5.S3.Combinatorics.Poset.UMEL.RankGrid
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open CFL.Grid
open scoped BigOperators

private abbrev CountParams :=
  Σ (n : ℕ) (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (_ : ℕ → ℕ → ℕ), Vertex n L D

private abbrev countSig : Signature :=
  Reg.Support.UniverseSingleReadout.signature CountParams (fun p => Fin p.1) (fun _ => ℤ)

private def countReadout : Realization countSig :=
  realize countSig (fun _ p => weightedCount p.2.2.2.1 p.2.2.2.2) (fun e => nomatch e)

private def countNegative : Realization countSig :=
  realize countSig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev afterArena : Arena where
  signature := countSig
  Law R := ∀ {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (W : ℕ → ℕ → ℕ) (a : Vertex n L D) (s : Fin n) (_ : s.val < a.1.val),
    R.readout () ⟨n, L, D, W, a⟩ s = 0

private abbrev sameArena : Arena where
  signature := countSig
  Law R := ∀ {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (W : ℕ → ℕ → ℕ) (a : Vertex n L D),
    R.readout () ⟨n, L, D, W, a⟩ a.1 = 1

private def lastVertex : Vertex 2 (fun _ => 0) (fun _ _ => 0) :=
  ⟨1, 0⟩

private theorem lastVertexCounts :
    weightedCount (fun _ _ => 0) lastVertex 0 ≠ weightedCount (fun _ _ => 0) lastVertex 1 := by
  rw [weightedCount_after _ _ _ (by decide), show (1 : Fin 2) = lastVertex.1 from rfl,
    weightedCount_same_column]
  decide

private theorem countDependence : ObservationalDependence countSig countReadout := by
  intro i
  exact ⟨⟨2, fun _ => 0, fun _ _ => 0, fun _ _ => 0, lastVertex⟩, 0, 1, lastVertexCounts⟩

private theorem afterRejected : ¬ afterArena.Law countNegative := by
  intro h
  have hz := h (fun _ _ => 0) lastVertex 0 (by decide)
  change (-1 : ℤ) = 0 at hz
  omega

private theorem sameRejected : ¬ sameArena.Law countNegative := by
  intro h
  have hz := h (fun _ _ => 0) lastVertex
  change (-1 : ℤ) = 1 at hz
  omega

def afterFamily : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration
    afterArena (type_of% (@weightedCount_after)) where
  actual := countReadout
  bridge := Iff.rfl
  variation := ⟨@weightedCount_after, countNegative, afterRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ afterRejected
  dependence := countDependence

def sameFamily : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration
    sameArena (type_of% (@weightedCount_same_column)) where
  actual := countReadout
  bridge := Iff.rfl
  variation := ⟨@weightedCount_same_column, countNegative, sameRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ sameRejected
  dependence := countDependence

private abbrev DepartureParams :=
  Σ (n : ℕ) (L : ℕ → ℕ) (_ : ℕ → ℕ → ℕ) (_ : ℕ → ℕ → ℕ) (r : Fin n), Fin (L r + 1)

private abbrev departureSig : Signature :=
  Reg.Support.UniverseSingleReadout.signature DepartureParams (fun p => Fin p.1) (fun _ => ℤ)

private def departureReadout : Realization departureSig :=
  realize departureSig (fun _ p =>
    weightedCount (D := p.2.2.1) p.2.2.2.1 ⟨p.2.2.2.2.1, p.2.2.2.2.2⟩)
    (fun e => nomatch e)

private def departureNegative : Realization departureSig :=
  realize departureSig (fun _ _ _ => -1) (fun e => nomatch e)

-- Use a pure Lean decision in the summand while retaining the source predicate.
-- The equality to Nat.ble certifies the Boolean result for every pair of heights.
private def departureLEBool : ℕ → ℕ → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => departureLEBool m n

private theorem departureLEBool_eq (m n : ℕ) : departureLEBool m n = Nat.ble m n := by
  induction m generalizing n with
  | zero => cases n <;> rfl
  | succ m ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

private def departureLE (m n : ℕ) : Decidable (m ≤ n) :=
  ⟨departureLEBool m n, by
    rw [departureLEBool_eq]
    cases h : Nat.ble m n with
    | false => exact Nat.not_le_of_not_ble_eq_true (by simp [h])
    | true => exact Nat.le_of_ble_eq_true h⟩

private abbrev departureArena : Arena where
  signature := departureSig
  Law R := ∀ {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (W : ℕ → ℕ → ℕ) (r s : Fin n) (hrs : r < s)
    (bound : ∀ i : Fin (L r), D r (i.val + 1) ≤ L (r.val + 1))
    (j : Fin (L r + 1)),
    let hr : r.val + 1 < n := (Nat.succ_le_of_lt hrs).trans_lt s.isLt
    R.readout () ⟨n, L, D, W, r, j⟩ s =
      ∑ i : Fin (L r), @ite ℤ (j.val ≤ i.val) (departureLE j.val i.val)
        ((W r (i.val + 1) : ℤ) *
          weightedCount (D := D) W (⟨⟨r.val + 1, hr⟩,
            ⟨D r (i.val + 1), Nat.lt_succ_of_le (bound i)⟩⟩ : Vertex n L D) s) 0

private theorem departureRejected : ¬ departureArena.Law departureNegative := by
  intro h
  have hz := h (n := 2) (L := fun _ => 0) (D := fun _ _ => 0) (fun _ _ => 0)
    0 1 (by decide) (fun _ => Nat.le_refl _) 0
  dsimp only at hz
  rw [Finset.sum_of_isEmpty] at hz
  change (-1 : ℤ) = 0 at hz
  omega

private theorem departureDependence : ObservationalDependence departureSig departureReadout := by
  intro i
  exact ⟨⟨2, fun _ => 0, fun _ _ => 0, fun _ _ => 0, 1, 0⟩, 0, 1, lastVertexCounts⟩

private theorem departureBridge :
    (type_of% (@weightedCount_sum_departures)) ↔ departureArena.Law departureReadout := by
  simp only [departureReadout, realize]

def departureFamily : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration
    departureArena (type_of% (@weightedCount_sum_departures)) where
  actual := departureReadout
  bridge := departureBridge
  variation := ⟨departureBridge.mp (@weightedCount_sum_departures), departureNegative, departureRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ departureRejected
  dependence := departureDependence

private abbrev MatrixAt (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

private abbrev reversalSig : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℕ MatrixAt MatrixAt

private def reversalReadout : Realization reversalSig :=
  realize reversalSig (fun _ _ A => A.submatrix Fin.rev Fin.rev) (fun e => nomatch e)

private def reversalNegative : Realization reversalSig :=
  realize reversalSig (fun _ _ _ => fun _ _ => -1) (fun e => nomatch e)

private abbrev reversalArena : Arena where
  signature := reversalSig
  Law R := ∀ {n : ℕ} {A : MatrixAt n} (_ : CoronFerroniLi.AllMinors A),
    CoronFerroniLi.AllMinors (R.readout () n A)

private theorem reversalRejected : ¬ reversalArena.Law reversalNegative := by
  intro h
  have hzero : CoronFerroniLi.AllMinors (0 : MatrixAt 1) := by
    intro k r c _ _
    by_cases hk : k = 0
    · subst k
      simp
    · let _ : NeZero k := ⟨hk⟩
      simp
  have hz := h hzero 1 id id strictMono_id strictMono_id
  have hd : ((reversalNegative.readout () 1 (0 : MatrixAt 1)).submatrix id id).det =
      (-1 : ℤ) := by rw [Matrix.det_fin_one]; rfl
  rw [hd] at hz
  omega

private theorem reversalDependence : ObservationalDependence reversalSig reversalReadout := by
  intro i
  refine ⟨1, 0, (fun _ _ => 1), ?_⟩
  intro h
  have hz := congrFun (congrFun h 0) 0
  change (0 : ℤ) = 1 at hz
  omega

def reversalFamily : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration
    reversalArena (type_of% (@CFL.totallyNonnegative_reverse)) where
  actual := reversalReadout
  bridge := Iff.rfl
  variation := ⟨@CFL.totallyNonnegative_reverse, reversalNegative, reversalRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ reversalRejected
  dependence := reversalDependence

private abbrev VertexParams := Σ (_ : ℕ) (_ : ℕ → ℕ), ℕ → ℕ → ℕ

private abbrev heightSig : Signature :=
  Reg.Support.UniverseSingleReadout.signature VertexParams (fun p => Vertex p.1 p.2.1 p.2.2)
    (fun _ => ℕ)

private def heightReadout : Realization heightSig :=
  realize heightSig (fun _ _ a => a.2.val) (fun e => nomatch e)

private def heightZero : Realization heightSig :=
  realize heightSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev heightArena : Arena where
  signature := heightSig
  Law R := ∀ {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ} {a b : Vertex n L D}
    (_ : a.1.val = b.1.val) (_ : R.readout () ⟨n, L, D⟩ a = b.2.val),
    a = b

private def lowVertex : Vertex 1 (fun _ => 1) (fun _ _ => 0) := ⟨0, 0⟩
private def highVertex : Vertex 1 (fun _ => 1) (fun _ _ => 0) := ⟨0, 1⟩

private theorem heightRejected : ¬ heightArena.Law heightZero := by
  intro h
  have hab := h (a := highVertex) (b := lowVertex) rfl rfl
  have hz := congrArg (fun v : Vertex 1 (fun _ => 1) (fun _ _ => 0) => v.2.val) hab
  change (1 : ℕ) = 0 at hz
  omega

private theorem heightDependence : ObservationalDependence heightSig heightReadout := by
  intro i
  refine ⟨⟨1, fun _ => 1, fun _ _ => 0⟩, lowVertex, highVertex, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

def heightFamily : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration
    heightArena (type_of% (@vertex_eq)) where
  actual := heightReadout
  bridge := Iff.rfl
  variation := ⟨@vertex_eq, heightZero, heightRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ heightRejected
  dependence := heightDependence

private abbrev MinorParams :=
  Σ (n : ℕ) (_ : ℕ → ℕ) (_ : ℕ → ℕ → ℕ) (_ : ℕ → ℕ → ℕ) (k : ℕ), Fin k → Fin n

private abbrev minorSig : Signature :=
  Reg.Support.UniverseSingleReadout.signature MinorParams
    (fun p => Fin p.2.2.2.2.1 → Fin p.1) (fun _ => ℤ)

private def minorReadout : Realization minorSig :=
  realize minorSig (fun _ p cols =>
    (network (L := p.2.1) (D := p.2.2.1) p.2.2.2.1 p.2.2.2.2.2 cols).pathMatrix.det)
    (fun e => nomatch e)

private def minorNegative : Realization minorSig :=
  realize minorSig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev minorArena : Arena where
  signature := minorSig
  Law R := ∀ {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (W : ℕ → ℕ → ℕ) {k : ℕ} {rows cols : Fin k → Fin n}
    (_ : StrictMono rows) (_ : StrictMono cols)
    (_ : ∀ r i j, i ≤ j → j ≤ L r → D r i ≤ D r j),
    0 ≤ R.readout () ⟨n, L, D, W, k, rows⟩ cols

private theorem minorRejected : ¬ minorArena.Law minorNegative := by
  intro h
  have hz := h (n := 1) (L := fun _ => 0) (D := fun _ _ => 0) (fun _ _ => 0)
    (k := 1) (rows := id) (cols := id) strictMono_id strictMono_id (fun _ _ _ _ _ => le_rfl)
  change (0 : ℤ) ≤ -1 at hz
  omega

private theorem minorDependence : ObservationalDependence minorSig minorReadout := by
  intro i
  refine ⟨⟨2, fun _ => 0, fun _ _ => 0, fun _ _ => 0, 1, fun _ => 1⟩, (fun _ => 0),
    (fun _ => 1), ?_⟩
  change (network (L := fun _ => 0) (D := fun _ _ => 0) (fun _ _ => 0)
    (fun _ : Fin 1 => (1 : Fin 2)) (fun _ => 0)).pathMatrix.det ≠
      (network (L := fun _ => 0) (D := fun _ _ => 0) (fun _ _ => 0)
        (fun _ : Fin 1 => (1 : Fin 2)) (fun _ => 1)).pathMatrix.det
  rw [Matrix.det_fin_one, Matrix.det_fin_one]
  exact lastVertexCounts

def minorFamily : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration
    minorArena (type_of% (@det_network_nonneg)) where
  actual := minorReadout
  bridge := Iff.rfl
  variation := ⟨@det_network_nonneg, minorNegative, minorRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ minorRejected
  dependence := minorDependence

def weightedCount_after_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@CFL.Grid.weightedCount_after) (Realization countSig) Unit Unit where
  unitName := `CFL.Grid.weightedCount_after.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid.afterFamily
  realizationSource := none
  generated := false
  arena := .source ⟨afterArena⟩
  objectArena := .source ⟨afterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source afterArena ⟨afterFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSig (countReadout).readout (countReadout).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.RankGrid
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"],
      stateBinder := 0,
      functionOperand := true,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms afterFamily
#print axioms weightedCount_after_audit

def weightedCount_same_column_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@CFL.Grid.weightedCount_same_column) (Realization countSig) Unit Unit where
  unitName := `CFL.Grid.weightedCount_same_column.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid.sameFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sameArena⟩
  objectArena := .source ⟨sameArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sameArena ⟨sameFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSig (countReadout).readout (countReadout).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.RankGrid
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"],
      stateBinder := 0,
      functionOperand := true,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms sameFamily
#print axioms weightedCount_same_column_audit

def weightedCount_sum_departures_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@CFL.Grid.weightedCount_sum_departures) (Realization departureSig) Unit Unit where
  unitName := `CFL.Grid.weightedCount_sum_departures.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid.departureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨departureArena⟩
  objectArena := .source ⟨departureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source departureArena ⟨departureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize departureSig (departureReadout).readout (departureReadout).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.RankGrid
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"],
      stateBinder := 0,
      functionOperand := true,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms departureFamily
#print axioms weightedCount_sum_departures_audit

def totallyNonnegative_reverse_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@CFL.totallyNonnegative_reverse) (Realization reversalSig) Unit Unit where
  unitName := `CFL.totallyNonnegative_reverse.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid.reversalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reversalArena⟩
  objectArena := .source ⟨reversalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reversalArena ⟨reversalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reversalSig (reversalReadout).readout (reversalReadout).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.RankGrid
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"],
      stateBinder := 1,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms reversalFamily
#print axioms totallyNonnegative_reverse_audit

def vertex_eq_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@CFL.Grid.vertex_eq) (Realization heightSig) Unit Unit where
  unitName := `CFL.Grid.vertex_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid.heightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨heightArena⟩
  objectArena := .source ⟨heightArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source heightArena ⟨heightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize heightSig (heightReadout).readout (heightReadout).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.RankGrid
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"],
      stateBinder := 3,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms heightFamily
#print axioms vertex_eq_audit

def det_network_nonneg_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@CFL.Grid.det_network_nonneg) (Realization minorSig) Unit Unit where
  unitName := `CFL.Grid.det_network_nonneg.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid.minorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minorArena⟩
  objectArena := .source ⟨minorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minorArena ⟨minorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minorSig (minorReadout).readout (minorReadout).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.RankGrid
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"],
      stateBinder := 6,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms minorFamily
#print axioms det_network_nonneg_audit

end
end Reg.D5.S3.Combinatorics.Poset.UMEL.RankGrid
