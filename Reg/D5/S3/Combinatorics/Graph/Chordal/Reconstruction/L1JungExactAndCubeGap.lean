import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The exact Jung constants characterize the admissible real radius caps. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.L1JungGap SimpleGraph

noncomputable section

local instance : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena (bound : ℝ → Prop) : Arena where
  signature := sig
  Law R := ∀ r : ℝ, bound r ↔ R.readout () () (7 / 8) r

private theorem rejected_law (bound : ℝ → Prop)
    (h : ∀ r, bound r ↔ 7 / 8 ≤ r) : ¬ (arena bound).Law rejected := by
  intro hbad
  exact (hbad (7 / 8)).mp ((h (7 / 8)).mpr le_rfl)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private def makeFamily (bound : ℝ → Prop) (h : ∀ r, bound r ↔ 7 / 8 ≤ r) :
    Registration (arena bound) (∀ r, bound r ↔ 7 / 8 ≤ r) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨h, rejected, rejected_law bound h⟩
  sensitivity := sensitivity (arena bound).Law actual rejected (rejected_law bound h)
  dependence := dependence

def finiteEightFamily := makeFamily (FiniteJungBound 8) finiteJungBound_eight_iff
def finiteNineFamily := makeFamily (FiniteJungBound 9) finiteJungBound_nine_iff
def boundedEightFamily := makeFamily (JungBound 8) jungBound_eight_iff
def boundedNineFamily := makeFamily (JungBound 9) jungBound_nine_iff

def finiteEight : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteJungBound_eight_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.finiteJungBound_eight_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.finiteEightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena (FiniteJungBound 8)⟩
  objectArena := .source ⟨arena (FiniteJungBound 8)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena (FiniteJungBound 8)) ⟨finiteEightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def finiteNine : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteJungBound_nine_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.finiteJungBound_nine_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.finiteNineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena (FiniteJungBound 9)⟩
  objectArena := .source ⟨arena (FiniteJungBound 9)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena (FiniteJungBound 9)) ⟨finiteNineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundedEight : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_eight_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_eight_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.boundedEightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena (JungBound 8)⟩
  objectArena := .source ⟨arena (JungBound 8)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena (JungBound 8)) ⟨boundedEightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundedNine : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_nine_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_nine_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.boundedNineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena (JungBound 9)⟩
  objectArena := .source ⟨arena (JungBound 9)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena (JungBound 9)) ⟨boundedNineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev evenSig : Signature :=
  signature ℕ (fun _ => ℝ) (fun _ => Prop)

private def evenActual : Realization evenSig :=
  realize evenSig (fun _ h r => JungBound (2 * h) r) (fun e => nomatch e)

private def evenRejected : Realization evenSig :=
  realize evenSig (fun _ _ _ => False) (fun e => nomatch e)

private abbrev evenArena (n : ℕ) (κ : ℝ) : Arena where
  signature := evenSig
  Law R := ∀ {h : ℕ}, n ≤ h → Odd h → R.readout () h (evenJungCap h κ)

private theorem evenRejected_law (n : ℕ) (κ : ℝ) : ¬ (evenArena n κ).Law evenRejected := by
  intro h
  exact h (h := 2 * n + 1) (by omega) ⟨n, rfl⟩

private theorem evenDependence : ObservationalDependence evenSig evenActual := by
  intro _
  refine ⟨0, 0, -1, fun h => ?_⟩
  have hzero : JungBound 0 0 := by
    intro S _ _
    refine ⟨0, fun y _ => ?_⟩
    have hy0 : y = 0 := PiLp.ext fun i => Fin.elim0 i
    simp [hy0]
  have hbad : JungBound 0 (-1) := Eq.mp h hzero
  obtain ⟨c, hc⟩ := hbad {0} ⟨0, Set.mem_singleton _⟩ (by
    intro a ha b hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, sub_self, norm_zero]
    exact zero_le_one)
  exact (not_le_of_gt (by norm_num : (-1 : ℝ) < 0))
    ((norm_nonneg ((0 : LpHullGap.CoordinateSpace 1 0) - c)).trans
      (hc 0 (Set.mem_singleton _)))

private def makeEvenFamily (n : ℕ) (κ : ℝ) (h : ∀ {i : ℕ}, n ≤ i → Odd i →
    JungBound (2 * i) (evenJungCap i κ)) :
    Registration (evenArena n κ) (∀ {i : ℕ}, n ≤ i → Odd i → JungBound (2 * i) (evenJungCap i κ)) where
  actual := evenActual
  bridge := Iff.rfl
  variation := ⟨h, evenRejected, evenRejected_law n κ⟩
  sensitivity := sensitivity (evenArena n κ).Law evenActual evenRejected (evenRejected_law n κ)
  dependence := evenDependence

def evenFamily := makeEvenFamily 7 (1 / 10) @jungBound_even
def evenSharpFamily := makeEvenFamily 13 (1 / 4) @jungBound_even_sharp

def even : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_even) (Realization evenSig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_even.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.evenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨evenArena 7 (1 / 10)⟩
  objectArena := .source ⟨evenArena 7 (1 / 10)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (evenArena 7 (1 / 10)) ⟨evenFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evenSig (fun _ h r => JungBound (2 * h) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def evenSharp : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_even_sharp) (Realization evenSig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_even_sharp.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.evenSharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨evenArena 13 (1 / 4)⟩
  objectArena := .source ⟨evenArena 13 (1 / 4)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (evenArena 13 (1 / 4)) ⟨evenSharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evenSig (fun _ h r => JungBound (2 * h) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev intervalType (bound : ℝ → Prop) :=
  bound (25 / 28) ∧ (∀ r, bound r → 7 / 8 ≤ r) ∧ (25 / 28 : ℝ) < 17 / 19

private abbrev intervalArena (bound : ℝ → Prop) : Arena where
  signature := sig
  Law R := bound (25 / 28) ∧ (∀ r, bound r → R.readout () () (7 / 8) r) ∧ (25 / 28 : ℝ) < 17 / 19

private theorem intervalRejected_law (bound : ℝ → Prop) :
    ¬ (intervalArena bound).Law rejected := by
  intro h
  exact h.2.1 _ h.1

private def makeIntervalFamily (bound : ℝ → Prop) (h : intervalType bound) :
    Registration (intervalArena bound) (intervalType bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨h, rejected, intervalRejected_law bound⟩
  sensitivity := sensitivity (intervalArena bound).Law actual rejected (intervalRejected_law bound)
  dependence := dependence

def finiteTenFamily := makeIntervalFamily (FiniteJungBound 10) finiteJungBound_ten_interval
def boundedTenFamily := makeIntervalFamily (JungBound 10) jungBound_ten

section Chordal

open SimpleGraph.ChordalResidualExtension (Skew Triangle holonomy)
open SimpleGraph.LpHullGap (CoordinateSpace)

universe u

private abbrev chordalArena (d : ℕ) (r : ℝ) : Arena where
  signature := sig
  Law R := ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → CoordinateSpace 1 d)
    (_hg : Skew g) (_ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1),
    ∃ u : V → CoordinateSpace 1 d, ∀ x y, G.Adj x y →
      R.readout () () ‖g x y + u x - u y‖ r

private theorem chordal_two : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).IsChordal := by
  intro v c hc hlen
  have hcard := hc.support_nodup.length_le_card
  rw [List.length_tail, c.length_support] at hcard
  simp only [Fintype.card_ulift, Fintype.card_fin] at hcard
  omega

private theorem chordalRejected_law (d : ℕ) (r : ℝ) :
    ¬ (chordalArena.{u} d r).Law rejected := by
  intro h
  let V := ULift.{u} (Fin 2)
  let g : V → V → CoordinateSpace 1 d := fun _ _ => 0
  obtain ⟨f, hf⟩ := h (V := V) (G := ⊤) chordal_two g
    (by simp [g, Skew]) (by simp [g, holonomy])
  have hab : (⊤ : SimpleGraph V).Adj ⟨0⟩ ⟨1⟩ := by
    change (⟨0⟩ : V) ≠ ⟨1⟩
    decide
  exact hf ⟨0⟩ ⟨1⟩ hab

private def makeChordalFamily (d : ℕ) (r : ℝ) (h : (chordalArena.{u} d r).Law actual) :
    Registration (chordalArena.{u} d r) ((chordalArena.{u} d r).Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨h, rejected, chordalRejected_law d r⟩
  sensitivity := sensitivity (chordalArena.{u} d r).Law actual rejected (chordalRejected_law d r)
  dependence := dependence

def chordalEightFamily := makeChordalFamily 8 7 @chordal_reconstruction_eight.{u}
def chordalNineFamily := makeChordalFamily 9 7 @chordal_reconstruction_nine.{u}
def chordalTenFamily := makeChordalFamily 10 (25 / 3) @chordal_reconstruction_ten.{u}

private abbrev chordalEvenArena : Arena where
  signature := sig
  Law R := ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (_hG : G.IsChordal) {h : ℕ} {κ : ℝ}
    (_hh : 7 ≤ h) (_hodd : Odd h) (_hκ : κ = 1 / 10 ∨ 13 ≤ h ∧ κ = 1 / 4)
    (g : V → V → CoordinateSpace 1 (2 * h)) (_hg : Skew g)
    (_ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1),
    ∃ u : V → CoordinateSpace 1 (2 * h), ∀ x y, G.Adj x y →
      R.readout () () ‖g x y + u x - u y‖ (evenJungCap h κ / (1 - evenJungCap h κ))

private theorem chordalEvenRejected_law : ¬ chordalEvenArena.{u}.Law rejected := by
  intro h
  let V := ULift.{u} (Fin 2)
  let g : V → V → CoordinateSpace 1 (2 * 7) := fun _ _ => 0
  obtain ⟨f, hf⟩ := h (V := V) (G := ⊤) chordal_two (h := 7) (κ := 1 / 10)
    le_rfl ⟨3, rfl⟩ (Or.inl rfl) g (by simp [g, Skew]) (by simp [g, holonomy])
  have hab : (⊤ : SimpleGraph V).Adj ⟨0⟩ ⟨1⟩ := by
    change (⟨0⟩ : V) ≠ ⟨1⟩
    decide
  exact hf ⟨0⟩ ⟨1⟩ hab

def chordalEvenFamily : Registration chordalEvenArena.{u} (type_of% @chordal_reconstruction_even.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chordal_reconstruction_even.{u}, rejected, chordalEvenRejected_law⟩
  sensitivity := sensitivity chordalEvenArena.{u}.Law actual rejected chordalEvenRejected_law
  dependence := dependence

def chordalEight : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_eight.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_eight.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.chordalEightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordalArena.{u} 8 7⟩
  objectArena := .source ⟨chordalArena.{u} 8 7⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (chordalArena.{u} 8 7) ⟨chordalEightFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def chordalNine : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_nine.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_nine.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.chordalNineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordalArena.{u} 9 7⟩
  objectArena := .source ⟨chordalArena.{u} 9 7⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (chordalArena.{u} 9 7) ⟨chordalNineFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def chordalTen : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_ten.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_ten.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.chordalTenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordalArena.{u} 10 (25 / 3)⟩
  objectArena := .source ⟨chordalArena.{u} 10 (25 / 3)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (chordalArena.{u} 10 (25 / 3)) ⟨chordalTenFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def chordalEven : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_even.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_even.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.chordalEvenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordalEvenArena.{u}⟩
  objectArena := .source ⟨chordalEvenArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (chordalEvenArena.{u}) ⟨chordalEvenFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Chordal

def finiteTen : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteJungBound_ten_interval) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.finiteJungBound_ten_interval.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.finiteTenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨intervalArena (FiniteJungBound 10)⟩
  objectArena := .source ⟨intervalArena (FiniteJungBound 10)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (intervalArena (FiniteJungBound 10)) ⟨finiteTenFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundedTen : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_ten) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_ten.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.boundedTenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨intervalArena (JungBound 10)⟩
  objectArena := .source ⟨intervalArena (JungBound 10)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (intervalArena (JungBound 10)) ⟨boundedTenFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
