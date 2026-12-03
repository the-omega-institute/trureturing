import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The Jung and reconstruction bounds constrain their stated radii. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph SimpleGraph.L1JungGap
open SimpleGraph.ChordalResidualExtension (Skew Triangle holonomy)
open SimpleGraph.LpHullGap (CoordinateSpace)

universe u

noncomputable section

local instance : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private abbrev exactArena (bound : ℝ → Prop) : Arena where
  signature := sig
  Law R := ∀ r : ℝ, bound r ↔ R.readout () () (7 / 8) r

private theorem exactRejected (bound : ℝ → Prop)
    (h : ∀ r, bound r ↔ 7 / 8 ≤ r) : ¬ (exactArena bound).Law rejected := by
  intro hbad
  exact (hbad (7 / 8)).mp ((h (7 / 8)).mpr le_rfl)

private abbrev intervalArena (bound : ℝ → Prop) : Arena where
  signature := sig
  Law R := bound (25 / 28) ∧ (∀ r, bound r → R.readout () () (7 / 8) r) ∧ (25 / 28 : ℝ) < 17 / 19

private theorem intervalRejected (bound : ℝ → Prop) : ¬ (intervalArena bound).Law rejected := by
  intro h
  exact h.2.1 _ h.1

private abbrev chordalArena (d : ℕ) (r : ℝ) : Arena where
  signature := sig
  Law R := ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → CoordinateSpace 1 d)
    (_hg : Skew g) (_ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1),
    ∃ u : V → CoordinateSpace 1 d, ∀ x y, G.Adj x y →
      R.readout () () ‖g x y + u x - u y‖ r

private theorem chordal_two : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).IsChordal := by
  intro v c hc _
  have hcard := hc.support_nodup.length_le_card
  rw [List.length_tail, c.length_support] at hcard
  simp only [Fintype.card_ulift, Fintype.card_fin] at hcard
  omega

private theorem two_adj : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).Adj ⟨0⟩ ⟨1⟩ := by
  change (⟨0⟩ : ULift.{u} (Fin 2)) ≠ ⟨1⟩
  decide

private theorem chordalRejected (d : ℕ) (r : ℝ) : ¬ (chordalArena.{u} d r).Law rejected := by
  intro h
  let V := ULift.{u} (Fin 2)
  let g : V → V → CoordinateSpace 1 d := fun _ _ => 0
  obtain ⟨_, hf⟩ := h (V := V) (G := ⊤) chordal_two g
    (by simp [g, Skew]) (by simp [g, holonomy])
  exact hf ⟨0⟩ ⟨1⟩ two_adj

private abbrev chordalEvenArena : Arena where
  signature := sig
  Law R := ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (_hG : G.IsChordal) {h : ℕ} {κ : ℝ}
    (_hh : 7 ≤ h) (_hodd : Odd h) (_hκ : κ = 1 / 10 ∨ 13 ≤ h ∧ κ = 1 / 4)
    (g : V → V → CoordinateSpace 1 (2 * h)) (_hg : Skew g)
    (_ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1),
    ∃ u : V → CoordinateSpace 1 (2 * h), ∀ x y, G.Adj x y →
      R.readout () () ‖g x y + u x - u y‖ (evenJungCap h κ / (1 - evenJungCap h κ))

private theorem chordalEvenRejected : ¬ chordalEvenArena.{u}.Law rejected := by
  intro h
  let V := ULift.{u} (Fin 2)
  let g : V → V → CoordinateSpace 1 (2 * 7) := fun _ _ => 0
  obtain ⟨_, hf⟩ := h (V := V) (G := ⊤) chordal_two (h := 7) (κ := 1 / 10)
    le_rfl ⟨3, rfl⟩ (Or.inl rfl) g (by simp [g, Skew]) (by simp [g, holonomy])
  exact hf ⟨0⟩ ⟨1⟩ two_adj

private abbrev evenSig : Signature := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def evenActual (κ : ℝ) : Realization evenSig :=
  realize evenSig (fun _ _ h => evenJungCap h κ) (fun e => nomatch e)

private def evenRejected : Realization evenSig :=
  realize evenSig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev evenRadiusArena (n : ℕ) : Arena where
  signature := evenSig
  Law R := ∀ {h : ℕ}, n ≤ h → Odd h → JungBound (2 * h) (R.readout () () h)

private theorem evenRejected_law (n : ℕ) : ¬ (evenRadiusArena n).Law evenRejected := by
  intro h
  let X := CoordinateSpace 1 (2 * (2 * n + 1))
  have hbad : JungBound (2 * (2 * n + 1)) (-1) := h (h := 2 * n + 1) (by omega) ⟨n, rfl⟩
  obtain ⟨c, hc⟩ := hbad {(0 : X)} ⟨0, Set.mem_singleton _⟩ (by
    intro a ha b hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, sub_self, norm_zero]
    exact zero_le_one)
  have he := hc 0 (Set.mem_singleton _)
  exact (not_le_of_gt (by norm_num : (-1 : ℝ) < 0)) ((norm_nonneg ((0 : X) - c)).trans he)

private theorem evenDependence (κ : ℝ) (hκ : κ = 1 / 10 ∨ κ = 1 / 4) :
    ObservationalDependence evenSig (evenActual κ) := by
  intro _
  refine ⟨(), 1, 2, fun h => ?_⟩
  change evenJungCap 1 κ = evenJungCap 2 κ at h
  rcases hκ with rfl | rfl <;> norm_num [evenJungCap] at h

private abbrev finiteEightArena : Arena := exactArena (FiniteJungBound 8)

def finiteEightFamily : Registration finiteEightArena (type_of% @finiteJungBound_eight_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finiteJungBound_eight_iff, rejected, exactRejected (FiniteJungBound 8) finiteJungBound_eight_iff⟩
  sensitivity := sensitivity finiteEightArena.Law (actual) rejected
    (exactRejected (FiniteJungBound 8) finiteJungBound_eight_iff)
  dependence := dependence

def finiteEight : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteJungBound_eight_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.finiteJungBound_eight_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.finiteEightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finiteEightArena⟩
  objectArena := .source ⟨finiteEightArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteEightArena ⟨finiteEightFamily⟩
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

private abbrev finiteNineArena : Arena := exactArena (FiniteJungBound 9)

def finiteNineFamily : Registration finiteNineArena (type_of% @finiteJungBound_nine_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finiteJungBound_nine_iff, rejected, exactRejected (FiniteJungBound 9) finiteJungBound_nine_iff⟩
  sensitivity := sensitivity finiteNineArena.Law (actual) rejected
    (exactRejected (FiniteJungBound 9) finiteJungBound_nine_iff)
  dependence := dependence

def finiteNine : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteJungBound_nine_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.finiteJungBound_nine_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.finiteNineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finiteNineArena⟩
  objectArena := .source ⟨finiteNineArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteNineArena ⟨finiteNineFamily⟩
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

private abbrev boundedEightArena : Arena := exactArena (JungBound 8)

def boundedEightFamily : Registration boundedEightArena (type_of% @jungBound_eight_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jungBound_eight_iff, rejected, exactRejected (JungBound 8) jungBound_eight_iff⟩
  sensitivity := sensitivity boundedEightArena.Law (actual) rejected
    (exactRejected (JungBound 8) jungBound_eight_iff)
  dependence := dependence

def boundedEight : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_eight_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_eight_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.boundedEightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundedEightArena⟩
  objectArena := .source ⟨boundedEightArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundedEightArena ⟨boundedEightFamily⟩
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

private abbrev boundedNineArena : Arena := exactArena (JungBound 9)

def boundedNineFamily : Registration boundedNineArena (type_of% @jungBound_nine_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jungBound_nine_iff, rejected, exactRejected (JungBound 9) jungBound_nine_iff⟩
  sensitivity := sensitivity boundedNineArena.Law (actual) rejected
    (exactRejected (JungBound 9) jungBound_nine_iff)
  dependence := dependence

def boundedNine : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_nine_iff) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_nine_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.boundedNineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundedNineArena⟩
  objectArena := .source ⟨boundedNineArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundedNineArena ⟨boundedNineFamily⟩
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

private abbrev finiteTenArena : Arena := intervalArena (FiniteJungBound 10)

def finiteTenFamily : Registration finiteTenArena (type_of% @finiteJungBound_ten_interval) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finiteJungBound_ten_interval, rejected, intervalRejected (FiniteJungBound 10)⟩
  sensitivity := sensitivity finiteTenArena.Law (actual) rejected
    (intervalRejected (FiniteJungBound 10))
  dependence := dependence

def finiteTen : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteJungBound_ten_interval) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.finiteJungBound_ten_interval.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.finiteTenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finiteTenArena⟩
  objectArena := .source ⟨finiteTenArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteTenArena ⟨finiteTenFamily⟩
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

private abbrev boundedTenArena : Arena := intervalArena (JungBound 10)

def boundedTenFamily : Registration boundedTenArena (type_of% @jungBound_ten) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jungBound_ten, rejected, intervalRejected (JungBound 10)⟩
  sensitivity := sensitivity boundedTenArena.Law (actual) rejected
    (intervalRejected (JungBound 10))
  dependence := dependence

def boundedTen : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_ten) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_ten.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.boundedTenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundedTenArena⟩
  objectArena := .source ⟨boundedTenArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundedTenArena ⟨boundedTenFamily⟩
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

private abbrev chordalEightArena : Arena := chordalArena.{u} 8 7

def chordalEightFamily : Registration chordalEightArena.{u} (type_of% @chordal_reconstruction_eight.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chordal_reconstruction_eight.{u}, rejected, chordalRejected 8 7⟩
  sensitivity := sensitivity chordalEightArena.{u}.Law (actual) rejected
    (chordalRejected 8 7)
  dependence := dependence

def chordalEight : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_eight.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_eight.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.chordalEightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordalEightArena.{u}⟩
  objectArena := .source ⟨chordalEightArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordalEightArena.{u} ⟨chordalEightFamily.{u}⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev chordalNineArena : Arena := chordalArena.{u} 9 7

def chordalNineFamily : Registration chordalNineArena.{u} (type_of% @chordal_reconstruction_nine.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chordal_reconstruction_nine.{u}, rejected, chordalRejected 9 7⟩
  sensitivity := sensitivity chordalNineArena.{u}.Law (actual) rejected
    (chordalRejected 9 7)
  dependence := dependence

def chordalNine : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_nine.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_nine.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.chordalNineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordalNineArena.{u}⟩
  objectArena := .source ⟨chordalNineArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordalNineArena.{u} ⟨chordalNineFamily.{u}⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev chordalTenArena : Arena := chordalArena.{u} 10 (25 / 3)

def chordalTenFamily : Registration chordalTenArena.{u} (type_of% @chordal_reconstruction_ten.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chordal_reconstruction_ten.{u}, rejected, chordalRejected 10 (25 / 3)⟩
  sensitivity := sensitivity chordalTenArena.{u}.Law (actual) rejected
    (chordalRejected 10 (25 / 3))
  dependence := dependence

def chordalTen : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_ten.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_ten.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.chordalTenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordalTenArena.{u}⟩
  objectArena := .source ⟨chordalTenArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordalTenArena.{u} ⟨chordalTenFamily.{u}⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def chordalEvenFamily : Registration chordalEvenArena.{u} (type_of% @chordal_reconstruction_even.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chordal_reconstruction_even.{u}, rejected, chordalEvenRejected⟩
  sensitivity := sensitivity chordalEvenArena.{u}.Law (actual) rejected
    (chordalEvenRejected)
  dependence := dependence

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
  realization := .source chordalEvenArena.{u} ⟨chordalEvenFamily.{u}⟩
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

private abbrev evenArena : Arena := evenRadiusArena 7

def evenFamily : Registration evenArena (type_of% @jungBound_even) where
  actual := evenActual (1 / 10)
  bridge := Iff.rfl
  variation := ⟨@jungBound_even, evenRejected, evenRejected_law 7⟩
  sensitivity := sensitivity evenArena.Law (evenActual (1 / 10)) evenRejected
    (evenRejected_law 7)
  dependence := evenDependence _ (Or.inl rfl)

def even : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_even) (Realization evenSig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_even.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.evenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨evenArena⟩
  objectArena := .source ⟨evenArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source evenArena ⟨evenFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evenSig (fun _ _ h => evenJungCap h (1 / 10)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev evenSharpArena : Arena := evenRadiusArena 13

def evenSharpFamily : Registration evenSharpArena (type_of% @jungBound_even_sharp) where
  actual := evenActual (1 / 4)
  bridge := Iff.rfl
  variation := ⟨@jungBound_even_sharp, evenRejected, evenRejected_law 13⟩
  sensitivity := sensitivity evenSharpArena.Law (evenActual (1 / 4)) evenRejected
    (evenRejected_law 13)
  dependence := evenDependence _ (Or.inr rfl)

def evenSharp : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jungBound_even_sharp) (Realization evenSig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.jungBound_even_sharp.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap.evenSharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨evenSharpArena⟩
  objectArena := .source ⟨evenSharpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source evenSharpArena ⟨evenSharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evenSig (fun _ _ h => evenJungCap h (1 / 4)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungExactAndCubeGap
