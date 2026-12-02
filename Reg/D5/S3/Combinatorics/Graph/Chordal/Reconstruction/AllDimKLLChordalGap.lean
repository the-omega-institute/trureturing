import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Escape registrations for chordal reconstruction bounds and the spherical transfer theorem. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open KLLChordalGap LeanInformationAudit
open Finset

noncomputable section
universe u v

private abbrev dimSig := signature Unit (fun _ => ℕ) (fun _ => ℝ)
private abbrev scalarSig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def dimActual : Realization dimSig :=
  realize dimSig (fun _ _ d => kllBound d) (fun e => nomatch e)

private def dimBad : Realization dimSig :=
  realize dimSig (fun _ _ _ => -1) (fun e => nomatch e)

private theorem bound_two : kllBound 2 = 4/3 := by
  unfold kllBound
  norm_num

private theorem bound_seven : kllBound 7 = 5/2 := by
  unfold kllBound
  norm_num

private theorem dimDependence : ObservationalDependence dimSig dimActual := by
  intro _
  refine ⟨(), 2, 7, ?_⟩
  change kllBound 2 ≠ kllBound 7
  rw [bound_two, bound_seven]
  norm_num

private abbrev TestSpace (d : ℕ) := ULift.{u} (Fin d → ℝ)

private abbrev TestVertex := ULift.{v} (Fin 2)

private def testGraph : SimpleGraph (TestVertex.{v}) := ⊤

private theorem testAdjacent : testGraph.{v}.Adj ⟨0⟩ ⟨1⟩ := by
  change (⟨0⟩ : TestVertex.{v}) ≠ ⟨1⟩
  decide

private theorem testChordal : testGraph.{v}.IsChordal := by
  intro x c hc hl
  exact False.elim (by
    have h := hc.isPath_tail.length_lt
    rw [SimpleGraph.Walk.length_tail] at h
    simp at h
    omega)

private theorem testFinrank (d : ℕ) : Module.finrank ℝ (TestSpace.{u} d) = d := by
  simp [TestSpace]

namespace Transfer

private def actual : Realization scalarSig :=
  realize scalarSig (fun _ _ C => C) (fun e => nomatch e)
private def bad : Realization scalarSig :=
  realize scalarSig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev law (R : Realization scalarSig) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    {d : ℕ} (_hd : 2 ≤ d) (_hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1)
    (C : ℝ)
    (_hbound : ∀ (I : Type v) [Fintype I] (u : I → Fin d → ℝ) (ν : I → ℝ),
      (∀ i, 0 ≤ ν i) → (∀ i, dot (u i) (u i) = 1) →
      (∑ i, ν i)^2 ≤ (d : ℝ) →
      (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1 →
      (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) ≤ C),
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ R.readout () () C
private abbrev arena : Arena := ⟨scalarSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  obtain ⟨p, hp⟩ := h (X := TestSpace.{u} 2) (V := TestVertex.{v})
    (by decide) (testFinrank 2) testChordal (fun _ _ => 0) (by simp) (by simp)
    (kllBound 2) (fun _ _ u ν => spherical_bound (by decide) u ν)
  have he := hp _ _ testAdjacent
  dsimp [bad, realize] at he
  exact (not_le_of_gt (by norm_num : (-1:ℝ) < 0)) ((norm_nonneg _).trans he)

private theorem dependence : ObservationalDependence scalarSig actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0:ℝ) ≠ 1
  norm_num

def family : Registration arena.{u,v} (type_of% (@reconstruction_le_of_spherical_bound.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reconstruction_le_of_spherical_bound.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@reconstruction_le_of_spherical_bound.{u,v}) (Realization scalarSig) Unit Unit where
  unitName := `KLLChordalGap.reconstruction_le_of_spherical_bound.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.Transfer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "body", "body", "body",
        "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transfer

namespace Universal

private abbrev actual := dimActual
private abbrev bad := dimBad
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    {d : ℕ} (_hd : 2 ≤ d) (_hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ R.readout () () d
private abbrev arena : Arena := ⟨dimSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  obtain ⟨p, hp⟩ := h (X := TestSpace.{u} 2) (V := TestVertex.{v})
    (by decide) (testFinrank 2) testChordal (fun _ _ => 0) (by simp) (by simp)
  have he := hp _ _ testAdjacent
  dsimp [bad, dimBad, realize] at he
  exact (not_le_of_gt (by norm_num : (-1:ℝ) < 0)) ((norm_nonneg _).trans he)

private theorem dependence : ObservationalDependence dimSig actual := dimDependence

def family : Registration arena.{u,v} (type_of% (@kll_chordal_reconstruction_le.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_reconstruction_le.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_reconstruction_le.{u,v}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_reconstruction_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.Universal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Universal

namespace Arithmetic

private abbrev actual := dimActual
private abbrev bad := dimBad
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    {d : ℕ} (_hd : 4 ≤ d) (b : Bool)
    (_hnonsq : b = false → ¬ IsSquare (d + 2))
    (_heven : b = true → ∃ q : ℕ, Even q ∧ q ^ 2 = d + 2)
    (_hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1),
    0 < seidelGap d b ∧ ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ R.readout () () d - seidelGap d b
private abbrev arena : Arena := ⟨dimSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  obtain ⟨hδ, p, hp⟩ := h (X := TestSpace.{u} 14) (V := TestVertex.{v})
    (by decide) true (by simp) (fun _ => ⟨4, by decide, by decide⟩)
    (testFinrank 14) testChordal (fun _ _ => 0) (by simp) (by simp)
  have he := hp _ _ testAdjacent
  dsimp [bad, dimBad, realize] at he
  linarith only [he, hδ, norm_nonneg (0 + p ⟨0⟩ - p ⟨1⟩)]

private theorem dependence : ObservationalDependence dimSig actual := dimDependence

def family : Registration arena.{u,v} (type_of% (@kll_chordal_gap_nonsquare_or_even_square.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_gap_nonsquare_or_even_square.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_gap_nonsquare_or_even_square.{u,v}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_gap_nonsquare_or_even_square.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.Arithmetic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "body", "body",
        "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Arithmetic

namespace AboveFour

private abbrev actual := dimActual
private abbrev bad := dimBad
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    {d : ℕ} (_hd : 4 ≤ d) (_hseven : d ≠ 7)
    (_hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ R.readout () () d - 1 / ((2 : ℝ) ^ 100 * (Real.sqrt ((d : ℝ) + 2)) ^ 7)
private abbrev arena : Arena := ⟨dimSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  obtain ⟨p, hp⟩ := h (X := TestSpace.{u} 4) (V := TestVertex.{v})
    (by decide) (by decide) (testFinrank 4) testChordal (fun _ _ => 0) (by simp) (by simp)
  have he := hp _ _ testAdjacent
  dsimp [bad, dimBad, realize] at he
  have hδ : 0 ≤ 1 / ((2 : ℝ) ^ 100 * (Real.sqrt ((4 : ℕ) + 2)) ^ 7) := by positivity
  linarith only [he, hδ, norm_nonneg (0 + p ⟨0⟩ - p ⟨1⟩)]

private theorem dependence : ObservationalDependence dimSig actual := dimDependence

def family : Registration arena.{u,v} (type_of% (@kll_chordal_gap_of_four_le_ne_seven.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_gap_of_four_le_ne_seven.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_gap_of_four_le_ne_seven.{u,v}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_gap_of_four_le_ne_seven.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.AboveFour.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "body", "body", "body", "arg",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AboveFour

namespace DimensionTwo

private abbrev gainSig : Signature.{max (u+1) (v+1) (max u v),v,0,max u v,0} :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ V : Type v, V → V → X) (fun p => p.2.1) (fun p => p.2.1 → p.1)

private def actual : Realization gainSig :=
  realize gainSig (fun _ p x => p.2.2 x) (fun e => nomatch e)

private def bad : Realization gainSig :=
  realize gainSig (fun _ p _ y => p.2.2 y y) (fun e => nomatch e)

private abbrev law (R : Realization gainSig.{u,v}) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    (_hdX : Module.finrank ℝ X = 2) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖R.readout () ⟨X,V,g⟩ x y + p x - p y‖ ≤ 4 / 3

private abbrev arena : Arena := ⟨gainSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  let c : TestSpace.{u} 2 := ⟨fun _ => 2⟩
  let g (x y : TestVertex.{v}) : TestSpace.{u} 2 := if x = y then c else 0
  have hrev : ∀ x y, testGraph.Adj x y → g y x = -g x y := by
    intro x y hxy
    change x ≠ y at hxy
    simp [g,hxy,hxy.symm]
  have htri : ∀ x y z, testGraph.Adj x y → testGraph.Adj y z → testGraph.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1 := by
    intro x y z hxy hyz hxz
    change x ≠ y at hxy
    change y ≠ z at hyz
    change x ≠ z at hxz
    simp [g,hxy,hyz,hxz.symm]
  obtain ⟨p,hp⟩ := h (X := TestSpace.{u} 2) (V := TestVertex.{v})
    (testFinrank 2) testChordal g hrev htri
  have h0 := hp _ _ testAdjacent
  have h1 := hp _ _ testAdjacent.symm
  change ‖g ⟨1⟩ ⟨1⟩ + p ⟨0⟩ - p ⟨1⟩‖ ≤ 4/3 at h0
  change ‖g ⟨0⟩ ⟨0⟩ + p ⟨1⟩ - p ⟨0⟩‖ ≤ 4/3 at h1
  simp only [g, ite_true] at h0 h1
  have he : (c + p ⟨0⟩ - p ⟨1⟩) + (c + p ⟨1⟩ - p ⟨0⟩) = c + c := by abel
  have hnorm := norm_add_le (c + p ⟨0⟩ - p ⟨1⟩) (c + p ⟨1⟩ - p ⟨0⟩)
  rw [he] at hnorm
  have hc : ‖c+c‖ = 4 := by
    change ‖fun _ : Fin 2 => (2:ℝ) + 2‖ = 4
    norm_num
  linarith only [h0,h1,hnorm,hc]

private theorem dependence : ObservationalDependence gainSig.{u,v} actual := by
  intro _
  let g (x _y : TestVertex.{v}) : ULift.{u} ℝ := ⟨x.down.val⟩
  refine ⟨⟨ULift.{u} ℝ, TestVertex.{v}, g⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  intro he
  have hh := congrArg (fun f : TestVertex.{v} → ULift.{u} ℝ => (f ⟨0⟩).down) he
  simp [actual, realize, g, TestVertex] at hh

def family : Registration arena.{u,v} (type_of% (@kll_chordal_dim_two_le.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_dim_two_le.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_dim_two_le.{u,v}) (Realization gainSig.{u,v}) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_dim_two_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.DimensionTwo.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body",
        "body", "body", "body", "fn", "arg", "arg", "fn",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DimensionTwo

namespace DimensionThree

private abbrev gainSig : Signature.{max (u+1) (v+1) (max u v),v,0,max u v,0} :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ V : Type v, V → V → X) (fun p => p.2.1) (fun p => p.2.1 → p.1)

private def actual : Realization gainSig :=
  realize gainSig (fun _ p x => p.2.2 x) (fun e => nomatch e)

private def bad : Realization gainSig :=
  realize gainSig (fun _ p _ y => p.2.2 y y) (fun e => nomatch e)

private abbrev law (R : Realization gainSig.{u,v}) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    (_hdX : Module.finrank ℝ X = 3) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖R.readout () ⟨X,V,g⟩ x y + p x - p y‖ ≤ (1 + Real.sqrt 5) / 2 - 1/(10 : ℝ)^75

private abbrev arena : Arena := ⟨gainSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  let c : TestSpace.{u} 3 := ⟨fun _ => 4⟩
  let g (x y : TestVertex.{v}) : TestSpace.{u} 3 := if x = y then c else 0
  have hrev : ∀ x y, testGraph.Adj x y → g y x = -g x y := by
    intro x y hxy
    change x ≠ y at hxy
    simp [g,hxy,hxy.symm]
  have htri : ∀ x y z, testGraph.Adj x y → testGraph.Adj y z → testGraph.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1 := by
    intro x y z hxy hyz hxz
    change x ≠ y at hxy
    change y ≠ z at hyz
    change x ≠ z at hxz
    simp [g,hxy,hyz,hxz.symm]
  obtain ⟨p,hp⟩ := h (X := TestSpace.{u} 3) (V := TestVertex.{v})
    (testFinrank 3) testChordal g hrev htri
  have h0 := hp _ _ testAdjacent
  have h1 := hp _ _ testAdjacent.symm
  change ‖g ⟨1⟩ ⟨1⟩ + p ⟨0⟩ - p ⟨1⟩‖ ≤ (1 + Real.sqrt 5) / 2 - 1/(10 : ℝ)^75 at h0
  change ‖g ⟨0⟩ ⟨0⟩ + p ⟨1⟩ - p ⟨0⟩‖ ≤ (1 + Real.sqrt 5) / 2 - 1/(10 : ℝ)^75 at h1
  simp only [g, ite_true] at h0 h1
  have he : (c + p ⟨0⟩ - p ⟨1⟩) + (c + p ⟨1⟩ - p ⟨0⟩) = c + c := by abel
  have hnorm := norm_add_le (c + p ⟨0⟩ - p ⟨1⟩) (c + p ⟨1⟩ - p ⟨0⟩)
  rw [he] at hnorm
  have hc : ‖c+c‖ = 8 := by
    change ‖fun _ : Fin 3 => (4:ℝ) + 4‖ = 8
    norm_num
  have hs : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
  linarith only [h0,h1,hnorm,hc,hs]

private theorem dependence : ObservationalDependence gainSig.{u,v} actual := by
  intro _
  let g (x _y : TestVertex.{v}) : ULift.{u} ℝ := ⟨x.down.val⟩
  refine ⟨⟨ULift.{u} ℝ, TestVertex.{v}, g⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  intro he
  have hh := congrArg (fun f : TestVertex.{v} → ULift.{u} ℝ => (f ⟨0⟩).down) he
  simp [actual, realize, g, TestVertex] at hh

def family : Registration arena.{u,v} (type_of% (@kll_chordal_gap_dim_three.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_gap_dim_three.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_gap_dim_three.{u,v}) (Realization gainSig.{u,v}) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_gap_dim_three.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.DimensionThree.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body",
        "body", "body", "body", "fn", "arg", "arg", "fn",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DimensionThree

namespace DimensionSeven

private abbrev gainSig : Signature.{max (u+1) (v+1) (max u v),v,0,max u v,0} :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ V : Type v, V → V → X) (fun p => p.2.1) (fun p => p.2.1 → p.1)

private def actual : Realization gainSig :=
  realize gainSig (fun _ p x => p.2.2 x) (fun e => nomatch e)

private def bad : Realization gainSig :=
  realize gainSig (fun _ p _ y => p.2.2 y y) (fun e => nomatch e)

private abbrev law (R : Realization gainSig.{u,v}) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    (_hdX : Module.finrank ℝ X = 7) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖R.readout () ⟨X,V,g⟩ x y + p x - p y‖ ≤ 5/2 - 1/(4800 : ℝ)^2

private abbrev arena : Arena := ⟨gainSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  let c : TestSpace.{u} 7 := ⟨fun _ => 4⟩
  let g (x y : TestVertex.{v}) : TestSpace.{u} 7 := if x = y then c else 0
  have hrev : ∀ x y, testGraph.Adj x y → g y x = -g x y := by
    intro x y hxy
    change x ≠ y at hxy
    simp [g,hxy,hxy.symm]
  have htri : ∀ x y z, testGraph.Adj x y → testGraph.Adj y z → testGraph.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1 := by
    intro x y z hxy hyz hxz
    change x ≠ y at hxy
    change y ≠ z at hyz
    change x ≠ z at hxz
    simp [g,hxy,hyz,hxz.symm]
  obtain ⟨p,hp⟩ := h (X := TestSpace.{u} 7) (V := TestVertex.{v})
    (testFinrank 7) testChordal g hrev htri
  have h0 := hp _ _ testAdjacent
  have h1 := hp _ _ testAdjacent.symm
  change ‖g ⟨1⟩ ⟨1⟩ + p ⟨0⟩ - p ⟨1⟩‖ ≤ 5/2 - 1/(4800 : ℝ)^2 at h0
  change ‖g ⟨0⟩ ⟨0⟩ + p ⟨1⟩ - p ⟨0⟩‖ ≤ 5/2 - 1/(4800 : ℝ)^2 at h1
  simp only [g, ite_true] at h0 h1
  have he : (c + p ⟨0⟩ - p ⟨1⟩) + (c + p ⟨1⟩ - p ⟨0⟩) = c + c := by abel
  have hnorm := norm_add_le (c + p ⟨0⟩ - p ⟨1⟩) (c + p ⟨1⟩ - p ⟨0⟩)
  rw [he] at hnorm
  have hc : ‖c+c‖ = 8 := by
    change ‖fun _ : Fin 7 => (4:ℝ) + 4‖ = 8
    norm_num
  norm_num at h0 h1
  linarith only [h0,h1,hnorm,hc]

private theorem dependence : ObservationalDependence gainSig.{u,v} actual := by
  intro _
  let g (x _y : TestVertex.{v}) : ULift.{u} ℝ := ⟨x.down.val⟩
  refine ⟨⟨ULift.{u} ℝ, TestVertex.{v}, g⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  intro he
  have hh := congrArg (fun f : TestVertex.{v} → ULift.{u} ℝ => (f ⟨0⟩).down) he
  simp [actual, realize, g, TestVertex] at hh

def family : Registration arena.{u,v} (type_of% (@kll_chordal_gap_dim_seven.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_gap_dim_seven.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_gap_dim_seven.{u,v}) (Realization gainSig.{u,v}) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_gap_dim_seven.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.DimensionSeven.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body",
        "body", "body", "body", "fn", "arg", "arg", "fn",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DimensionSeven

namespace UniformRate

private abbrev actual := dimActual
private abbrev bad := dimBad
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Finite V]
    {d : ℕ} (_hd : 3 ≤ d)
    (_hdX : Module.finrank ℝ X = d) {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → X) (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ R.readout () () d - (1 / (10 : ℝ)^75) / (Real.sqrt ((d : ℝ) + 2))^7
private abbrev arena : Arena := ⟨dimSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  obtain ⟨p, hp⟩ := h (X := TestSpace.{u} 4) (V := TestVertex.{v})
    (by decide) (testFinrank 4) testChordal (fun _ _ => 0) (by simp) (by simp)
  have he := hp _ _ testAdjacent
  dsimp [bad, dimBad, realize] at he
  have hδ : 0 ≤ (1 / (10 : ℝ)^75) / (Real.sqrt ((4 : ℕ) + 2))^7 := by positivity
  linarith only [he, hδ, norm_nonneg (0 + p ⟨0⟩ - p ⟨1⟩)]

private theorem dependence : ObservationalDependence dimSig actual := dimDependence

def family : Registration arena.{u,v} (type_of% (@kll_chordal_gap_omega_d_neg_seven_halves.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_gap_omega_d_neg_seven_halves.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_gap_omega_d_neg_seven_halves.{u,v}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_gap_omega_d_neg_seven_halves.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.UniformRate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "body", "arg",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniformRate


namespace Strict

private abbrev actual := dimActual
private abbrev bad := dimBad
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {d : ℕ}, 3 ≤ d →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X] [Finite V], Module.finrank ℝ X = d →
    ∀ {G : SimpleGraph V}, G.IsChordal → ∀ g : V → V → X,
    (∀ x y, G.Adj x y → g y x = -g x y) →
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      ‖g x y + g y z + g z x‖ ≤ 1) →
    ∃ p : V → X, ∀ x y, G.Adj x y →
      ‖g x y + p x - p y‖ ≤ R.readout () () d - δ

private abbrev arena : Arena := ⟨dimSig, law.{u,v}⟩

private theorem rejected : ¬ law.{u,v} bad := by
  intro h
  obtain ⟨δ,hδ,hfit⟩ := h (d := 3) (by decide)
  obtain ⟨p, hp⟩ := hfit (X := TestSpace.{u} 3) (V := TestVertex.{v})
    (testFinrank 3) testChordal (fun _ _ => 0) (by simp) (by simp)
  have he := hp _ _ testAdjacent
  dsimp [bad, dimBad, realize] at he
  linarith only [he, hδ, norm_nonneg (0 + p ⟨0⟩ - p ⟨1⟩)]

def family : Registration arena.{u,v}
    (type_of% (@kll_chordal_strict_gap_all_dim_ge_three.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_strict_gap_all_dim_ge_three.{u,v}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dimDependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@kll_chordal_strict_gap_all_dim_ge_three.{u,v}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_strict_gap_all_dim_ge_three.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap.Strict.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Strict

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.AllDimKLLChordalGap
