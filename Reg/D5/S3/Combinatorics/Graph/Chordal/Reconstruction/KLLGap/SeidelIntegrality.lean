import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Readouts for multiplicities and integral products of Seidel spectral factors. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open KLLChordalGap LeanInformationAudit Matrix Finset

noncomputable section

private abbrev cardSig := signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)
private abbrev absSig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def cardActual : Realization cardSig :=
  realize cardSig (fun _ _ s => s.card) (fun e => nomatch e)

private def absActual : Realization absSig :=
  realize absSig (fun _ _ r => |r|) (fun e => nomatch e)

private theorem card_depends : ObservationalDependence cardSig cardActual := by
  intro _
  refine ⟨1, ∅, univ, ?_⟩
  change (∅ : Finset (Fin 1)).card ≠ (univ : Finset (Fin 1)).card
  simp

private theorem abs_depends : ObservationalDependence absSig absActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change |(0:ℝ)| ≠ |(1:ℝ)|
  norm_num

private theorem hermitian_zero (n : ℕ) :
    ((0 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)).IsHermitian := by
  simp

private theorem spectrum_zero (n : ℕ) (i : Fin n) : (hermitian_zero n).eigenvalues i = 0 := by
  have h := (hermitian_zero n).eigenvalues_eq_zero_iff.mpr (by simp)
  exact congrFun h i

namespace Conj

private abbrev actual := cardActual
private def bad : Realization cardSig :=
  realize cardSig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev law (R : Realization cardSig) : Prop :=
  ∀ {n D : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hA : (S.map (Int.castRingHom ℝ)).IsHermitian), ¬ IsSquare D →
    R.readout () n (univ.filter fun i => hA.eigenvalues i = -Real.sqrt D) =
      (univ.filter fun i => hA.eigenvalues i = Real.sqrt D).card

private abbrev arena : Arena := ⟨cardSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hh := h (n := 0) (D := 2) 0 (hermitian_zero 0) Nat.prime_two.not_isSquare
  simp [bad, realize] at hh

private theorem dependence : ObservationalDependence cardSig actual := card_depends

def family : Registration arena (type_of% (@seidel_nonsquare_multiplicities_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidel_nonsquare_multiplicities_eq, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidel_nonsquare_multiplicities_eq) (Realization cardSig) Unit Unit where
  unitName := `KLLChordalGap.seidel_nonsquare_multiplicities_eq.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality.Conj.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Conj

namespace Quad

private abbrev actual := absActual
private def bad : Realization absSig :=
  realize absSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization absSig) : Prop :=
  ∀ {n D : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hA : (S.map (Int.castRingHom ℝ)).IsHermitian),
    1 ≤ ∏ i ∈ univ.filter (fun i => hA.eigenvalues i ^ 2 - (D : ℝ) ≠ 0),
      R.readout () () (hA.eigenvalues i ^ 2 - (D : ℝ))

private abbrev arena : Arena := ⟨absSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hh := h (n := 1) (D := 1) 0 (hermitian_zero 1)
  change 1 ≤ ∏ _i ∈ univ.filter (fun i : Fin 1 =>
    (hermitian_zero 1).eigenvalues i ^ 2 - (↑(1:ℕ):ℝ) ≠ 0), (0 : ℝ) at hh
  simp_rw [spectrum_zero] at hh
  norm_num at hh

private theorem dependence : ObservationalDependence absSig actual := abs_depends

def family : Registration arena (type_of% (@seidel_nonsquare_nonzero_prod_ge_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidel_nonsquare_nonzero_prod_ge_one, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidel_nonsquare_nonzero_prod_ge_one) (Realization absSig) Unit Unit where
  unitName := `KLLChordalGap.seidel_nonsquare_nonzero_prod_ge_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality.Quad.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize absSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Quad

namespace Shift

private abbrev actual := absActual
private def bad : Realization absSig :=
  realize absSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization absSig) : Prop :=
  ∀ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (q : ℤ)
    (hA : (S.map (Int.castRingHom ℝ)).IsHermitian),
    1 ≤ ∏ i ∈ univ.filter (fun i => hA.eigenvalues i + (q : ℝ) ≠ 0),
      R.readout () () (hA.eigenvalues i + (q : ℝ))

private abbrev arena : Arena := ⟨absSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hh := h (n := 1) 0 1 (hermitian_zero 1)
  change 1 ≤ ∏ _i ∈ univ.filter (fun i : Fin 1 =>
    (hermitian_zero 1).eigenvalues i + (↑(1:ℤ):ℝ) ≠ 0), (0 : ℝ) at hh
  simp_rw [spectrum_zero] at hh
  norm_num at hh

private theorem dependence : ObservationalDependence absSig actual := abs_depends

def family : Registration arena (type_of% (@seidel_even_nonzero_prod_ge_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidel_even_nonzero_prod_ge_one, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidel_even_nonzero_prod_ge_one) (Realization absSig) Unit Unit where
  unitName := `KLLChordalGap.seidel_even_nonzero_prod_ge_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality.Shift.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize absSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Shift

namespace Parity

private abbrev actual := cardActual
private def bad : Realization cardSig :=
  realize cardSig (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev law (R : Realization cardSig) : Prop :=
  ∀ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (q : ℤ), Even q →
    (∀ i, S i i = 0) → (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) →
    ∀ (hA : (S.map (Int.castRingHom ℝ)).IsHermitian),
    R.readout () n (univ.filter fun i => hA.eigenvalues i = -(q : ℝ)) ≤ 1

private abbrev arena : Arena := ⟨cardSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hh := h (n := 0) 0 0 (by decide) (by simp) (fun i => isEmptyElim i)
    (hermitian_zero 0)
  norm_num [bad, realize] at hh

private theorem dependence : ObservationalDependence cardSig actual := card_depends

def family : Registration arena (type_of% (@seidel_even_multiplicity_le_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidel_even_multiplicity_le_one, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidel_even_multiplicity_le_one) (Realization cardSig) Unit Unit where
  unitName := `KLLChordalGap.seidel_even_multiplicity_le_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality.Parity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Parity

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality
