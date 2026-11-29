import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.Chordal.SevenFrame
import Reg.Support.SingleDependentReadout

/-! Registration laws for the Gram realization and the two frame covers. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.Reg.Support.SevenFrame (exists_gram exists_frame)
open KLLChordalGap LeanInformationAudit Matrix

noncomputable section

private theorem identity_dependence (A : Type) (a b : A) (hne : a ≠ b) :
    ObservationalDependence (signature Unit (fun _ => A) (fun _ => A))
      (realize (signature Unit (fun _ => A) (fun _ => A)) (fun _ _ x => x) (fun e => nomatch e)) :=
  fun _ => ⟨(), a, b, hne⟩

namespace Gram

private abbrev Mat := Matrix (Fin 28) (Fin 28) ℝ
private abbrev sig := signature Unit (fun _ => Mat) (fun _ => Mat)

private def actual : Realization sig := realize sig (fun _ _ H => H) (fun e => nomatch e)

private def bad : Realization sig := realize sig (fun _ _ _ => fun _ _ => -1) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ {H : Mat} (hH : H.IsHermitian) (hH2 : H * H = (4 : ℝ) • H) (hdiag : ∀ i, H i i = 1),
    ∃ v : Fin 28 → Fin 7 → ℝ, (∀ i j, dot (v i) (v j) = R.readout () () H i j) ∧
      ∀ a b, (∑ i, v i a * v i b) = if a = b then 4 else 0

private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  obtain ⟨H, hH, hH2, hdiag⟩ := exists_gram
  obtain ⟨v, hv, _⟩ := h hH hH2 hdiag
  have hbad := hv 0 0
  change dot (v 0) (v 0) = -1 at hbad
  have hnonneg : 0 ≤ dot (v 0) (v 0) := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  linarith only [hbad, hnonneg]

def family : Registration arena (type_of% @exists_seven_frame_of_gram) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_seven_frame_of_gram, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := identity_dependence Mat (fun _ _ => 0) (fun _ _ => 1)
    (fun h => by have he := congrFun (congrFun h 0) 0; norm_num at he)


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@exists_seven_frame_of_gram) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.exists_seven_frame_of_gram.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame.Gram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg",
        "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Gram

private abbrev Dir := Fin 7 → ℝ
private abbrev dirSig := signature Unit (fun _ => Dir) (fun _ => Dir)
private def dirActual : Realization dirSig := realize dirSig (fun _ _ x => x) (fun e => nomatch e)
private def dirBad : Realization dirSig := realize dirSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem dirDependence : ObservationalDependence dirSig dirActual :=
  identity_dependence Dir 0 (fun _ => 1) (fun h => by have he := congrFun h 0; norm_num at he)

namespace Exact

private abbrev law (R : Realization dirSig) : Prop :=
  ∀ (v : Fin 28 → Dir) (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (htight : ∀ a b, (∑ i, v i a * v i b) = if a = b then 4 else 0)
    (x : Dir), ∃ i, Real.sqrt (dot x x) ≤ Real.sqrt 3 * |dot (v i) (R.readout () () x)|

private abbrev arena : Arena := ⟨dirSig, law⟩

private theorem rejected : ¬ law dirBad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  obtain ⟨i, hi⟩ := h v hv hoff htight (v 0)
  change Real.sqrt (dot (v 0) (v 0)) ≤ Real.sqrt 3 * |dot (v i) 0| at hi
  rw [hv 0] at hi
  norm_num [dot] at hi

def family : Registration arena (type_of% @seven_exact_frame_cover) where
  actual := dirActual
  bridge := Iff.rfl
  variation := ⟨@seven_exact_frame_cover, dirBad, rejected⟩
  sensitivity := sensitivity law dirActual dirBad rejected
  dependence := dirDependence


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@seven_exact_frame_cover) (Realization dirSig) Unit Unit where
  unitName := `KLLChordalGap.seven_exact_frame_cover.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame.Exact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dirSig dirActual.readout dirActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg",
        "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exact

namespace Rough

private abbrev law (R : Realization dirSig) : Prop :=
  ∀ (v : Fin 28 → Dir) (hv : ∀ i, dot (v i) (v i) = 1)
    (H : Matrix (Fin 28) (Fin 28) ℝ)
    (hoff : ∀ i j, i ≠ j → |H i j| = 1 / 3)
    (hGram : (∑ i, ∑ j, (dot (v i) (v j) - H i j) ^ 2) ≤ (3 / 400 : ℝ) ^ 2)
    (hFrame : (∑ a, ∑ b,
      (∑ i, v i a * v i b - (if a = b then 4 else 0)) ^ 2) ≤ (27 / 800 : ℝ) ^ 2)
    (x : Dir) (hx : dot x x = 1),
    ∃ i, (1 / 2 : ℝ) ≤ |dot (v i) (R.readout () () x)|

private abbrev arena : Arena := ⟨dirSig, law⟩

private theorem rejected : ¬ law dirBad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  let H : Matrix (Fin 28) (Fin 28) ℝ := fun i j => dot (v i) (v j)
  obtain ⟨i, hi⟩ := h v hv H hoff (by norm_num [H]) (by norm_num [htight]) (v 0) (hv 0)
  change (1 / 2 : ℝ) ≤ |dot (v i) 0| at hi
  norm_num [dot] at hi

def family : Registration arena (type_of% @seven_rough_frame_cover) where
  actual := dirActual
  bridge := Iff.rfl
  variation := ⟨@seven_rough_frame_cover, dirBad, rejected⟩
  sensitivity := sensitivity law dirActual dirBad rejected
  dependence := dirDependence


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@seven_rough_frame_cover) (Realization dirSig) Unit Unit where
  unitName := `KLLChordalGap.seven_rough_frame_cover.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame.Rough.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dirSig dirActual.readout dirActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rough


end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame
