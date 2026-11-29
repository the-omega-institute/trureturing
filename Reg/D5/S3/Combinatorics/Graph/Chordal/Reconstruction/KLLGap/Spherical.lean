import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Readout registrations for spherical moments and the quartic majorant. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open KLLChordalGap LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open Finset

noncomputable section

private def unitVector (d : ℕ) (i : Fin d) : ℝ := if i.val = 0 then 1 else 0

private theorem dot_unitVector_diag {d : ℕ} (hd : 0 < d) :
    dot (unitVector d) (unitVector d) = 1 := by
  have h (i : Fin d) : unitVector d i * unitVector d i =
      (if i = (⟨0, hd⟩ : Fin d) then 1 else 0) := by
    by_cases hi : i.val = 0
    · have he : i = (⟨0, hd⟩ : Fin d) := Fin.ext hi
      simp [unitVector, he]
    · have he : i ≠ (⟨0, hd⟩ : Fin d) := fun e => hi (congrArg Fin.val e)
      simp [unitVector, hi, he]
  simp [dot, h]

private theorem bound_dim_two : kllBound 2 = 4/3 := by
  unfold kllBound
  have h : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h]

private theorem bound_dim_seven : kllBound 7 = 5/2 := by
  unfold kllBound
  have h : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h]

private theorem s_two : kllS 2 = 1/2 := by
  unfold kllS
  have h : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h]
private theorem s_seven : kllS 7 = 1/3 := by
  unfold kllS
  have h : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h]

private theorem dim_two_slack_nonneg :
    0 ≤ kllA 2 * (2 - (∑ _i : Unit, (1:ℝ))^2) +
        kllB 2 * (1 - ∑ _i : Unit, ∑ _j : Unit, (1:ℝ)*1*(dot (unitVector 2) (unitVector 2))^2) +
        (∑ _i : Unit, ∑ _j : Unit, (1:ℝ)*1*kllQ 2 |dot (unitVector 2) (unitVector 2)|) := by
  rw [show dot (unitVector 2) (unitVector 2) = 1 from dot_unitVector_diag (by decide)]
  simp [kllQ, (kllA_pos 2).le]

namespace Harmonic

universe u

private abbrev sig := signature ℕ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ d t => H4 d t) (fun e => nomatch e)

private def bad : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ {I : Type u} [Fintype I] {d : ℕ} (u : I → Fin d → ℝ) (ν : I → ℝ),
    (∀ i, dot (u i) (u i) = 1) →
    0 ≤ ∑ i, ∑ j, ν i * ν j * R.readout () d (dot (u i) (u j))

private abbrev arena : Arena := ⟨sig, law.{u}⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  have hbad := h (I := ULift.{u} Unit) (d := 2) (fun _ => unitVector 2)
    (fun _ => 1) (fun _ => dot_unitVector_diag (by decide))
  norm_num [bad, realize] at hbad

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨2, 0, 1/2, ?_⟩
  change H4 2 0 ≠ H4 2 (1/2)
  norm_num [H4]

def family : Registration arena.{u} (type_of% (@harmonic_nonneg.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@harmonic_nonneg.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@harmonic_nonneg.{u}) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.harmonic_nonneg.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.Harmonic.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg",
        "body", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Harmonic
private abbrev dimSig := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def byDimension (f : ℕ → ℝ) : Realization dimSig :=
  realize dimSig (fun _ _ d => f d) (fun e => nomatch e)

private theorem byDimension_dependence {f : ℕ → ℝ} {d e : ℕ} (h : f d ≠ f e) :
    ObservationalDependence dimSig (byDimension f) := by
  intro i
  exact ⟨(), d, e, h⟩

private theorem C_varies : kllC 2 ≠ kllC 7 := by
  unfold kllC
  rw [s_two, s_seven]
  norm_num

private theorem A_varies : kllA 2 ≠ kllA 7 := by
  unfold kllA kllC
  rw [s_two, s_seven]
  norm_num

private theorem B_varies : kllB 2 ≠ kllB 7 := by
  unfold kllB kllC
  rw [s_two, s_seven]
  norm_num

private theorem S_varies : kllS 2 ≠ kllS 7 := by rw [s_two, s_seven]; norm_num

private theorem bound_varies : kllBound 2 ≠ kllBound 7 := by
  rw [bound_dim_two, bound_dim_seven]
  norm_num

namespace SPositive

private def actual := byDimension kllS
private def bad := byDimension (fun _ => -1)
private abbrev law (R : Realization dimSig) : Prop := ∀ d : ℕ, 0 < R.readout () () d
private abbrev arena : Arena := ⟨dimSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hb := h 2
  norm_num [bad, byDimension, realize] at hb

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence S_varies

def family : Registration arena (type_of% (@kllS_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kllS_pos, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@kllS_pos) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kllS_pos.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.SPositive.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SPositive

namespace CPositive

private def actual := byDimension kllC
private def bad := byDimension (fun _ => -1)
private abbrev law (R : Realization dimSig) : Prop := ∀ d : ℕ, 0 < R.readout () () d
private abbrev arena : Arena := ⟨dimSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hb := h 2
  norm_num [bad, byDimension, realize] at hb

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence C_varies

def family : Registration arena (type_of% (@kllC_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kllC_pos, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@kllC_pos) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kllC_pos.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.CPositive.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CPositive

namespace APositive

private def actual := byDimension kllA
private def bad := byDimension (fun _ => -1)
private abbrev law (R : Realization dimSig) : Prop := ∀ d : ℕ, 0 < R.readout () () d
private abbrev arena : Arena := ⟨dimSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hb := h 2
  norm_num [bad, byDimension, realize] at hb

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence A_varies

def family : Registration arena (type_of% (@kllA_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kllA_pos, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@kllA_pos) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kllA_pos.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.APositive.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end APositive

namespace BPositive

private def actual := byDimension kllB
private def bad := byDimension (fun _ => -1)
private abbrev law (R : Realization dimSig) : Prop := ∀ {d : ℕ}, 2 ≤ d → 0 < R.readout () () d
private abbrev arena : Arena := ⟨dimSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hb := h (d := 2) (by decide)
  norm_num [bad, byDimension, realize] at hb

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence B_varies

def family : Registration arena (type_of% (@kllB_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kllB_pos, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@kllB_pos) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kllB_pos.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.BPositive.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BPositive

namespace CoefficientIdentity

private def actual := byDimension kllBound
private def bad := byDimension (fun _ => -1)
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ d : ℕ, (d:ℝ)*kllA d + kllB d = R.readout () () d
private abbrev arena : Arena := ⟨dimSig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hb : (2:ℝ)*kllA 2 + kllB 2 = -1 := h 2
  rw [show (2:ℝ)*kllA 2+kllB 2=kllBound 2 from kll_A_B 2, bound_dim_two] at hb
  norm_num at hb

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence bound_varies

def family : Registration arena (type_of% (@kll_A_B)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_A_B, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@kll_A_B) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.kll_A_B.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.CoefficientIdentity.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientIdentity

namespace QuarticNonnegative

private abbrev sig := signature ℕ (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig := realize sig (fun _ d t => kllQ d t) (fun e => nomatch e)
private def bad : Realization sig := realize sig (fun _ _ _ => -1) (fun e => nomatch e)
private abbrev law (R : Realization sig) : Prop :=
  ∀ (d : ℕ) {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 ≤ R.readout () d t
private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hb := h 2 (t := 1) (by norm_num) (by norm_num)
  norm_num [bad, realize] at hb

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  exact ⟨2, 0, 1, by
    change kllQ 2 0 ≠ kllQ 2 1
    unfold kllQ kllC
    rw [s_two]
    norm_num⟩

def family : Registration arena (type_of% (@kllQ_nonneg)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kllQ_nonneg, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@kllQ_nonneg) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.kllQ_nonneg.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.QuarticNonnegative.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuarticNonnegative

namespace DotCap

private abbrev params := Σ d : ℕ, Fin d → ℝ
private abbrev sig := signature params (fun p => Fin p.1 → ℝ) (fun _ => ℝ)
private def actual : Realization sig := realize sig (fun _ p v => dot p.2 v) (fun e => nomatch e)
private def bad : Realization sig := realize sig (fun _ _ _ => 2) (fun e => nomatch e)
private abbrev law (R : Realization sig) : Prop :=
  ∀ {d : ℕ} (u v : Fin d → ℝ), dot u u = 1 → dot v v = 1 →
    |R.readout () ⟨d,u⟩ v| ≤ 1
private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hu := dot_unitVector_diag (by decide : 0 < 1)
  have hb := h (unitVector 1) (unitVector 1) hu hu
  norm_num [bad, realize] at hb

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨⟨1, unitVector 1⟩, 0, unitVector 1, ?_⟩
  change dot (unitVector 1) 0 ≠ dot (unitVector 1) (unitVector 1)
  rw [dot_unitVector_diag (by decide)]
  simp [dot]

def family : Registration arena (type_of% (@dot_abs_le_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dot_abs_le_one, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@dot_abs_le_one) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.dot_abs_le_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.DotCap.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DotCap

namespace Bound

universe u

private def actual := byDimension kllBound
private def bad := byDimension (fun _ => -1)
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {I : Type u} [Fintype I] {d : ℕ} (_hd : 2 ≤ d)
    (u : I → Fin d → ℝ) (ν : I → ℝ) (_hν : ∀ i, 0 ≤ ν i)
    (_hu : ∀ i, dot (u i) (u i) = 1)
    (_h0 : (∑ i, ν i)^2 ≤ (d : ℝ))
    (_h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1),
    (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) ≤ R.readout () () d
private abbrev arena : Arena := ⟨dimSig, law.{u}⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  have hu := dot_unitVector_diag (by decide : 0 < 2)
  have hh := h (I := ULift.{u} Unit) (d := 2) (by decide)
    (fun _ => unitVector 2) (fun _ => 1) (by simp) (by simp [hu])
    (by simp) (by simp [hu])
  norm_num [bad, byDimension, realize, dot_unitVector_diag (by decide : 0 < 2)] at hh

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence bound_varies

def family : Registration arena.{u} (type_of% (@spherical_bound.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_bound.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@spherical_bound.{u}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.spherical_bound.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.Bound.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bound

namespace Slack

universe u

private def actual := byDimension kllBound
private def bad := byDimension (fun _ => -1)
private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {I : Type u} [Fintype I] {d : ℕ} (_hd : 2 ≤ d)
    (u : I → Fin d → ℝ) (ν : I → ℝ) (_hν : ∀ i, 0 ≤ ν i)
    (_hu : ∀ i, dot (u i) (u i) = 1)
    (_h0 : (∑ i, ν i)^2 ≤ (d : ℝ))
    (_h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1),

    kllA d * ((d : ℝ) - (∑ i, ν i)^2) +
      kllB d * (1 - ∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) +
      (∑ i, ∑ j, ν i * ν j * kllQ d |dot (u i) (u j)|) ≤
    R.readout () () d - ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|
private abbrev arena : Arena := ⟨dimSig, law.{u}⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  have hu := dot_unitVector_diag (by decide : 0 < 2)
  have hh := h (I := ULift.{u} Unit) (d := 2) (by decide)
    (fun _ => unitVector 2) (fun _ => 1) (by simp) (by simp [hu])
    (by simp) (by simp [hu])
  have hn := dim_two_slack_nonneg
  dsimp [bad, byDimension, realize] at hh
  simp only [dot_unitVector_diag (by decide : 0 < 2), abs_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_unit, one_smul] at hh hn
  linarith

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence bound_varies

def family : Registration arena.{u} (type_of% (@spherical_slack.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_slack.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@spherical_slack.{u}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.spherical_slack.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.Slack.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Slack

namespace Directional

universe u

private def actual := byDimension (fun d => H4 d 1)
private def bad := byDimension (fun _ => -1)

private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {I : Type u} [Fintype I] {d : ℕ}
    (u : I → Fin d → ℝ) (ν : I → ℝ) (_hu : ∀ i, dot (u i) (u i) = 1)
    (v : Fin d → ℝ) (_hv : dot v v = 1),
    (∑ i, ν i * H4 d (dot (u i) v))^2 ≤
      R.readout () () d * ∑ i, ∑ j, ν i * ν j * H4 d (dot (u i) (u j))

private abbrev arena : Arena := ⟨dimSig, law.{u}⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  have hv := dot_unitVector_diag (by decide : 0 < 2)
  have hh := h (I := ULift.{u} Unit) (d := 2)
    (fun _ => unitVector 2) (fun _ => 1) (fun _ => hv) (unitVector 2) hv
  norm_num [bad, byDimension, realize, hv, H4] at hh

private theorem dependence : ObservationalDependence dimSig actual := by
  apply byDimension_dependence (d := 2) (e := 3)
  norm_num [H4]

def family : Registration arena.{u} (type_of% (@harmonic_directional_cauchy.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@harmonic_directional_cauchy.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@harmonic_directional_cauchy.{u}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.harmonic_directional_cauchy.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.Directional.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Directional

namespace HarmonicSlack

universe u

private def actual := byDimension kllBound
private def bad := byDimension (fun _ => -1)

private abbrev law (R : Realization dimSig) : Prop :=
  ∀ {I : Type u} [Fintype I] {d : ℕ} (u : I → Fin d → ℝ) (ν : I → ℝ),
    kllA d * ((d : ℝ) - (∑ i, ν i)^2) +
      kllB d * (1 - ∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) +
      (∑ i, ∑ j, ν i * ν j * kllQ d |dot (u i) (u j)|) +
      kllC d * (∑ i, ∑ j, ν i * ν j * H4 d (dot (u i) (u j))) =
    R.readout () () d - ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|

private abbrev arena : Arena := ⟨dimSig, law.{u}⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  have hh := h (I := ULift.{u} Unit) (d := 2) (fun _ => unitVector 2) (fun _ => 0)
  simp [bad, byDimension, realize] at hh
  have he := kll_A_B 2
  rw [bound_dim_two] at he
  norm_num at he
  linarith

private theorem dependence : ObservationalDependence dimSig actual :=
  byDimension_dependence bound_varies

def family : Registration arena.{u} (type_of% (@spherical_slack_with_harmonic.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_slack_with_harmonic.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@spherical_slack_with_harmonic.{u}) (Realization dimSig) Unit Unit where
  unitName := `KLLChordalGap.spherical_slack_with_harmonic.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical.HarmonicSlack.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn",
        "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HarmonicSlack

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
