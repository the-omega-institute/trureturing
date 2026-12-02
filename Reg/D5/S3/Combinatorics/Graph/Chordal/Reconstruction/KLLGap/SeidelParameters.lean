import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for the parameters and margins in the Seidel band estimates. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open KLLChordalGap LeanInformationAudit Finset

noncomputable section

private abbrev natural := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private abbrev casesAtDimension := signature ℕ (fun _ => Bool) (fun _ => ℝ)

private def readNatural (f : ℕ → ℕ) : Realization natural :=
  realize natural (fun _ _ d => f d) (fun e => nomatch e)

private def readCases (f : ℕ → Bool → ℝ) : Realization casesAtDimension :=
  realize casesAtDimension (fun _ d b => f d b) (fun e => nomatch e)

private theorem naturalDepends {f : ℕ → ℕ} {m n : ℕ} (h : f m ≠ f n) :
    ObservationalDependence natural (readNatural f) := by
  intro _
  exact ⟨(), m, n, h⟩

private theorem caseDepends {f : ℕ → Bool → ℝ} {d : ℕ} (h : f d false ≠ f d true) :
    ObservationalDependence casesAtDimension (readCases f) := by
  intro _
  exact ⟨d, false, true, h⟩

private theorem width_changes : seidelWidth 79 false ≠ seidelWidth 79 true := by
  unfold seidelWidth
  have hs : Real.sqrt (↑(79:ℕ) + 2) = 9 := by norm_num
  norm_num [hs, seidelN, seidelL, seidelRootCeil]

private theorem gap_changes : seidelGap 79 false ≠ seidelGap 79 true := by
  have hw : seidelWidth 79 false ≠ seidelWidth 79 true := width_changes
  have hp : seidelWidth 79 false ^ 2 ≠ seidelWidth 79 true ^ 2 := by
    intro he
    apply hw
    have h1 := seidelWidth_pos 79 false
    have h2 := seidelWidth_pos 79 true
    exact (pow_left_inj₀ h1.le h2.le (by decide : (2:ℕ) ≠ 0)).mp he
  unfold seidelGap
  simp only [show ¬ (79:ℕ) < 64 by decide, ite_false]
  have hC := (kllC_pos 79).ne'
  have hL : (1:ℝ)/(5*((seidelL 79:ℝ)+2)) ≠ 0 := by positivity
  intro he
  exact hp (mul_left_cancel₀ hC (mul_right_cancel₀ hL he))

namespace RootCeil

private abbrev actual := readNatural seidelRootCeil
private abbrev bad := readNatural (fun _ => 0)
private abbrev law (R : Realization natural) : Prop :=
  ∀ n : ℕ, n ≤ (R.readout () () n)^2
private abbrev arena : Arena := ⟨natural, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h 1
  norm_num [bad, readNatural, realize] at hf

private theorem dependence : ObservationalDependence natural actual :=
  naturalDepends (m := 1) (n := 5) (by
    intro he
    have h := seidelRootCeil_sq_ge 5
    rw [← he] at h
    norm_num [seidelRootCeil] at h)

def family : Registration arena (type_of% (@seidelRootCeil_sq_ge)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelRootCeil_sq_ge, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelRootCeil_sq_ge) (Realization natural) Unit Unit where
  unitName := `KLLChordalGap.seidelRootCeil_sq_ge.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.RootCeil.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natural actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RootCeil

namespace CliqueSize

private abbrev actual := readNatural seidelN
private abbrev bad := readNatural (fun _ => 0)
private abbrev law (R : Realization natural) : Prop :=
  ∀ d : ℕ, 2*d+1 ≤ R.readout () () d
private abbrev arena : Arena := ⟨natural, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h 0
  norm_num [bad, readNatural, realize] at hf

private theorem dependence : ObservationalDependence natural actual :=
  naturalDepends (m := 1) (n := 5) (by decide)

def family : Registration arena (type_of% (@seidelN_ge)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelN_ge, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelN_ge) (Realization natural) Unit Unit where
  unitName := `KLLChordalGap.seidelN_ge.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.CliqueSize.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natural actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CliqueSize

namespace LogBounds

private abbrev actual := readNatural seidelL
private abbrev bad := readNatural (fun _ => 100)
private abbrev law (R : Realization natural) : Prop :=
  ∀ {d : ℕ}, 64 ≤ d → 4*(R.readout () () d+2) ≤ d+1 ∧ (seidelL d+2)^2 ≤ 2*d
private abbrev arena : Arena := ⟨natural, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := (h (d := 64) (by decide)).1
  norm_num [bad, readNatural, realize] at hf

private theorem dependence : ObservationalDependence natural actual :=
  naturalDepends (m := 1) (n := 5) (by decide)

def family : Registration arena (type_of% (@seidel_large_log_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidel_large_log_bounds, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidel_large_log_bounds) (Realization natural) Unit Unit where
  unitName := `KLLChordalGap.seidel_large_log_bounds.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.LogBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natural actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LogBounds

namespace SizeBounds

private abbrev actual := readNatural seidelN
private abbrev bad := readNatural (fun _ => 5000)
private abbrev law (R : Realization natural) : Prop :=
  ∀ {d : ℕ}, 64 ≤ d → R.readout () () d ≤ d^2 ∧ seidelN d ≤ 2*(seidelL d+2)*d ∧
    seidelL d+2 ≤ seidelRootCeil (seidelN d)
private abbrev arena : Arena := ⟨natural, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := (h (d := 64) (by decide)).1
  norm_num [bad, readNatural, realize] at hf

private theorem dependence : ObservationalDependence natural actual :=
  naturalDepends (m := 1) (n := 5) (by decide)

def family : Registration arena (type_of% (@seidel_large_dimension_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidel_large_dimension_bounds, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidel_large_dimension_bounds) (Realization natural) Unit Unit where
  unitName := `KLLChordalGap.seidel_large_dimension_bounds.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.SizeBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natural actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SizeBounds

namespace WidthPos

private abbrev actual := readCases seidelWidth
private abbrev bad := readCases (fun _ _ => -1)
private abbrev law (R : Realization casesAtDimension) : Prop :=
  ∀ d : ℕ, ∀ b : Bool, 0 < R.readout () d b
private abbrev arena : Arena := ⟨casesAtDimension, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h 4 false
  norm_num [bad, readCases, realize] at hf

private theorem dependence : ObservationalDependence casesAtDimension actual :=
  caseDepends width_changes

def family : Registration arena (type_of% (@seidelWidth_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelWidth_pos, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelWidth_pos) (Realization casesAtDimension) Unit Unit where
  unitName := `KLLChordalGap.seidelWidth_pos.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.WidthPos.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize casesAtDimension actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WidthPos

namespace WidthSqrt

private abbrev actual := readCases seidelWidth
private abbrev bad := readCases (fun _ _ => 2)
private abbrev law (R : Realization casesAtDimension) : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ b : Bool, R.readout () d b ≤ kllS d
private abbrev arena : Arena := ⟨casesAtDimension, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h (d := 4) (by decide) false
  change (2:ℝ) ≤ kllS 4 at hf
  have hh : kllS 4 ≤ 1 := by
    unfold kllS
    exact inv_le_one_of_one_le₀ (by norm_num)
  linarith

private theorem dependence : ObservationalDependence casesAtDimension actual :=
  caseDepends width_changes

def family : Registration arena (type_of% (@seidelWidth_le_inv_sqrt)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelWidth_le_inv_sqrt, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelWidth_le_inv_sqrt) (Realization casesAtDimension) Unit Unit where
  unitName := `KLLChordalGap.seidelWidth_le_inv_sqrt.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.WidthSqrt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize casesAtDimension actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WidthSqrt

namespace WidthCap

private abbrev actual := readCases seidelWidth
private abbrev bad := readCases (fun _ _ => 2)
private abbrev law (R : Realization casesAtDimension) : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ b : Bool, R.readout () d b < 1 - kllS d
private abbrev arena : Arena := ⟨casesAtDimension, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h (d := 4) (by decide) false
  change (2:ℝ) < 1 - kllS 4 at hf
  linarith only [hf, kllS_pos 4]

private theorem dependence : ObservationalDependence casesAtDimension actual :=
  caseDepends width_changes

def family : Registration arena (type_of% (@seidelWidth_lt_one_sub)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelWidth_lt_one_sub, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelWidth_lt_one_sub) (Realization casesAtDimension) Unit Unit where
  unitName := `KLLChordalGap.seidelWidth_lt_one_sub.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.WidthCap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize casesAtDimension actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WidthCap

namespace LargeRate

private abbrev actual := readCases seidelGap
private abbrev bad := readCases (fun _ _ => -1)
private abbrev law (R : Realization casesAtDimension) : Prop :=
  ∀ {d : ℕ}, 64 ≤ d → ∀ b : Bool,
    let q := Real.sqrt ((d:ℝ)+2)
    let L := (seidelL d:ℝ)+2
    1/(3200000*q^(if b then 3 else 5 : ℕ)*L^2) ≤ R.readout () d b
private abbrev arena : Arena := ⟨casesAtDimension, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h (d := 64) (by decide) false
  dsimp [bad, readCases, realize] at hf
  have hn : 0 ≤ 1/(3200000*(Real.sqrt ((64:ℝ)+2))^5*((seidelL 64:ℝ)+2)^2) :=
    by positivity
  linarith only [hf, hn]

private theorem dependence : ObservationalDependence casesAtDimension actual :=
  caseDepends gap_changes

def family : Registration arena (type_of% (@seidelGap_large_rate)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelGap_large_rate, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelGap_large_rate) (Realization casesAtDimension) Unit Unit where
  unitName := `KLLChordalGap.seidelGap_large_rate.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.LargeRate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize casesAtDimension actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LargeRate

namespace UniformRate

private abbrev actual := readCases seidelGap
private abbrev bad := readCases (fun _ _ => -1)
private abbrev law (R : Realization casesAtDimension) : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ b : Bool,
    1 / ((2:ℝ)^100 * (Real.sqrt ((d:ℝ)+2))^7) ≤ R.readout () d b
private abbrev arena : Arena := ⟨casesAtDimension, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h (d := 4) (by decide) false
  dsimp [bad, readCases, realize] at hf
  linarith only [hf, show 0 ≤ 1/((2:ℝ)^100*(Real.sqrt ((4:ℝ)+2))^7) by positivity]

private theorem dependence : ObservationalDependence casesAtDimension actual :=
  caseDepends gap_changes

def family : Registration arena (type_of% (@seidelGap_uniform_rate)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelGap_uniform_rate, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelGap_uniform_rate) (Realization casesAtDimension) Unit Unit where
  unitName := `KLLChordalGap.seidelGap_uniform_rate.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.UniformRate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize casesAtDimension actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniformRate

namespace GapPositive

private abbrev actual := readCases seidelGap
private abbrev bad := readCases (fun _ _ => -1)
private abbrev law (R : Realization casesAtDimension) : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ b : Bool, 0 < R.readout () d b
private abbrev arena : Arena := ⟨casesAtDimension, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hf := h (d := 4) (by decide) false
  norm_num [bad, readCases, realize] at hf

private theorem dependence : ObservationalDependence casesAtDimension actual :=
  caseDepends gap_changes

def family : Registration arena (type_of% (@seidelGap_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidelGap_pos, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidelGap_pos) (Realization casesAtDimension) Unit Unit where
  unitName := `KLLChordalGap.seidelGap_pos.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.GapPositive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize casesAtDimension actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GapPositive

namespace Spectrum

private abbrev actual := readCases seidelWidth
private abbrev bad := readCases (fun _ _ => 1)

private abbrev law (R : Realization casesAtDimension) : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ b : Bool,
    ∀ (ell : Fin (seidelN d) → ℝ) (near : Finset (Fin (seidelN d))),
    near.card = seidelN d-d →
    (∀ i, |ell i| ≤ (seidelN d : ℝ)-1) →
    ((∑ i ∈ near, (ell i + Real.sqrt ((d : ℝ)+2))^2) ≤
      ((d : ℝ)+2)*(seidelN d : ℝ)*((seidelN d : ℝ)-1)*(R.readout () d b)^2) →
    (b = false →
      (univ.filter fun i => ell i = -Real.sqrt ((d : ℝ)+2)).card =
        (univ.filter fun i => ell i = Real.sqrt ((d : ℝ)+2)).card ∧
      1 ≤ ∏ i ∈ univ.filter (fun i => ell i ^ 2 - (Real.sqrt ((d : ℝ)+2))^2 ≠ 0),
        |ell i ^ 2 - (Real.sqrt ((d : ℝ)+2))^2|) →
    (b = true →
      (univ.filter fun i => ell i = -Real.sqrt ((d : ℝ)+2)).card ≤ 1 ∧
      1 ≤ ∏ i ∈ univ.filter (fun i => ell i + Real.sqrt ((d : ℝ)+2) ≠ 0),
        |ell i + Real.sqrt ((d : ℝ)+2)|) → False

private abbrev arena : Arena := ⟨casesAtDimension, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  have hn : seidelN 4 = 9 := by decide
  let near : Finset (Fin (seidelN 4)) := univ.filter (fun i => i.val < 5)
  have hnear : near.card = seidelN 4-4 := by decide
  have hrow (i : Fin (seidelN 4)) : |(0 : ℝ)| ≤ (seidelN 4 : ℝ)-1 := by
    norm_num [hn]
  have hq : Real.sqrt ((↑(4:ℕ):ℝ)+2) ^ 2 = 6 := by norm_num
  have henergy : (∑ _i ∈ near, ((0:ℝ) + Real.sqrt ((↑(4:ℕ):ℝ)+2))^2) ≤
      ((↑(4:ℕ):ℝ)+2)*(seidelN 4 : ℝ)*((seidelN 4 : ℝ)-1)*(1:ℝ)^2 := by
    norm_num [hq, hnear, hn]
  have hnonsq (_hb : false = false) :
      (univ.filter fun _i : Fin (seidelN 4) => (0:ℝ) = -Real.sqrt ((↑(4:ℕ):ℝ)+2)).card =
        (univ.filter fun _i : Fin (seidelN 4) => (0:ℝ) = Real.sqrt ((↑(4:ℕ):ℝ)+2)).card ∧
      1 ≤ ∏ _i ∈ univ.filter (fun _i : Fin (seidelN 4) =>
        (0:ℝ)^2 - (Real.sqrt ((↑(4:ℕ):ℝ)+2))^2 ≠ 0),
        |(0:ℝ)^2 - (Real.sqrt ((↑(4:ℕ):ℝ)+2))^2| := by
    constructor
    · have hqne : Real.sqrt ((4:ℝ)+2) ≠ 0 := ne_of_gt (by positivity)
      have hqn : (0:ℝ) ≠ Real.sqrt ((4:ℝ)+2) := hqne.symm
      have hqneg : (0:ℝ) ≠ -Real.sqrt ((4:ℝ)+2) := (neg_ne_zero.mpr hqne).symm
      simp only [Nat.cast_ofNat, hqneg, hqn, filter_false]
    · norm_num [hq, hn]
  exact h (d := 4) (by decide) false (fun _ => 0) near hnear hrow henergy hnonsq (by simp)

private theorem dependence : ObservationalDependence casesAtDimension actual :=
  caseDepends width_changes

def family : Registration arena (type_of% (@seidel_spectrum_contradiction)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seidel_spectrum_contradiction, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@seidel_spectrum_contradiction) (Realization casesAtDimension) Unit Unit where
  unitName := `KLLChordalGap.seidel_spectrum_contradiction.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters.Spectrum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize casesAtDimension actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain",
        "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Spectrum

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters
