import D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the four-run threshold classification. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality

open _root_.MannaMandalTuraThresholdIntegrality
open _root_.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Polynomial Matrix
open scoped Polynomial

private theorem integral_example : integral 1 3 1 1 := by
  apply (integral_iff_singleton (by decide) (by decide) (by decide)).mpr
  exact ⟨4, by decide⟩

namespace Cubic

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℤ[X])

def actual : Realization signature :=
  realize signature (fun _ p c => cubic p.1 p.2 c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1,1⟩, 1, 2, ?_⟩
  intro he
  have hc := congrArg (fun p : ℤ[X] => p.coeff 2) he
  change (cubic 1 1 1).coeff 2 = (cubic 1 1 2).coeff 2 at hc
  simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc
  norm_num at hc

abbrev spectrumArena : Arena where
  signature := signature
  Law R := ∀ {a b c t : ℕ}, 0 < a → 0 < b → 0 < c → 0 < t →
    (graph a b c t).Connected ∧
      (!![((a : ℤ)-1),0,c; 0,0,c; a,b,((c : ℤ)-1)] :
        Matrix (Fin 3) (Fin 3) ℤ).charpoly = R.readout () ⟨a,b⟩ c ∧
      (eccentricityMatrix false (graph a b c t)).charpoly =
        scaledCubic a b c * (X - C ((t : ℝ)-1)) *
          ((X + C 2)^(a-1) * X^(b-1) * (X + C 2)^(c-1) * (X + C 1)^(t-1))

private theorem spectrum_rejected : ¬ spectrumArena.Law rejected := by
  intro h
  have he := (h (a := 1) (b := 1) (c := 1) (t := 1) (by decide) (by decide) (by decide) (by decide)).2.1
  exact (Matrix.charpoly_monic _).ne_zero he

def spectrumSource : Registration spectrumArena (type_of% @spectrum_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectrum_factor, rejected, spectrum_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity spectrumArena.Law actual rejected
    spectrum_rejected
  dependence := dependence

def spectrumRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@spectrum_factor) (Realization signature) Unit Unit := {
  unitName := `MannaMandalTuraThresholdIntegrality.spectrum_factor.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality.Cubic.spectrumSource
  realizationSource := none
  generated := false
  arena := .source ⟨spectrumArena⟩
  objectArena := .source ⟨spectrumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spectrumArena ⟨spectrumSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => cubic p.1 p.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev splitArena : Arena where
  signature := signature
  Law R := ∀ {a b c t : ℕ}, 0 < a → 0 < b → 0 < c → 0 < t →
    (integral a b c t ↔ ∃ r s u : ℤ,
      R.readout () ⟨a,b⟩ c = (X-C r)*(X-C s)*(X-C u))

private theorem split_rejected : ¬ splitArena.Law rejected := by
  intro h
  obtain ⟨r,s,u,he⟩ := (h (a := 1) (b := 3) (c := 1) (t := 1) (by decide) (by decide) (by decide) (by decide)).mp
    integral_example
  exact (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero r) (X_sub_C_ne_zero s))
    (X_sub_C_ne_zero u)) he.symm

def splitSource : Registration splitArena (type_of% @integral_iff_cubic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_iff_cubic, rejected, split_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity splitArena.Law actual rejected
    split_rejected
  dependence := dependence

def splitRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@integral_iff_cubic) (Realization signature) Unit Unit := {
  unitName := `MannaMandalTuraThresholdIntegrality.integral_iff_cubic.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality.Cubic.splitSource
  realizationSource := none
  generated := false
  arena := .source ⟨splitArena⟩
  objectArena := .source ⟨splitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source splitArena ⟨splitSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => cubic p.1 p.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg","arg","body",
        "arg","body","arg","body","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Cubic

namespace Coefficients

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ p c => ((p.1 : ℤ)-1)*((c : ℤ)-1)-(c : ℤ)*p.1-c*p.2)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b c t : ℕ}, 0 < a → 0 < b → 0 < c → 0 < t →
    (integral a b c t ↔ ∃ r s u : ℤ,
      r+s+u = (a : ℤ)+c-2 ∧
      r*s+r*u+s*u = R.readout () ⟨a,b⟩ c ∧
      r*s*u = -(b : ℤ)*c*((a : ℤ)-1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨r,s,u,hs,hp,hz⟩ := (h (a := 1) (b := 3) (c := 1) (t := 1) (by decide) (by decide) (by decide) (by decide)).mp
    integral_example
  change r*s+r*u+s*u = 1 at hp
  norm_num at hs hz
  rcases hz with (hr | hs') | hu
  · subst r
    simp at hs hp
    have hu : u = -s := by omega
    rw [hu] at hp
    nlinarith [sq_nonneg s]
  · subst s
    simp at hs hp
    have hu : u = -r := by omega
    rw [hu] at hp
    nlinarith [sq_nonneg r]
  · subst u
    simp at hs hp
    have hs' : s = -r := by omega
    rw [hs'] at hp
    nlinarith [sq_nonneg r]

private theorem dependence : ObservationalDependence signature actual := by
  intro r
  refine ⟨⟨1,1⟩, 1, 2, ?_⟩
  change (-2 : ℤ) ≠ -4
  decide

def source : Registration arena (type_of% @integral_iff_diophantine) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_iff_diophantine, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@integral_iff_diophantine) (Realization signature) Unit Unit := {
  unitName := `MannaMandalTuraThresholdIntegrality.integral_iff_diophantine.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality.Coefficients.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p c => ((p.1 : ℤ)-1)*((c : ℤ)-1)-(c : ℤ)*p.1-c*p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg","arg","body",
        "arg","body","arg","body","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Coefficients

namespace Singleton

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ q => q^2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {b c t : ℕ}, 0 < b → 0 < c → 0 < t →
    (integral 1 b c t ↔ ∃ q : ℤ, R.readout () () q = ((c : ℤ)-1)^2+4*c*(1+(b : ℤ)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨q,hq⟩ := (h (b := 3) (c := 1) (t := 1) (by decide) (by decide) (by decide)).mp integral_example
  change (0 : ℤ) = ((1 : ℤ)-1)^2+4*1*(1+3) at hq
  norm_num at hq

def source : Registration arena (type_of% @integral_iff_singleton) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_iff_singleton, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := by
    intro r
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℤ)^2 ≠ (1 : ℤ)^2
    norm_num

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@integral_iff_singleton) (Realization signature) Unit Unit := {
  unitName := `MannaMandalTuraThresholdIntegrality.integral_iff_singleton.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality.Singleton.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => q^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","arg","body","fn","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Singleton

namespace Family

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ k => 2*k^2-1) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 1 ≤ k →
    let a := R.readout () () k
    let b := k^2*(4*k^2-1)
    0 < a ∧ 0 < b ∧ k ≤ a ∧
      cubic a b 1 = (X-C (-(a : ℤ)-1))*(X-C ((a : ℤ)-k))*(X-C ((a : ℤ)+k)) ∧
      (∀ t : ℕ, 0 < t → integral a b 1 t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h 1 (by decide)).1
  exact (by decide : ¬ 0 < (0 : ℕ)) h0

def source : Registration arena (type_of% @infinite_family) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@infinite_family, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := by
    intro r
    refine ⟨(), 1, 2, ?_⟩
    change (1 : ℕ) ≠ 7
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@infinite_family) (Realization signature) Unit Unit := {
  unitName := `MannaMandalTuraThresholdIntegrality.infinite_family.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality.Family.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => 2*k^2-1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Family

end Reg.D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraThresholdIntegrality
