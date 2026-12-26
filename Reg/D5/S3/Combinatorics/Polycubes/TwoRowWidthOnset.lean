import D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset
import D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The pointwise width-shift criterion observes the earliest tick at the shifted width. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
open _root_.D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature (ℕ → ℕ)
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ F n => F n) (fun e => nomatch e)

private def incremented : Realization signature :=
  realize signature (fun _ F n => F n + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reader := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R) (_hA : (signFamily L R D).Nonempty)
    (_hD : (bilateralAxes L R).card ≤ D)
    (S T : Finset (Fin k)) (_ha : 0 < (S \ T).card)
    (_hsize : (S \ T).card ≤ (T \ S).card)
    (_hsub : ({S,T} : Finset (Finset (Fin k))) ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (_hcover : ∀ U ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ V ∈ ({S,T} : Finset (Finset (Fin k))), V ⊆ U)
    (F : ℕ → ℕ) (_hF : ∀ w > 0, AttainableBy L R w D (F w) ∧
      ∀ n, AttainableBy L R w D n → F w ≤ n)
    (q r : ℕ) (_hq₀ : 0 < q) (_hq : Even q),
    let a := ((S \ T).card : ℤ)
    let b := ((T \ S).card : ℤ)
    let c := ((S ∩ T).card : ℤ)
    let ε := ((r%2 : ℕ) : ℤ)
    let g := ((q/2 : ℕ) : ℤ) * (2*(D : ℤ) - (bilateralAxes L R).card + c)
    (reader.readout () F (r + 1 + q) : ℤ) = F (r+1) + g ↔ b*ε - a*r ≤ (a+b)%2 * ε

private def L : Fin 4 → ℕ := fun _ => 1
private def R : Fin 4 → ℕ := Fin.cons 4 (fun _ : Fin 3 => 2)
private def numbering : Fin 4 ≃ Axis L R where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
private def S : Finset (Fin 4) := {0}
private def T : Finset (Fin 4) := {1, 2, 3}

private theorem rejects_increment : ¬ arena.Law incremented := by
  intro h
  obtain ⟨hA, F, hF, _⟩ := explicit_family_profile (m := 3) (by decide)
  have bad := h L R 7 numbering hA (by decide) S T (by decide) (by decide)
    (by decide) (by decide) F hF 2 0 (by decide) (by decide)
  have good := two_cover_even_shift_iff L R 7 numbering hA (by decide) S T
    (by decide) (by decide) (by decide) (by decide) F hF 2 0 (by decide) (by decide)
  have ob := bad.mpr (by norm_num)
  have og := good.mpr (by norm_num)
  change ((F 3 + 1 : ℕ) : ℤ) = F 1 +
    ((2/2 : ℕ) : ℤ) * (2*(7 : ℤ) - (bilateralAxes L R).card + (S ∩ T).card) at ob
  change (F 3 : ℤ) = F 1 +
    ((2/2 : ℕ) : ℤ) * (2*(7 : ℤ) - (bilateralAxes L R).card + (S ∩ T).card) at og
  omega

def family : Registration arena (type_of% @two_cover_even_shift_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_cover_even_shift_iff, incremented, rejects_increment⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_increment
  dependence := fun _ => ⟨id, 0, 1, by simp [actual, signature, realize]⟩


def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_cover_even_shift_iff) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset.two_cover_even_shift_iff "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ F n => F n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset
    definition := none
    coordinates := #[14]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn",
        "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def growingTick : Realization signature :=
  realize signature (fun _ F n => F n + n) (fun e => nomatch e)

private abbrev onsetArena : Arena where
  signature := signature
  Law reader := ∀  {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R)
    (S T : Finset (Fin k)) (_ha : 0 < (S \ T).card)
    (_hsize : (S \ T).card ≤ (T \ S).card)
    (_hsub : ({S,T} : Finset (Finset (Fin k))) ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (_hcover : ∀ U ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ V ∈ ({S,T} : Finset (Finset (Fin k))), V ⊆ U)
    (F : ℕ → ℕ) (_hF : ∀ w > 0, AttainableBy L R w D (F w) ∧
      ∀ n, AttainableBy L R w D n → F w ≤ n)
    (q K : ℕ) (_hq₀ : 0 < q) (_hq : Even q) (_hK : 0 < K),
    let m := (T \ S).card
    (∃ g : ℤ, ∀ w ≥ K, (reader.readout () F (w + q) : ℤ) = F w + g) ↔ m - (m + 1) % 2 ≤ K

private theorem rejects_growing_tick : ¬ onsetArena.Law growingTick := by
  intro h
  obtain ⟨_, F, hF, _⟩ := explicit_family_profile (m := 3) (by decide)
  have varied := h L R 7 numbering S T (by decide) (by decide) (by decide) (by decide)
    F hF 2 3 (by decide) (by decide) (by decide)
  have preserved := two_row_exact_width_onset L R 7 numbering S T
    (by decide) (by decide) (by decide) (by decide) F hF 2 3 (by decide) (by decide) (by decide)
  obtain ⟨g, hg⟩ := varied.mpr (by decide)
  obtain ⟨a, ha⟩ := preserved.mpr (by decide)
  have h3 := hg 3 (by decide)
  have h4 := hg 4 (by decide)
  have ha3 := ha 3 (by decide)
  have ha4 := ha 4 (by decide)
  change ((F 5 + 5 : ℕ) : ℤ) = F 3 + g at h3
  change ((F 6 + 6 : ℕ) : ℤ) = F 4 + g at h4
  norm_num at ha3 ha4
  omega

def onsetFamily : Registration onsetArena (type_of% @two_row_exact_width_onset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_row_exact_width_onset, growingTick, rejects_growing_tick⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_growing_tick
  dependence := fun _ => ⟨id, 0, 1, by simp [actual, signature, realize]⟩

def onsetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_row_exact_width_onset) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset.two_row_exact_width_onset "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset.onsetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨onsetArena⟩
  objectArena := .source ⟨onsetArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source onsetArena ⟨onsetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ F n => F n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset
    definition := none
    coordinates := #[12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "body", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end
end Reg.D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset
