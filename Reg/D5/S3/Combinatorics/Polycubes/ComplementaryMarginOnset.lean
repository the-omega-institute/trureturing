import D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Readout of the margin parameter in the certified first width. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def four : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev certificateArena : Arena where
  signature := signature
  Law T := ∀ {m : ℕ}, 0 < m →
    let L : Fin (m+1) → ℕ := fun _ => 1
    let U : Fin (m+1) → ℕ := Fin.cons (m+1) (fun _ => 2)
    let D := 2*m+1
    let k := m+1
    let A := signFamily L U D
    let p := if Odd m then 1 else 2
    ∃ hA : A.Nonempty, ∃ N : ℕ → ℕ,
      (∀ w, 0 < w → AttainableBy L U w D (N w) ∧
        ∀ n, AttainableBy L U w D n → N w ≤ n) ∧
      (∀ r : ℕ, gridLevel A hA r =
        if Even r then 0 else -max ((m : ℤ)-r) (1-(m : ℤ)%2)) ∧
      (∀ r : ℕ, 2*(N (r+1) : ℤ) =
        2*(r+1)*D-(k : ℤ)*r+(if Even r then 0 else -max ((m : ℤ)-r) (1-(m : ℤ)%2))) ∧
      ∀ s B a, 0 < s → 0 < B →
        ((∀ b ≥ B, N (b+s) = N b+a) ↔
          p ∣ s ∧ (let n := T.readout () () m; n-(1-n%2)) ≤ B ∧ 2*a = (2*D-k)*s)

private theorem certificate_rejected : ¬ certificateArena.Law four := by
  intro h
  obtain ⟨_, N, hN, _, _, hClass⟩ := h (m := 1) Nat.one_pos
  obtain ⟨_, F, hF, _, _, hTrue⟩ := explicit_family_profile (m := 1) Nat.one_pos
  have hEq (w : ℕ) (hw : 0 < w) : N w = F w :=
    le_antisymm ((hN w hw).2 _ (hF w hw).1) ((hF w hw).2 _ (hN w hw).1)
  have hRec := (hTrue 1 1 2 Nat.one_pos Nat.one_pos).2 ⟨by decide, by decide, by decide⟩
  have hVar (b : ℕ) (hb : 1 ≤ b) : N (b+1) = N b+2 := by
    rw [hEq _ (by omega), hEq _ hb]
    exact hRec b hb
  have hbad := ((hClass 1 1 2 Nat.one_pos Nat.one_pos).1 hVar).2.1
  change 3 ≤ 1 at hbad
  exact (by decide : ¬ (3 : ℕ) ≤ 1) hbad

def certificateFamily : Registration certificateArena (type_of% @explicit_family_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@explicit_family_profile,four,certificate_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ certificate_rejected
  dependence := depends

def certificateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@explicit_family_profile) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset.explicit_family_profile "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset.certificateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨certificateArena⟩
  objectArena := .source ⟨certificateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source certificateArena ⟨certificateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "body", "body", "body", "body",
        "body", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
