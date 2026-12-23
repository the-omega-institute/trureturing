import D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open _root_.D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev certificateArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (bilateralAxes left right).card ≤ D → (feasibleVectors left right D).Nonempty →
    let k := (bilateralAxes left right).card
    let M := denominatorBound (k + 1)
    let q := 2 * M
    let K := 3 * k * M + 1
    ∃ N : ℕ → ℕ,
      (∀ w, 0 < w → AttainableBy left right w (R.readout () () D) (N w) ∧
        ∀ m, AttainableBy left right w D m → N w ≤ m) ∧
      let c := N (K+q)-N K
      let H := detrend N q c
      let T := tailWord H K q
      let p := leastShift T K q
      0 < p ∧ p ∣ q ∧
        (∀ r, p ∣ r → q ∣ c*r) ∧
        ∀ r B a, 0 < r → 0 < B →
          ((∀ n ≥ B, N (n+r) = N n+a) ↔ p ∣ r ∧ onset H T K ≤ B ∧ q*a = c*r)

private theorem certificate_rejected : ¬ certificateArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hk : (bilateralAxes L L).card = 0 := by decide
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ,σ,Nat.zero_le _,rfl⟩
  obtain ⟨N,hN,_⟩ := h L L 0 (by rw [hk]) hne
  have hbad : AttainableBy L L 1 1 (N 1) := (hN 1 Nat.one_pos).1
  obtain ⟨_,_,⟨_,s,_,hs⟩,_⟩ := hbad
  simp [coarseDist, Finset.univ_eq_empty] at hs

def certificateFamily : Registration certificateArena (type_of% @optimal_fill_shift_certificate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_fill_shift_certificate,one,certificate_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ certificate_rejected
  dependence := depends

def certificateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_fill_shift_certificate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate.optimal_fill_shift_certificate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate.certificateFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev affineArena : Arena where
  signature := signature
  Law R := ∀ (F : ℕ → ℕ) {K q c : ℕ}, 0 < q → (∀ n ≥ K, F (n+q) = F n+c) →
    let H := detrend F q c
    let T := tailWord H K q
    let p := leastShift T K q
    0 < p ∧ p ∣ q ∧
      (∀ r, p ∣ r → q ∣ c*r) ∧
      ∀ r B a, 0 < r → 0 < B →
        ((∀ n ≥ B, F (n+r) = F n+a) ↔ p ∣ r ∧ onset H T K ≤ B ∧ q*a = R.readout () () c*r)

private theorem affine_rejected : ¬ affineArena.Law one := by
  intro h
  have he := h (fun _ => 0) (K := 1) (q := 1) (c := 0) Nat.one_pos (fun _ _ => rfl)
  have hgain := ((he.2.2.2 1 1 0 Nat.one_pos Nat.one_pos).mp fun _ _ => rfl).2.2
  norm_num [one, realize] at hgain

def affineFamily : Registration affineArena (type_of% @affine_shift_certificate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_shift_certificate, one, affine_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ affine_rejected
  dependence := depends

def affineRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_shift_certificate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate.affine_shift_certificate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate.affineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨affineArena⟩
  objectArena := .source ⟨affineArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source affineArena ⟨affineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate
