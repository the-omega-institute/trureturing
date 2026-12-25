import D5.S3.Combinatorics.Polycubes.MembershipParityFill
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readouts for the score and rounding laws. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.MembershipParityFill

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ v => v) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, signature, realize]⟩

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private def increase : Realization signature :=
  realize signature (fun _ _ v => v + 1) (fun e => nomatch e)

private abbrev castSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def castActual : Realization castSignature :=
  realize castSignature (fun _ _ v => (v : ℝ)) (fun e => nomatch e)

private theorem castDepends : ObservationalDependence castSignature castActual := by
  intro i
  exact ⟨(), 0, 1, by simp [castActual, castSignature, realize]⟩

private def negativeOne : Realization castSignature :=
  realize castSignature (fun _ _ _ => -1) (fun e => nomatch e)

private def margins : Fin 0 → ℕ := fun i => i.elim0

private def axes : Fin 0 ≃ Axis margins margins := Equiv.equivOfIsEmpty _ _

private theorem reachable : (signFamily margins margins 0).Nonempty := by
  apply signFamily_nonempty
  exact ⟨signVector margins margins (fun i => i.elim0), _, Nat.zero_le _, rfl⟩

private def cover : Finset (Finset (Fin 0)) := {∅}

private theorem cover_exact :
    (thresholdSigns (marginGap margins margins ∘ axes)
      (2 * (0 : ℤ) - baseCapacity margins margins)).image posSet = cover := by
  decide

private theorem cover_subset :
    cover ⊆ (thresholdSigns (marginGap margins margins ∘ axes)
      (2 * (0 : ℤ) - baseCapacity margins margins)).image posSet := by rw [cover_exact]

private theorem cover_all : ∀ S ∈ (thresholdSigns (marginGap margins margins ∘ axes)
    (2 * (0 : ℤ) - baseCapacity margins margins)).image posSet,
      ∃ U ∈ cover, U ⊆ S := by
  intro S _
  exact ⟨∅, by simp [cover], empty_subset _⟩

private theorem empty_groups : groups cover = ∅ := by simp [groups]

private theorem empty_grid_nonnegative : 0 ≤ gridLevel (signFamily margins margins 0) reachable 0 :=
  (compressed_rectangle_scores margins margins 0 0 axes reachable (by decide) cover 0
    cover_subset cover_all).mpr
      ⟨fun _ => 0, by simp [empty_groups]⟩

private abbrev compressionArena : Arena where
  signature := signature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (hS : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (v : ℤ),
    let signs := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := signs.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    (v ≤ gridLevel (signFamily L R D) hS r ↔
      ∃ y : Finset (Finset (Fin k)) → ℤ,
        (∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W ∧
          (y W-low M r W) % 2 = 0) ∧
        (∀ S ∈ M, T.readout () () v ≤ ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * y W))

private theorem compression_rejected : ¬ compressionArena.Law increase := by
  intro h
  obtain ⟨y, _, hrows⟩ := (h margins margins 0 0 axes reachable (by decide) cover 0
    cover_subset cover_all).mp empty_grid_nonnegative
  have hrow := hrows ∅ (by simp [cover])
  norm_num [increase, signature, realize, empty_groups] at hrow

def compressionFamily : Registration compressionArena (type_of% @compressed_rectangle_scores) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compressed_rectangle_scores, increase, compression_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ compression_rejected
  dependence := depends

def compressionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compressed_rectangle_scores) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.MembershipParityFill.compressed_rectangle_scores.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.MembershipParityFill.compressionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compressionArena⟩
  objectArena := .source ⟨compressionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compressionArena ⟨compressionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.MembershipParityFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "body", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev roundingArena : Arena where
  signature := castSignature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (hS : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D) (M : Finset (Finset (Fin k))),
    let signs := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := signs.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    ∃ x ∈ K, (∀ y ∈ K, y none ≤ x none) ∧
      (gridLevel (signFamily L R D) hS r : ℝ) ≤ x none ∧
      x none ≤ T.readout () () (gridLevel (signFamily L R D) hS r) +
        min (mixed M).card (if M.card = 3 then 1 else M.card - 1)

private theorem rounding_rejected : ¬ roundingArena.Law negativeOne := by
  intro h
  obtain ⟨x, _, _, hlo, hhi⟩ :=
    h margins margins 0 0 axes reachable (by decide) cover cover_subset cover_all
  have hm : mixed cover = ∅ := by simp [mixed, empty_groups]
  norm_num [negativeOne, castSignature, realize, hm] at hhi
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1)
    ((by exact_mod_cast empty_grid_nonnegative : 0 ≤ (gridLevel _ reachable 0 : ℝ)).trans
      (hlo.trans hhi))

def roundingFamily : Registration roundingArena (type_of% @rectangle_signed_group_rounding) where
  actual := castActual
  bridge := Iff.rfl
  variation := ⟨@rectangle_signed_group_rounding, negativeOne, rounding_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rounding_rejected
  dependence := castDepends

def roundingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_signed_group_rounding) (Realization castSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.MembershipParityFill.rectangle_signed_group_rounding.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.MembershipParityFill.roundingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨roundingArena⟩
  objectArena := .source ⟨roundingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source roundingArena ⟨roundingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize castSignature (fun _ _ v => (v : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.MembershipParityFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

private abbrev fixedSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def fixedActual : Realization fixedSignature :=
  realize fixedSignature (fun _ _ r => r) (fun e => nomatch e)

private def fixedZero : Realization fixedSignature :=
  realize fixedSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem fixedDepends : ObservationalDependence fixedSignature fixedActual := by
  intro i
  exact ⟨(), 0, 1, by simp [fixedActual, fixedSignature, realize]⟩

private abbrev fixedArena : Arena where
  signature := fixedSignature
  Law T := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (r : ℕ) (S : Finset ι) (_ : S ∈ M)
    (y : Finset (Finset ι) → ℤ)
    (_ : ∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W),
    (∑ W ∈ groups M, coefficient S W * y W) ≤
      (∑ W ∈ mixed M, coefficient S W * y W) +
        ∑ W ∈ groups M \ mixed M, coefficient S W * fixedValue M (T.readout () () r) W

private theorem fixedZeroFails : ¬ fixedArena.{u}.Law fixedZero := by
  intro h
  let S : Finset (ULift.{u} Unit) := {⟨()⟩}
  let M : Finset (Finset (ULift.{u} Unit)) := {S}
  have hg : groups M = {M} := by decide
  have hm : mixed M = ∅ := by decide
  have hy : ∀ W ∈ groups M, low M 2 W ≤ 2 ∧ 2 ≤ high M 2 W := by decide
  have he := h M 2 S (by simp [M]) (fun _ => 2) hy
  norm_num [fixedZero, fixedSignature, realize, hg, hm, fixedValue, high, coefficient, M] at he

def fixedFamily : Registration fixedArena.{u} (type_of% @fixed_mono.{u}) where
  actual := fixedActual
  bridge := Iff.rfl
  variation := ⟨@fixed_mono.{u}, fixedZero, fixedZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ fixedZeroFails
  dependence := fixedDepends

def fixedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_mono.{u}) (Realization fixedSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.MembershipParityFill.fixed_mono.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.MembershipParityFill.fixedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena.{u}⟩
  objectArena := .source ⟨fixedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedArena.{u} ⟨fixedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedSignature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.MembershipParityFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.MembershipParityFill
