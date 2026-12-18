import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass
import Mathlib.Tactic.NormNum

/-! Typed finite-sum observations for the fixed-total clamp and rank comparisons. -/

set_option autoImplicit false

open scoped BigOperators

namespace Reg.D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass

open _root_.D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass
open _root_.D5.S3.Combinatorics.SubspaceCodes.WalshRankBox (clamp)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
universe u

private abbrev SumParams := Σ ι : Type u, Finset ι

private abbrev sumSignature : Signature where
  Params := SumParams.{u}
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def sumReadout : ∀ (_ : Unit) (p : SumParams.{u}), (p.1 → ℝ) → ℝ :=
  fun _ p v => ∑ i ∈ p.2, v i

private def sumBad : Realization sumSignature.{u} :=
  realize _ (fun _ _ _ => 2) (fun e => nomatch e)

private theorem sumDependence :
    ObservationalDependence sumSignature.{u}
      (realize sumSignature.{u} sumReadout (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨ULift.{u} Unit, {⟨()⟩}⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  norm_num [realize, sumReadout]

private theorem sumSensitivity (A : Arena) (hA : A.signature = sumSignature.{u})
    (actual bad : Realization A.signature) (rejected : ¬ A.Law bad) :
    Sensitivity A actual := by
  have role : A.signature.Role = Unit := congrArg Signature.Role hA
  have anchor : A.signature.Anchor = Empty := congrArg Signature.Anchor hA
  constructor
  · intro r
    refine ⟨bad, ?_, ?_, rejected⟩
    · intro j hj
      have : Subsingleton A.signature.Role := role ▸ inferInstanceAs (Subsingleton Unit)
      exact (hj (Subsingleton.elim _ _)).elim
    · funext a
      exact (cast anchor a).elim
  · intro a
    exact (cast anchor a).elim

abbrev massArena : Arena where
  signature := sumSignature.{u}
  Law r := ∀ {ι : Type u} (U : Finset ι) (l u : ι → ℝ) (S : ℝ)
    (_hbox : ∀ i ∈ U, l i ≤ u i)
    (_hlo : (∑ i ∈ U, l i) ≤ S) (_hhi : S ≤ ∑ i ∈ U, u i),
    ∃ m : ℝ, r.readout () ⟨ι, U⟩ (fun i => clamp (l i) (u i) m) = S ∧
      ∀ i ∈ U, l i ≤ clamp (l i) (u i) m ∧ clamp (l i) (u i) m ≤ u i

private theorem massRejected : ¬ massArena.{u}.Law sumBad.{u} := by
  intro h
  obtain ⟨m, hm, _⟩ := h (ι := ULift.{u} Unit) ∅ (fun _ => 0) (fun _ => 0) 0
    (by simp) (by simp) (by simp)
  norm_num [sumBad, realize] at hm

def massFamily : Registration massArena.{u} (type_of% @exists_mass_clamp.{u}) where
  actual := realize sumSignature.{u} sumReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@exists_mass_clamp.{u}, sumBad, massRejected⟩
  sensitivity := sumSensitivity _ rfl _ _ massRejected
  dependence := sumDependence

abbrev rankArena : Arena where
  signature := sumSignature.{u}
  Law r := ∀ {ι : Type u} (U : Finset ι) (l u y : ι → ℝ) (m : ℝ)
    (_hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i),
    ∀ A ⊆ U,
      ((∑ i ∈ U, clamp (l i) (u i) m) ≤ r.readout () ⟨ι, U⟩ (fun i => y i) →
        ∃ B ⊆ U, B.card = A.card ∧
          (∑ i ∈ A, clamp (l i) (u i) m) ≤ ∑ i ∈ B, y i) ∧
      ((∑ i ∈ U, y i) ≤ ∑ i ∈ U, clamp (l i) (u i) m →
        ∃ B ⊆ U, B.card = A.card ∧
          (∑ i ∈ B, y i) ≤ ∑ i ∈ A, clamp (l i) (u i) m)

private theorem rankRejected : ¬ rankArena.{u}.Law sumBad.{u} := by
  intro h
  let index : ULift.{u} Unit := ⟨()⟩
  obtain ⟨B, _, _, hsum⟩ := (h {index} (fun _ => 0) (fun _ => 1) (fun _ => 0) 1
    (by simp) {index} (by simp)).1 (by norm_num [sumBad, realize, clamp])
  norm_num [clamp] at hsum

def rankFamily : Registration rankArena.{u} (type_of% @clamp_rank_extrema.{u}) where
  actual := realize sumSignature.{u} sumReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@clamp_rank_extrema.{u}, sumBad, rankRejected⟩
  sensitivity := sumSensitivity _ rfl _ _ rankRejected
  dependence := sumDependence

def massRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_mass_clamp.{u}) (Realization sumSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass.exists_mass_clamp.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass.massFamily
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massArena ⟨massFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sumSignature.{u} sumReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clamp_rank_extrema.{u}) (Realization sumSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass.clamp_rank_extrema.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass.rankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankArena ⟨rankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sumSignature.{u} sumReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "domain", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass
