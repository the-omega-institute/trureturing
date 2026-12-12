import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of the sharp rank at leading-five equality

Both source statements observe the rank of a real Gram matrix. The
attainment law requires exact product readings. The greatest-rank law
uses the product cap and includes its own attainment clause.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality
  (octonion_five_by_five_rank_eight_attainment
    raw_product_bounded_five_by_five_greatest_rank_at_prefix_equality)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality

noncomputable section

private abbrev Joint := Fin 5 × Fin 5
private abbrev Gram := Matrix Joint Joint ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Gram) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ G => G.rank) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 9) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (0 : Gram), (1 : Gram), ?_⟩
  change (0 : Gram).rank ≠ (1 : Gram).rank
  simp

private abbrev greatestArena : Arena where
  signature := signature
  Law R := IsGreatest {r : ℕ | ∃ (G : Gram) (hG : G.PosSemidef),
    (∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (G *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧
    (∑ i : Fin 5, hG.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card Joint) i)) = 19 ∧
    R.readout () () G = r} 8

private theorem rejected_greatest : ¬ greatestArena.Law rejected := by
  intro law
  obtain ⟨G, hG, hcap, hsum, hrank⟩ := law.1
  change (9 : ℕ) = 8 at hrank
  exact (by decide : (9 : ℕ) ≠ 8) hrank

private abbrev attainmentArena : Arena where
  signature := signature
  Law R := ∃ (G : Gram) (hG : G.PosSemidef),
    (∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧
    (∑ i : Fin 5, hG.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card Joint) i)) = 19 ∧
    R.readout () () G = 8

private theorem rejected_attainment : ¬ attainmentArena.Law rejected := by
  rintro ⟨G, hG, hflat, hsum, hrank⟩
  change (9 : ℕ) = 8 at hrank
  exact (by decide : (9 : ℕ) ≠ 8) hrank

private abbrev greatestStatement : Prop := type_of% @raw_product_bounded_five_by_five_greatest_rank_at_prefix_equality

def greatestSource : Registration greatestArena greatestStatement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨raw_product_bounded_five_by_five_greatest_rank_at_prefix_equality, rejected, rejected_greatest⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    greatestArena.Law actual rejected rejected_greatest
  dependence := dependence

set_option linter.style.longLine false in
def greatestAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_product_bounded_five_by_five_greatest_rank_at_prefix_equality) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality.raw_product_bounded_five_by_five_greatest_rank_at_prefix_equality.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality.greatestSource
  realizationSource := none
  generated := false
  arena := .source ⟨greatestArena⟩
  objectArena := .source ⟨greatestArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source greatestArena ⟨greatestSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G.rank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev attainmentStatement : Prop := type_of% @octonion_five_by_five_rank_eight_attainment

def attainmentSource : Registration attainmentArena attainmentStatement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨octonion_five_by_five_rank_eight_attainment, rejected, rejected_attainment⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    attainmentArena.Law actual rejected rejected_attainment
  dependence := dependence

set_option linter.style.longLine false in
def attainmentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octonion_five_by_five_rank_eight_attainment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality.octonion_five_by_five_rank_eight_attainment.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality.attainmentSource
  realizationSource := none
  generated := false
  arena := .source ⟨attainmentArena⟩
  objectArena := .source ⟨attainmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainmentArena ⟨attainmentSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G.rank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality
