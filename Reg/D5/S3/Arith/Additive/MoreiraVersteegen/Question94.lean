import LeanInformationAuditInterface.Contract.Registration
import Batteries.Tactic.OpenPrivate
import D5.S3.Arith.Additive.MoreiraVersteegen.Question94
import Reg.Support.SingleDependentReadout

/-! Registration of the second summand's sequence of prefix densities. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology Pointwise
open LeanInformationAudit Filter
open _root_.MoreiraVersteegen.Question94 (ordinary_density_one_sumset prefixRatio)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open private prefixHits from D5.S3.Arith.Additive.MoreiraVersteegen.Question94

noncomputable section

namespace Reg.D5.S3.Arith.Additive.MoreiraVersteegen.Question94

attribute [local instance] Classical.propDecidable

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Set ℕ) (fun _ => ℕ → ℝ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ C => prefixRatio C) (fun e => nomatch e)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R :=
    ∀ {A : Set ℕ} (_hA : Tendsto (prefixRatio A) atTop (𝓝 1)),
      ∃ B C : Set ℕ, B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧
        B.Infinite ∧ B + C ⊆ A ∧ Tendsto (R.readout () () C) atTop (𝓝 1)

abbrev sourceScope := type_of% (@ordinary_density_one_sumset)

private def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ _ => (0 : ℝ)) (fun e => nomatch e)

private theorem prefix_ratio_empty (n : ℕ) : prefixRatio (∅ : Set ℕ) n = 0 := by
  unfold prefixRatio prefixHits
  simp

private theorem prefix_ratio_positive_universe {n : ℕ} (hn : 0 < n) :
    prefixRatio (Set.Ici (1 : ℕ)) n = 1 := by
  unfold prefixRatio prefixHits
  have hfilter : ∀ (d : DecidablePred (fun x : ℕ => x ∈ Set.Ici (1 : ℕ))),
      @Finset.filter ℕ (fun x => x ∈ Set.Ici (1 : ℕ)) d (Finset.Icc 1 n) =
        Finset.Icc 1 n := by
    intro d
    apply Finset.filter_true_of_mem
    intro x hx
    exact Set.mem_Ici.mpr (Finset.mem_Icc.mp hx).1
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel, div_self hn'.ne']

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hEq : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] prefixRatio (Set.Ici (1 : ℕ)) :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hn => (prefix_ratio_positive_universe hn).symm
  have hA : Tendsto (prefixRatio (Set.Ici (1 : ℕ))) atTop (𝓝 1) :=
    (tendsto_congr' hEq).mp tendsto_const_nhds
  obtain ⟨_, _, _, _, _, _, hd⟩ := @h (Set.Ici 1) hA
  change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) at hd
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hd)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ordinary_density_one_sumset, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (∅ : Set ℕ), Set.Ici (1 : ℕ), ?_⟩
    change prefixRatio (∅ : Set ℕ) ≠ prefixRatio (Set.Ici (1 : ℕ))
    intro h
    have hAtOne := congrFun h (1 : ℕ)
    rw [prefix_ratio_empty, prefix_ratio_positive_universe Nat.zero_lt_one] at hAtOne
    exact zero_ne_one hAtOne

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@ordinary_density_one_sumset) (DependentFamily.Realization signature) Unit Unit where
  unitName :=
    `MoreiraVersteegen.Question94.ordinary_density_one_sumset.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.Additive.MoreiraVersteegen.Question94.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ C => prefixRatio C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.MoreiraVersteegen.Question94
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.MoreiraVersteegen.Question94

end
