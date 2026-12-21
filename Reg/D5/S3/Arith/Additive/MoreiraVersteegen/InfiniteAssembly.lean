import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Arith.Additive.MoreiraVersteegen.InfiniteAssembly

/-! Registration of the whole sequence of window-density infima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Additive.MoreiraVersteegen.InfiniteAssembly

open LeanInformationAudit Filter
open scoped Topology Pointwise
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.MoreiraVersteegen (sourceIntervalDensity sourceWindowInf)

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Set ℕ) (fun _ => ℕ+ → ℝ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ A => sourceWindowInf A) (fun e => nomatch e)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R :=
    ∀ {ε : ℝ} (_hε : 0 < ε),
      (∃ k : ℕ, 0 < k ∧ ∀ (H : ℕ+ → ℕ+), Tendsto H atTop atTop →
        ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
          Tendsto (R.readout () () A) atTop (𝓝 (1 - ε)) ∧
          ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 →
            B.ncard = k → B + C ⊆ A →
            liminf (fun N : ℕ+ =>
              (((Finset.Icc 1 (N : ℕ)).filter (fun x => x ∈ C)).card : ℝ) /
                ((H N).val : ℝ)) atTop = 0) ↔ ε ≤ 1

abbrev sourceScope := type_of% (@_root_.MoreiraVersteegen.question_9_3)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

theorem actual_positive : arena.Law actual :=
  source_bridge.mp (@_root_.MoreiraVersteegen.question_9_3)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, hWitness⟩ :=
    (h (ε := (1 / 2 : ℝ)) (by norm_num)).mpr (by norm_num)
  obtain ⟨_, _, hd, _⟩ := hWitness id tendsto_id
  change Tendsto (fun _ : ℕ+ => (-1 : ℝ)) atTop (𝓝 (1 - (1 / 2 : ℝ))) at hd
  have heq : (-1 : ℝ) = 1 - (1 / 2 : ℝ) :=
    tendsto_nhds_unique tendsto_const_nhds hd
  norm_num at heq

private theorem window_inf_eq_of_constant (A : Set ℕ) (N : ℕ+) (d : ℝ)
    (h : ∀ M : ℕ+, sourceIntervalDensity A M N = d) :
    sourceWindowInf A N = d := by
  have hwindow :
      (fun M : ℕ+ => sourceIntervalDensity A M N) = (fun _ : ℕ+ => d) := funext h
  unfold sourceWindowInf
  rw [hwindow, Set.range_const, csInf_singleton]

private theorem window_inf_empty (N : ℕ+) : sourceWindowInf (∅ : Set ℕ) N = 0 := by
  apply window_inf_eq_of_constant
  intro M
  simp [sourceIntervalDensity]

private theorem window_inf_positive_universe (N : ℕ+) :
    sourceWindowInf (Set.Ici (1 : ℕ)) N = 1 := by
  apply window_inf_eq_of_constant
  intro M
  have hcard :
      (Finset.Icc ((M : ℕ) + 1) ((M : ℕ) + (N : ℕ))).card = N.val := by
    rw [Nat.card_Icc]
    omega
  have hN : (0 : ℝ) < (N.val : ℝ) := by exact_mod_cast N.2
  unfold sourceIntervalDensity
  have hf : ∀ (d : DecidablePred (fun x : ℕ => x ∈ Set.Ici (1 : ℕ))),
      @Finset.filter ℕ (fun x => x ∈ Set.Ici (1 : ℕ)) d
        (Finset.Icc ((M : ℕ) + 1) ((M : ℕ) + (N : ℕ))) =
          Finset.Icc ((M : ℕ) + 1) ((M : ℕ) + (N : ℕ)) := by
    intro d
    apply Finset.filter_true_of_mem
    intro x hx
    exact Set.mem_Ici.mpr (by have := (Finset.mem_Icc.mp hx).1; omega)
  rw [hf, hcard]
  exact div_self hN.ne'

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (∅ : Set ℕ), Set.Ici (1 : ℕ), ?_⟩
    change sourceWindowInf (∅ : Set ℕ) ≠ sourceWindowInf (Set.Ici (1 : ℕ))
    intro h
    have hAtOne := congrFun h (1 : ℕ+)
    rw [window_inf_empty, window_inf_positive_universe] at hAtOne
    exact zero_ne_one hAtOne

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.MoreiraVersteegen.question_9_3)
      (DependentFamily.Realization signature) Unit Unit where
  unitName := `MoreiraVersteegen.question_9_3.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.Additive.MoreiraVersteegen.InfiniteAssembly.familyRegistration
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
    (fun _ _ A => sourceWindowInf A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.MoreiraVersteegen.InfiniteAssembly
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "body", "arg", "body", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.Additive.MoreiraVersteegen.InfiniteAssembly
