import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Engset.Conjecture8
import Reg.Support.SingleDependentReadout

/-! The observation is the raw Engset quotient as a function of the real input. -/

namespace Reg.D5.S3.Analytic.Engset.Conjecture8

open _root_.D5.S3.Analytic.Engset.Conjecture8
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℕ, Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p t => raw p.1 p.2.1 p.2.2 t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ t => t * (2 - t)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (N m : ℕ) (α : ℝ), 0 < m → m < N → 0 < α →
    ∃ f : ℝ → ℝ,
      (∀ P ≥ 0, (𝓝[rawDomain N m α \ {P}] P).NeBot ∧
        Tendsto (R.readout () ⟨N, ⟨m, α⟩⟩) (𝓝[rawDomain N m α \ {P}] P) (𝓝 (f P))) ∧
      ConvexOn ℝ (Ici 0) f

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨f, hlim, hc⟩ := h 2 1 1 (by decide) (by decide) zero_lt_one
  have heq (P : ℝ) (hP : 0 ≤ P) : f P = P * (2 - P) := by
    obtain ⟨hne, hf⟩ := hlim P hP
    have hg : ContinuousAt (fun t : ℝ => t * (2 - t)) P := by fun_prop
    exact tendsto_nhds_unique' hne hf (hg.tendsto.mono_left nhdsWithin_le_nhds)
  have hj := hc.2 (mem_Ici.mpr (le_refl (0 : ℝ))) (show (2 : ℝ) ∈ Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at hj
  rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num, heq 0 le_rfl,
    heq 1 zero_le_one, heq 2 (by norm_num)] at hj
  norm_num at hj

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨2, ⟨1, 1⟩⟩, 1, 2, ?_⟩
  change raw 2 1 1 1 ≠ raw 2 1 1 2
  let M (t : ℝ) : ℝ := 1 / (1 - 1 * (1 - t))
  change ((2 - 1 : ℕ).choose 1 : ℝ) * M 1 ^ 1 /
    (∑ r ∈ Finset.range (1 + 1), ((2 - 1 : ℕ).choose r : ℝ) * M 1 ^ r) ≠
    ((2 - 1 : ℕ).choose 1 : ℝ) * M 2 ^ 1 /
      (∑ r ∈ Finset.range (1 + 1), ((2 - 1 : ℕ).choose r : ℝ) * M 2 ^ r)
  norm_num [M, Finset.sum_range_succ]

def family : Registration arena (type_of% @conjecture8) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture8, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjecture8) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Engset.Conjecture8.conjecture8.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Engset.Conjecture8.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => raw p.1 p.2.1 p.2.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Engset.Conjecture8
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Engset.Conjecture8
