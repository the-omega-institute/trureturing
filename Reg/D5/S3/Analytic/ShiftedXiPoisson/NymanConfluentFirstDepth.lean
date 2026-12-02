import D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The endpoint classification depends on the first-depth coefficient readout. -/

set_option autoImplicit false

open Filter LeanInformationAudit Polynomial Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth (confluent_fixed_tail)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel kernel_formula)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset ℝ) (fun _ => ℝ → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ B u t => (Lagrange.interpolate (insert t (insert u B)) id kernel).coeff
      (insert u B).card)
    (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (B : Finset ℝ) {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 →
    (∀ b ∈ B, a < b ∧ b ≤ 1) → Odd ((insert a B).card + 1) →
    let D := R.readout () () B
    let L := deriv (fun x => kernel x / ∏ b ∈ B, (x-b)) a +
      ∑ b ∈ B, kernel b / ((b-a)^2 * ∏ z ∈ B.erase b, (b-z))
    Tendsto (D a) (𝓝[<] a) (𝓝 L) ∧
      ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ D a t = 0) ↔ L < 0) ∧
      (0 ≤ L → ∀ t ∈ Ioo (0 : ℝ) a, 0 < D a t)

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  let a : ℝ := 1 / 2
  have ha : a ∈ Ioo (0 : ℝ) 1 := by norm_num [a]
  have hB : ∀ b ∈ ({1} : Finset ℝ), a < b ∧ b ≤ 1 := by
    intro b hb
    simp only [Finset.mem_singleton] at hb
    subst b
    norm_num [a]
  have hOdd : Odd ((insert a ({1} : Finset ℝ)).card + 1) := by
    have hane : a ∉ ({1} : Finset ℝ) := by norm_num [a]
    rw [Finset.card_insert_of_notMem hane, Finset.card_singleton]
    decide
  obtain ⟨hlim, _, hpos⟩ := h {1} ha hB hOdd
  have hzero := tendsto_nhds_unique
    (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[<] a)) hlim
  have hf := hpos hzero.le (1 / 4) (by norm_num [a])
  exact (lt_irrefl (0 : ℝ)) hf

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ∅, {1}, ?_⟩
  intro he
  have hk0 : kernel 0 = -(1 / 4) := by
    change (4 : ℝ) * 0⁻¹ ^ 2 - 2 * 0⁻¹ -
      ((Real.sqrt (1 - 0))⁻¹ ^ 0 * (1 + Real.sqrt (1 - 0))⁻¹ ^ 2) = -(1 / 4)
    norm_num
  have eraseZero : ({0, 1} : Finset ℝ).erase 0 = {1} :=
    Finset.erase_insert (by norm_num : (0 : ℝ) ∉ ({1} : Finset ℝ))
  have eraseOne : ({0, 1} : Finset ℝ).erase 1 = {0} := by
    rw [Finset.pair_comm, Finset.erase_insert (by norm_num : (1 : ℝ) ∉ ({0} : Finset ℝ))]
  have he' := congrFun (congrFun he 0) 1
  change (Lagrange.interpolate (insert 1 (insert 0 (∅ : Finset ℝ))) id kernel).coeff
    (Finset.card (insert 0 (∅ : Finset ℝ))) =
    (Lagrange.interpolate (insert 1 (insert 0 ({1} : Finset ℝ))) id kernel).coeff
      (Finset.card (insert 0 ({1} : Finset ℝ))) at he'
  have hcard : ({0, 1} : Finset ℝ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by norm_num : (0 : ℝ) ∉ ({1} : Finset ℝ)),
      Finset.card_singleton]
  have hset : insert 1 ({0, 1} : Finset ℝ) = {0, 1} := by simp
  have hset' : insert 1 (insert 0 (∅ : Finset ℝ)) = {0, 1} := by
    ext x
    simp [or_comm]
  have hsingleton : (insert 0 (∅ : Finset ℝ)).card = 1 := by simp
  rw [hset', hset, hcard, hsingleton] at he'
  let S : Finset ℝ := {0, 1}
  have hinj := Function.injective_id.injOn (s := (↑S : Set ℝ))
  have hd := Lagrange.degree_interpolate_lt kernel hinj
  have htop := Lagrange.coeff_eq_sum hinj hd
  have hScard : S.card = 2 := hcard
  rw [hScard] at hd htop
  change (Lagrange.interpolate S id kernel).coeff 1 =
    (Lagrange.interpolate S id kernel).coeff 2 at he'
  rw [coeff_eq_zero_of_degree_lt hd, htop] at he'
  have hk1 : kernel 1 = 1 := by
    rw [kernel_formula ⟨zero_lt_one, le_rfl⟩]
    norm_num
  have hval (b : ℝ) (hb : b ∈ S) :
      (Lagrange.interpolate S id kernel).eval b = kernel b :=
    Lagrange.eval_interpolate_at_node kernel hinj hb
  have hsum : (∑ b ∈ S, (Lagrange.interpolate S id kernel).eval b /
      ∏ z ∈ S.erase b, (b-z)) = ∑ b ∈ S, kernel b / ∏ z ∈ S.erase b, (b-z) :=
    Finset.sum_congr rfl fun b hb => by rw [hval b hb]
  simp only [id_eq] at he'
  rw [hsum] at he'
  change ∑ b ∈ ({0, 1} : Finset ℝ), kernel b /
    (∏ z ∈ ({0, 1} : Finset ℝ).erase b, (b-z)) = 0 at he'
  norm_num [Finset.sum_insert, eraseZero, eraseOne, hk0, hk1] at he'

def family : Registration arena (type_of% @confluent_fixed_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@confluent_fixed_tail, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    bad rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@confluent_fixed_tail) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth.confluent_fixed_tail.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
