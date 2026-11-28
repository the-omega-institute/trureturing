import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.ShortIntervals.BalaA105751Sparsity

/-! Register the logarithmic bound's dependence on the counting cutoff. -/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.ShortIntervals.BalaA105751Sparsity

open _root_.D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex
open _root_.D5.S3.Arith.ShortIntervals.BalaA105751Sparsity
open _root_.D5.S3.ConceptDynamics.InformationEscape

private abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (_ _ : Unit) (N : ℕ) : ℝ := Real.log ((N : ℝ) + 1)

private def actual :=
  DependentFamily.realize signature observe (fun e => nomatch e)

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law r := ∀ (p : ℕ), p.Prime → p % 4 = 1 → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      (((Finset.Icc 4 N).filter fun n : ℕ =>
        (n : ℝ) / ((p : ℝ) - 1) + ε * n ≤
          (padicValInt p (intervalProduct 0 n).im : ℝ)).card : ℝ) ≤
        C * (r.readout () () N) ^ 2

private theorem bridge : (type_of% (@sparseExcess)) ↔ arena.Law actual := Iff.rfl

private def erased :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem prefix_succ (n : ℕ) :
    intervalProduct 0 (n + 1) = intervalProduct 0 n * ⟨1, (n + 1 : ℕ)⟩ :=
  Finset.prod_Ioc_succ_top (Nat.zero_le n) _

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨C, _, hC⟩ := h 5 (by decide) (by decide) (1 / 12) (by norm_num)
  let bad := (Finset.Icc 4 6).filter fun n : ℕ =>
    (n : ℝ) / ((5 : ℝ) - 1) + (1 / 12 : ℝ) * n ≤
      (padicValInt 5 (intervalProduct 0 n).im : ℝ)
  have hbase : intervalProduct 0 0 = 1 := by simp [intervalProduct]
  have hterm : (intervalProduct 0 6).im = 1050 := by
    have h1 := prefix_succ 0
    have h2 := prefix_succ 1
    have h3 := prefix_succ 2
    have h4 := prefix_succ 3
    have h5 := prefix_succ 4
    have h6 := prefix_succ 5
    norm_num at h1 h2 h3 h4 h5 h6
    rw [h6, h5, h4, h3, h2, h1, hbase]
    norm_num [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hval : 2 ≤ padicValInt 5 (intervalProduct 0 6).im := by
    rw [hterm]
    change 2 ≤ padicValNat 5 1050
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide) (by decide)).mp (by decide)
  have hmem : 6 ∈ bad := by
    apply Finset.mem_filter.mpr
    refine ⟨by decide, ?_⟩
    have hreal : (2 : ℝ) ≤ (padicValInt 5 (intervalProduct 0 6).im : ℝ) := by
      exact_mod_cast hval
    norm_num
    linarith
  have hpos : (0 : ℝ) < bad.card := by exact_mod_cast Finset.card_pos.mpr ⟨6, hmem⟩
  have hle := hC 6 (by decide)
  change (bad.card : ℝ) ≤ C * (0 : ℝ) ^ 2 at hle
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hle
  exact (not_le_of_gt hpos) hle

def family : DependentFamily.Registration arena (type_of% (@sparseExcess)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp sparseExcess, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact False.elim (hj (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨(), 0, 1, ?_⟩
    change Real.log (((0 : ℕ) : ℝ) + 1) ≠ Real.log (((1 : ℕ) : ℝ) + 1)
    have hlog : 0 < Real.log ((1 : ℝ) + 1) := Real.log_pos (by norm_num)
    simpa only [Nat.cast_zero, Nat.cast_one, zero_add, Real.log_one] using hlog.ne

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@sparseExcess) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S3.Arith.ShortIntervals.BalaA105751Sparsity.sparseExcess.__information_unit
  realizationName := `Reg.D5.S3.Arith.ShortIntervals.BalaA105751Sparsity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature observe (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := some (ℕ : Type)
  sourceSelection := some {
    owner := `D5.S3.Arith.ShortIntervals.BalaA105751Sparsity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.ShortIntervals.BalaA105751Sparsity
