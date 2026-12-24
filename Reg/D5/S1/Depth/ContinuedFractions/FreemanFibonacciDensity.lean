import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity

/-! Escape registration for Freeman's golden-word digit density. -/

namespace Reg.D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity.Density
open _root_.D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity (goldenDigit goldenDigit_density)
open _root_.D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation
  (PrefixLength IsFiniteMPalindrome density)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ → ℕ) (fun _ => ℝ)
def actual : Realization signature :=
  realize signature (fun _ m A => density m A) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
def arena : Arena where
  signature := signature
  Law R := ∀ {m r s : ℕ}, 0 < m → 0 < r → 0 < s → r ≠ s →
    R.readout () m (goldenDigit m r s) = 1 / Real.goldenRatio

private theorem density_zero_stream (m : ℕ) : density m (fun _ => 0) = 0 := by
  have noPrefix (n : ℕ) : ¬ PrefixLength m (fun _ => 0) n := by
    intro h
    obtain ⟨hn, _, hpos, _⟩ := h
    have hmem : 0 ∈ List.ofFn (fun _ : Fin n => (0 : ℕ)) :=
      List.mem_ofFn.mpr ⟨⟨0, hn⟩, rfl⟩
    exact (Nat.lt_irrefl 0) (hpos 0 hmem)
  have nth_zero (n : ℕ) : Nat.nth (PrefixLength m (fun _ => 0)) n = 0 :=
    Nat.nth_of_forall_not (fun k _ => noPrefix k)
  simp [density, nth_zero]

private theorem reciprocal_ne_zero : 1 / Real.goldenRatio ≠ 0 :=
  one_div_ne_zero (ne_of_gt Real.goldenRatio_pos)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h (m := 2) (r := 3) (s := 4) (by decide) (by decide) (by decide) (by decide)
  change (0 : ℝ) = 1 / Real.goldenRatio at hzero
  exact reciprocal_ne_zero hzero.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨2, goldenDigit 2 3 4, fun _ => 0, ?_⟩
  change density 2 (goldenDigit 2 3 4) ≠ density 2 (fun _ => 0)
  rw [density_zero_stream, goldenDigit_density (m := 2) (r := 3) (s := 4)
    (by decide) (by decide) (by decide) (by decide)]
  exact reciprocal_ne_zero

def source_registration : Registration arena (type_of% @goldenDigit_density) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@goldenDigit_density, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@goldenDigit_density) (Realization signature) Unit Unit := {
  unitName :=
    `D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity.goldenDigit_density.__information_unit
  realizationName :=
    `Reg.D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity.Density.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m A => density m A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }
end
end Reg.D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity.Density
