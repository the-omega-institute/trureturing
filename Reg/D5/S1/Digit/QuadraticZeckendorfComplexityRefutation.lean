import Reg.Support.SourceSelection
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Digit.QuadraticZeckendorfComplexityRefutation

open _root_.D5.S1.Digit.QuadraticZeckendorfComplexityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S1.Digit.QuadraticZeckendorfComplexityRefutation

noncomputable section

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def bound (N : ℕ) : ℝ :=
  (N : ℝ) ^ (1/3 : ℝ) / ((5 : ℝ) ^ (1/3 : ℝ) * Real.goldenRatio^6)

def actual : Realization signature := realize signature
  (fun _ _ x => complexity squareBit x)
  (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {N : ℕ}, prefixLength 8 ≤ N → bound N < (R.readout () N N : ℝ)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hlt := h (N := prefixLength 8) le_rfl
  change bound (prefixLength 8) < ((0 : ℕ) : ℝ) at hlt
  rw [Nat.cast_zero] at hlt
  have hnonneg : 0 ≤ bound (prefixLength 8) := by unfold bound; positivity
  exact (not_lt_of_ge hnonneg) hlt

def registration : Registration arena
    (∀ {N : ℕ}, prefixLength 8 ≤ N → bound N < (complexity squareBit N : ℝ)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fun {N} hN => square_complexity_lower (N := N) hN, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(0 : ℕ), (0 : ℕ), (2 : ℕ), ?_⟩
    change complexity squareBit 0 ≠ complexity squareBit 2
    have hbit : squareBit 1 ≠ squareBit 0 := by
      have h : Nat.zeckendorf 1 = [2] := by
        exact Nat.zeckendorf_sum_fib (l := [2]) (by decide : [2, 0].IsChain (fun a b : ℕ => b+2 ≤ a))
      simp only [squareBit, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0), h, Nat.zeckendorf_zero,
        List.length_cons, List.length_nil, zero_add, Nat.cast_zero, Nat.cast_one]
      exact one_ne_zero
    have hconst : ∀ i < 1, squareBit i = squareBit 0 := by
      intro i hi
      have : i = 0 := by omega
      subst i
      rfl
    unfold complexity
    simp only [Nat.reduceLT, ↓reduceIte, Nat.reduceSub, hbit]
    have hh : ∀ i < 2 - 1, squareBit i = squareBit 0 := hconst
    rw [if_pos hh]
    decide

def registration_1 : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S1.Digit.QuadraticZeckendorfComplexityRefutation.square_complexity_lower)
    (type_of% (realize.{0,0,0,0,0} signature
      (fun _ _ x => complexity squareBit x)
      (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str
    (Lean.Name.str
      `D5.S1.Digit.QuadraticZeckendorfComplexityRefutation.square_complexity_lower
      "Reg.D5.S1.Digit.QuadraticZeckendorfComplexityRefutation/Reg.D5.S1.Digit.QuadraticZeckendorfComplexityRefutation.arena/[anonymous]")
    "__information_unit",
  realizationName := `Reg.D5.S1.Digit.QuadraticZeckendorfComplexityRefutation.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize.{0,0,0,0,0} signature
    (fun _ _ x => complexity squareBit x)
    (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S1.Digit.QuadraticZeckendorfComplexityRefutation
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body","body","arg","arg","fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }] }

#print axioms registration

end
end Reg.D5.S1.Digit.QuadraticZeckendorfComplexityRefutation
