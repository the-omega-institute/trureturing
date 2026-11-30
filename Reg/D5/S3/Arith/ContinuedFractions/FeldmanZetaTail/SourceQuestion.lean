import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion

/-! The half-tail evaluation and the continued fractions at ordinary and Pell indices. -/

noncomputable section

namespace Reg.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion

open _root_.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail
open _root_.D5.S1.Recurrence.PellCompanionGcd
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

namespace Tail

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ N => halfTail N) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ), R.readout () () N =
    ((riemannZeta 3).re - ∑ j ∈ Finset.Icc 1 N, 1 / ((j : ℝ) ^ 3)) / 2

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (halfTail_eq_zeta_three_sub_sum 1).trans (law 1).symm
  have hpos : 0 < halfTail 1 := lt_trans (by norm_num [lower]) (halfTail_bounds 1 (by decide)).1
  exact hpos.ne' h

def family : Registration arena (type_of% @halfTail_eq_zeta_three_sub_sum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨halfTail_eq_zeta_three_sub_sum, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 1, 5, ?_⟩
    change halfTail 1 ≠ halfTail 5
    have h₁ := (halfTail_bounds 1 (by decide)).1
    norm_num [lower] at h₁
    have h₅ := (halfTail_bounds 5 (by decide)).2
    norm_num [upper, lower] at h₅
    exact ne_of_gt (by linarith)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@halfTail_eq_zeta_three_sub_sum) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.halfTail_eq_zeta_three_sub_sum.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion.Tail.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => halfTail N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tail

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := GenContFract ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ x => GenContFract.of x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => GenContFract.of (1 : ℝ)) (fun e => nomatch e)

private theorem rejected_head (x : ℝ) : (rejected.readout () () x).h ≠ 0 := by
  change (GenContFract.of (1 : ℝ)).h ≠ 0
  norm_num [GenContFract.of_h_eq_floor]

private theorem continuedFraction_ne_of_firstCoefficient_ne {x y a b : ℝ}
    (hx : (GenContFract.of x).s.get? 0 = some ⟨1, a⟩)
    (hy : (GenContFract.of y).s.get? 0 = some ⟨1, b⟩) (hab : a ≠ b) :
    GenContFract.of x ≠ GenContFract.of y := by
  intro h
  rw [h, hy] at hx
  exact hab (congrArg GenContFract.Pair.b (Option.some.inj hx).symm)

namespace Zeta

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (_hN : 1 ≤ N),
    let cf := R.readout () () (zetaTailSqrt N)
    cf.h = 0 ∧
      cf.s.get? 0 = some ⟨1, (2 * N + 1 : ℝ)⟩ ∧
      cf.s.get? 1 = some ⟨1, 2 * (2 * N + 1 : ℝ)⟩ ∧
      cf.s.get? 2 = some ⟨1, if N = 1 then 1 else (((12 * N + 6) / 19 : ℕ) : ℝ)⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  exact rejected_head (zetaTailSqrt 1) (law 1 (by decide)).1

def family : Registration arena (type_of% @zeta_tail_prefix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zeta_tail_prefix, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), zetaTailSqrt 1, zetaTailSqrt 2, ?_⟩
    exact continuedFraction_ne_of_firstCoefficient_ne
      (zeta_tail_prefix 1 (by decide)).2.1 (zeta_tail_prefix 2 (by decide)).2.1 (by norm_num)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@zeta_tail_prefix) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.zeta_tail_prefix.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion.Zeta.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => GenContFract.of x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Zeta

namespace Pell

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ) (_hk : 1 ≤ k),
    let cf := R.readout () () (zetaTailSqrt (pellIndex k))
    cf.s.get? 0 = some ⟨1, (Q (2 * k + 1) : ℝ)⟩ ∧
      cf.s.get? 1 = some ⟨1, 2 * (Q (2 * k + 1) : ℝ)⟩

private def rejectedPell : Realization signature :=
  realize signature (fun _ _ _ => GenContFract.of (zetaTailSqrt (pellIndex 1)))
    (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejectedPell := by
  intro law
  have h := (law 2 (by decide)).1
  change (GenContFract.of (zetaTailSqrt (pellIndex 1))).s.get? 0 = _ at h
  rw [(pell_zeta_tail_prefix 1 (by decide)).1] at h
  have heq := congrArg GenContFract.Pair.b (Option.some.inj h)
  norm_num [Q] at heq

def family : Registration arena (type_of% @pell_zeta_tail_prefix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pell_zeta_tail_prefix, rejectedPell, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejectedPell, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), zetaTailSqrt (pellIndex 1), zetaTailSqrt (pellIndex 2), ?_⟩
    apply continuedFraction_ne_of_firstCoefficient_ne
      (pell_zeta_tail_prefix 1 (by decide)).1 (pell_zeta_tail_prefix 2 (by decide)).1
    norm_num [Q]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@pell_zeta_tail_prefix) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.pell_zeta_tail_prefix.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion.Pell.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => GenContFract.of x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pell

end Reg.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.SourceQuestion
