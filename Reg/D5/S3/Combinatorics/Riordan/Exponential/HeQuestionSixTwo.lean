import D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open RiordanInterleave RiordanPaper

namespace Reg.D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo

universe w

noncomputable section

abbrev Parameters := Σ ℓ : ℕ, Fin (ℓ + 1) → Units ℂ

abbrev signature : Signature where
  Params := Parameters
  State := fun p => Fin (p.1 + 1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Units ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def readParameter (_ : Unit) (p : Parameters) (i : Fin (p.1 + 1)) : Units ℂ :=
  p.2 i

def actual : Realization signature :=
  realize signature readParameter (fun e => nomatch e)

def law (R : Realization signature) : Prop :=
    ∀ {ℓ : ℕ} [NeZero ℓ],
    (∀ (K : Subgroup (ExponentialRaw ℓ)) [Finite K],
      ∃ C : ExponentialRaw ℓ, parameters C = 1 ∧ ∀ (D : K) (n k : ℕ),
        (C⁻¹ * D.val * C).val n k =
          if n = k then (parameters D.val (residue (ℓ := ℓ) n).succ : ℂ) *
            (parameters D.val 0 : ℂ) ^ (n / ℓ) else 0) ∧
    (∀ D : ExponentialRaw ℓ, IsOfFinOrder D →
      (∃! u : Fin (ℓ + 1) → Units ℂ, IsConj D (diagonal u)) ∧
      (∀ i, IsOfFinOrder (parameters D i)) ∧
      orderOf D = Finset.univ.lcm (fun i => orderOf (parameters D i))) ∧
    (∀ u : Fin (ℓ + 1) → Units ℂ, IsOfFinOrder (diagonal u : ExponentialRaw ℓ) ↔
      ∀ i, IsOfFinOrder (R.readout () ⟨ℓ, u⟩ i)) ∧
    (∀ (B : ∀ r : Fin ℓ, Compression r), (∀ r, IsOfFinOrder (B r)) →
      ((∃ D : ExponentialRaw ℓ, IsOfFinOrder D ∧ ∀ r, IsConj (compression r D) (B r)) ↔
        ∃ ω : Units ℂ, ∀ r, compressionParameters r (B r) 0 = ω)) ∧
    (∀ (H : Type w) [Group H] [Finite H],
      (∃ f : H →* ExponentialRaw ℓ, Function.Injective f) ↔
        (∀ a b : H, a * b = b * a) ∧ Group.rank H ≤ ℓ + 1)

def arena : Arena where
  signature := signature
  Law := law.{w}

abbrev sourceStatement : Prop := type_of% (@question6_2.{w})

theorem bridge : sourceStatement.{w} ↔ arena.{w}.Law actual := Iff.rfl

private def two : Units ℂ := Units.mk0 2 (by norm_num)

private theorem two_infinite_order : ¬ IsOfFinOrder two := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have hc : (2 : ℂ) ^ n = 1 := by
    simpa [two] using congrArg (fun a : Units ℂ => (a : ℂ)) h
  have hpow : (2 : ℝ) ^ n = 1 := by
    apply Complex.ofReal_injective
    simpa using hc
  have hlt : (1 : ℝ) < 2 ^ n :=
    one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
  exact (ne_of_gt hlt) hpow

def rejected : Realization signature :=
  realize signature (fun _ _ _ => two) actual.anchor

theorem rejectedLaw : ¬ arena.{w}.Law rejected := by
  intro h
  have hdiagonal := (h (ℓ := 1)).2.2.1 (1 : Fin 2 → Units ℂ)
  have hfinite : IsOfFinOrder (diagonal (1 : Fin 2 → Units ℂ) : ExponentialRaw 1) := by
    rw [map_one]
    exact IsOfFinOrder.one
  exact two_infinite_order (hdiagonal.mp hfinite 0)

theorem dependence : ObservationalDependence signature actual := by
  intro role
  let u : Fin (1 + 1) → Units ℂ := Fin.cases 1 (fun _ => two)
  refine ⟨⟨1, u⟩, 0, 1, ?_⟩
  change (1 : Units ℂ) ≠ two
  intro h
  exact two_infinite_order (h ▸ IsOfFinOrder.one)

def family : Registration arena.{w} sourceStatement.{w} where
  actual := actual
  bridge := bridge.{w}
  variation := ⟨bridge.{w}.mp (@question6_2.{w}), rejected, rejectedLaw.{w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw.{w}⟩
      intro j h
      exact (h (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@question6_2.{w}) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo.unit
  realizationName := `Reg.D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{w}⟩
  objectArena := .source ⟨arena.{w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{w} ⟨family.{w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readParameter (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- Enter the third conjunct and then the argument of IsOfFinOrder on the right of Iff.
      path := #["body", "body", "arg", "arg", "fn", "arg", "body", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo
