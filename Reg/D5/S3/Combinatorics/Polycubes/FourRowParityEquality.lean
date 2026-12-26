import D5.S3.Combinatorics.Polycubes.FourRowParityEquality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The certified row tightness depends on its affine offset. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FourRowParityEquality

open _root_.D5.S3.Combinatorics.Polycubes.FourRowParityEquality
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
universe v

private abbrev offsetSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization offsetSignature :=
  realize offsetSignature (fun _ _ n => n) (fun e => nomatch e)

private def decreased : Realization offsetSignature :=
  realize offsetSignature (fun _ _ n => n - 1) (fun e => nomatch e)

private abbrev tightnessArena : Arena where
  signature := offsetSignature
  Law T := ∀ {ι : Type v} [Fintype ι] (l u : ι → ℤ) (a : Fin 4 → ι → ℝ)
    (c : Fin 4 → ℝ) (_ : ∀ i, (u i - l i) % 2 = 0) (_ : ∀ j i, a j i = 1 ∨ a j i = -1)
    (x : Option ι → ℝ)
    (_ : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ)
    (_ : ∀ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) →
      ∃ j, c j + ∑ i, a j i * (z i : ℝ) ≤ x none - 2),
    ∃ i k : ι, i ≠ k ∧
      (∀ q, (¬ ∃ z : ℤ, parityOK (l q) (u q) z ∧ (z : ℝ) = x (some q)) ↔
        q = i ∨ q = k) ∧
      (∀ q, q = i ∨ q = k → ∃ w : ℤ, parityOK (l q) (u q) w ∧
        parityOK (l q) (u q) (w + 2) ∧ x (some q) = (w : ℝ) + 1) ∧
      (∀ j, T.readout () () (c j) + ∑ q, a j q * x (some q) = x none) ∧
      (∀ b₁ b₂ : Bool, ∃ j, a j i = (if b₁ then -1 else 1) ∧
        a j k = (if b₂ then -1 else 1))

private def squareSign (j : Fin 4) (i : ULift.{v} (Fin 2)) : ℝ :=
  (![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] : Fin 4 → Fin 2 → ℝ) j i.down

private theorem squareSign_val (j : Fin 4) (i : ULift.{v} (Fin 2)) :
    squareSign j i = 1 ∨ squareSign j i = -1 := by
  rcases i with ⟨i⟩
  fin_cases j <;> fin_cases i <;> norm_num [squareSign]

private theorem squareSum (f : ULift.{v} (Fin 2) → ℝ) :
    ∑ i, f i = f (ULift.up 0) + f (ULift.up 1) := by
  simpa only [Fin.sum_univ_two] using
    (Fintype.sum_equiv (Equiv.ulift : ULift.{v} (Fin 2) ≃ Fin 2) f
      (fun i => f (ULift.up i)) (fun _ => rfl))

private def squareOffset (j : Fin 4) : ℝ :=
  -(squareSign.{v} j (ULift.up 0) + squareSign.{v} j (ULift.up 1))

private theorem decreased_rejected : ¬ tightnessArena.{v}.Law decreased := by
  intro h
  let a := squareSign.{v}
  let c := squareOffset.{v}
  let lo : ULift.{v} (Fin 2) → ℤ := fun _ => 0
  let hi : ULift.{v} (Fin 2) → ℤ := fun _ => 2
  let y : Option (ULift.{v} (Fin 2)) → ℝ := fun i => i.elim 0 (fun _ => 1)
  have hy : y ∈ boundedScore (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ)) a c := by
    constructor
    · intro i
      norm_num [y, lo, hi]
    · intro j
      rw [squareSum]
      change 0 ≤ -(a j (ULift.up 0) + a j (ULift.up 1)) +
        (a j (ULift.up 0) * 1 + a j (ULift.up 1) * 1)
      simp only [mul_one, neg_add_cancel, le_refl]
  obtain ⟨x, hx, hmax⟩ := best_score_vertex (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ)) a c
    ⟨y, hy⟩
  have hzero : 0 ≤ x none := hmax y hy
  have hloss : ∀ z : ULift.{v} (Fin 2) → ℤ,
      (∀ i, parityOK 0 2 (z i)) → ∃ j,
        c j + ∑ i, a j i * (z i : ℝ) ≤ x none - 2 := by
    intro z hz
    have hcoord (i) : z i = 0 ∨ z i = 2 := by
      specialize hz i
      unfold parityOK at hz
      omega
    rcases hcoord (ULift.up 0) with h0 | h0 <;> rcases hcoord (ULift.up 1) with h1 | h1
    · refine ⟨0, ?_⟩
      rw [squareSum, h0, h1]
      norm_num [a, c, squareOffset, squareSign]
      linarith
    · refine ⟨1, ?_⟩
      rw [squareSum, h0, h1]
      norm_num [a, c, squareOffset, squareSign]
      linarith
    · refine ⟨2, ?_⟩
      rw [squareSum, h0, h1]
      norm_num [a, c, squareOffset, squareSign]
      linarith
    · refine ⟨3, ?_⟩
      rw [squareSum, h0, h1]
      norm_num [a, c, squareOffset, squareSign]
      linarith
  have hpar : ∀ _ : ULift.{v} (Fin 2), ((2 : ℤ) - 0) % 2 = 0 := fun _ => by decide
  obtain ⟨_, _, _, _, _, hactual, _⟩ := four_row_parity_equality
    lo hi a c hpar squareSign_val x hx hloss
  obtain ⟨_, _, _, _, _, hshifted, _⟩ := h
    lo hi a c hpar squareSign_val x hx hloss
  have hrow := hshifted 0
  change c 0 - 1 + ∑ i, a 0 i * x (some i) = x none at hrow
  linarith [hactual 0]

def tightnessFamily : Registration tightnessArena.{v} (type_of% @four_row_parity_equality.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@four_row_parity_equality, decreased, decreased_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ decreased_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, offsetSignature, realize]⟩

def tightnessRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_row_parity_equality.{v}) (Realization offsetSignature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.FourRowParityEquality.four_row_parity_equality.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourRowParityEquality.tightnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tightnessArena.{v}⟩
  objectArena := .source ⟨tightnessArena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tightnessArena.{v} ⟨tightnessFamily.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize offsetSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourRowParityEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FourRowParityEquality
