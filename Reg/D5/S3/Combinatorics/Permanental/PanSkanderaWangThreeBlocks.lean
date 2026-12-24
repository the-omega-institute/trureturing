import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permanental.PanSkanderaWangThreeBlocks
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations for the three-block inequality and its row factorization. -/

namespace Reg.D5.S3.Combinatorics.Permanental.PanSkanderaWangThreeBlocks

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.PSW (principalPermanent)
open _root_.PSW.PanSkanderaWangThreeBlocks
open scoped BigOperators

set_option autoImplicit false
noncomputable section

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev interval (n lo hi : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => lo ≤ i.val + 1 ∧ i.val + 1 ≤ hi

private abbrev residue (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i.val + 1) % 3 = r

private def ones (n : ℕ) : Square n := fun _ _ => 1

private theorem ones_permanent {n : ℕ} (s : Finset (Fin n)) :
    principalPermanent (ones n) s = (s.card.factorial : ℝ) := by
  simp [principalPermanent, Matrix.permanent, ones, Matrix.submatrix_apply,
    Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul]

private theorem ones_prefix (i j : Fin 2) :
    ones 2 i j = if j ≤ (1 : Fin 2) then 1 else 0 := by
  have hj : j ≤ (1 : Fin 2) := by fin_cases j <;> decide
  simp [ones, hj]

private theorem ones_diag (i : Fin 2) : i ≤ (1 : Fin 2) := by
  fin_cases i <;> decide

private def lowerPrefix (n : ℕ) : Square n := fun i j => if j ≤ i then 1 else 0

private theorem lowerPrefix_permanent {n : ℕ} (s : Finset (Fin n)) :
    principalPermanent (lowerPrefix n) s = 1 := by
  rw [principalPermanent_eq_rowFactor_prod (A := lowerPrefix n) (b := fun i => i)
    (fun _ _ hij => hij) (fun _ => le_rfl) (fun _ _ => rfl) s]
  calc
    _ = ∏ _i ∈ s, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hs : (s.filter fun j => i ≤ j ∧ j ≤ i) = {i} := by
        ext j
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hj
          exact le_antisymm hj.2.2 hj.2.1
        · intro hj
          subst j
          exact ⟨hi, le_rfl, le_rfl⟩
      simp [hs]
    _ = 1 := by simp

namespace ThreeBlocks

-- The matrix binder follows all three numerical coordinates in the source telescope.
private abbrev Params := Σ _n : ℕ, Σ _h₁ : ℕ, ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun p => Square p.1) (fun _ => ℝ)

private def observed (_ : Unit) (p : Params) (A : Square p.1) : ℝ :=
  principalPermanent A (interval p.1 1 p.2.1) *
    principalPermanent A (interval p.1 p.2.1 p.2.2) *
    principalPermanent A (interval p.1 p.2.2 p.1)

private def actual : Realization signature :=
  realize signature observed (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n h₁ h₂ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → Fin n}
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0)
    (_hh₁ : 1 ≤ h₁) (_hcuts : h₁ < h₂) (_hh₂ : h₂ ≤ n),
    principalPermanent A (residue n 0) *
      principalPermanent A (residue n 1) *
      principalPermanent A (residue n 2) ≤ R.readout () ⟨n, ⟨h₁, h₂⟩⟩ A

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := @law 2 1 2 (ones 2) (fun _ => 1)
    (fun _ _ _ => le_rfl) ones_diag ones_prefix (by decide) (by decide) (by decide)
  change principalPermanent (ones 2) (residue 2 0) *
    principalPermanent (ones 2) (residue 2 1) *
    principalPermanent (ones 2) (residue 2 2) ≤ 0 at h
  have h₀ : (residue 2 0).card = 0 := by decide
  have h₁ : (residue 2 1).card = 1 := by decide
  have h₂ : (residue 2 2).card = 1 := by decide
  norm_num [ones_permanent, h₀, h₁, h₂, Nat.factorial] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨2, ⟨1, 2⟩⟩, lowerPrefix 2, ones 2, ?_⟩
  change observed role ⟨2, ⟨1, 2⟩⟩ (lowerPrefix 2) ≠ observed role ⟨2, ⟨1, 2⟩⟩ (ones 2)
  have h₁ : (interval 2 1 1).card = 1 := by decide
  have h₂ : (interval 2 1 2).card = 2 := by decide
  have h₃ : (interval 2 2 2).card = 1 := by decide
  simp only [observed, lowerPrefix_permanent, ones_permanent, h₁, h₂, h₃]
  norm_num [Nat.factorial]

def family : Registration arena (type_of% (@conjecture_10_1)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture_10_1, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjecture_10_1) (Realization signature) Unit Unit where
  unitName := `PSW.PanSkanderaWangThreeBlocks.conjecture_10_1.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permanental.PanSkanderaWangThreeBlocks.ThreeBlocks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observed (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.PanSkanderaWangThreeBlocks
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeBlocks

namespace RowFactors

private abbrev Params := Σ n : ℕ, Square n

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params
    (fun p => Finset (Fin p.1)) (fun _ => ℝ)

private def observed (_ : Unit) (p : Params) (s : Finset (Fin p.1)) : ℝ :=
  principalPermanent p.2 s

private def actual : Realization signature :=
  realize signature observed (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → Fin n}
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) (s : Finset (Fin n)),
    R.readout () ⟨n, A⟩ s = ∏ i ∈ s, ((s.filter fun j => i ≤ j ∧ j ≤ b i).card : ℝ)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := @law 2 (ones 2) (fun _ => 1)
    (fun _ _ _ => le_rfl) ones_diag ones_prefix ∅
  change (0 : ℝ) =
    ∏ i ∈ (∅ : Finset (Fin 2)),
      (((∅ : Finset (Fin 2)).filter fun j => i ≤ j ∧ j ≤ (1 : Fin 2)).card : ℝ) at h
  simpa using h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨2, ones 2⟩, {(0 : Fin 2)}, Finset.univ, ?_⟩
  change principalPermanent (ones 2) {(0 : Fin 2)} ≠ principalPermanent (ones 2) Finset.univ
  norm_num [ones_permanent, Fintype.card_fin, Nat.factorial]

def family : Registration arena (type_of% (@principalPermanent_eq_rowFactor_prod)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@principalPermanent_eq_rowFactor_prod, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@principalPermanent_eq_rowFactor_prod) (Realization signature) Unit Unit where
  unitName := `PSW.PanSkanderaWangThreeBlocks.principalPermanent_eq_rowFactor_prod.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permanental.PanSkanderaWangThreeBlocks.RowFactors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observed (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.PanSkanderaWangThreeBlocks
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowFactors

end
end Reg.D5.S3.Combinatorics.Permanental.PanSkanderaWangThreeBlocks
