import D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout

/-! Registrations for the doubling operations, the halves of the index range, and the products and
the conjugates of the basis vectors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra

open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

/-- The rational field in an arbitrary universe. -/
private abbrev Q := ULift.{u} ℚ

/-- The standard parameters over the test field. -/
private abbrev G : ℕ → Q.{u} := std Q.{u}

private theorem e_ne {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) :
    e G.{u} n a ≠ e G.{u} n b := by
  rw [← (basis_products (g := G.{u}) n).1 ⟨a, ha⟩, ← (basis_products (g := G.{u}) n).1 ⟨b, hb⟩]
  exact (basis G.{u} n).injective.ne fun h => hab (congrArg Fin.val h)

private theorem e_ne_zero {n a : ℕ} (ha : a < 2 ^ n) : e G.{u} n a ≠ 0 := by
  rw [← (basis_products (g := G.{u}) n).1 ⟨a, ha⟩]
  exact (basis G.{u} n).ne_zero _

private theorem e_zero_mul (n : ℕ) (x : CD G.{u} n) : e G.{u} n 0 * x = x := one_mul x

namespace Doubling

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, Σ g : ℕ → F, Σ n : ℕ, Σ _ : CD g n, Σ _ : CD g n, CD g n)
    (fun p => CD p.2.2.1 p.2.2.2.1)
    (fun p => letI := p.2.1; CD p.2.2.1 (p.2.2.2.1 + 1))

private def actual : Realization sig.{u} :=
  realize sig (fun _ p d =>
    letI := p.2.1; pair p.2.2.2.2.1 p.2.2.2.2.2.1 * pair p.2.2.2.2.2.2 d)
      (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ =>
    letI := p.2.1; (0 : CD p.2.2.1 (p.2.2.2.1 + 1))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] {g : ℕ → F} {n : ℕ} (a b : CD g n),
    (∀ c d : CD g n, r.readout () ⟨F, field, g, n, a, b, c⟩ d =
      pair (a * c + g n • (star d * b)) (d * a + b * star c)) ∧
    star (pair a b) = pair (star a) (-b)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (g := G.{u}) (n := 0) 1 0).1 1 0
  have h1 := congrArg Prod.fst h0
  change (0 : CD G.{u} 0) = 1 * 1 + G.{u} 0 • (star 0 * 0) at h1
  rw [mul_zero, smul_zero, add_zero, mul_one] at h1
  exact e_ne_zero one_pos h1.symm

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, G.{u}, 0, 1, 0, 1⟩, (0 : CD G.{u} 0), (1 : CD G.{u} 0), ?_⟩
  change pair (1 : CD G.{u} 0) 0 * pair 1 0 ≠ pair (1 : CD G.{u} 0) 0 * pair 1 1
  rw [(pair_operations _ _).1, (pair_operations _ _).1]
  intro h
  have h1 := congrArg Prod.snd h
  change (0 : CD G.{u} 0) * 1 + 0 * star 1 = 1 * 1 + 0 * star 1 at h1
  rw [zero_mul, zero_mul, add_zero, add_zero, mul_one] at h1
  exact e_ne_zero one_pos h1.symm

def source : Registration arena.{u} (type_of% @pair_operations.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pair_operations.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pair_operations.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.pair_operations.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.Doubling.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p d =>
    letI := p.2.1; pair p.2.2.2.2.1 p.2.2.2.2.2.1 * pair p.2.2.2.2.2.2 d)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "fn",
          "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Doubling

namespace Halves

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p j => p.2 ^^^ (2 ^ p.1 + j)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ n : ℕ,
    (∀ a < 2 ^ (n + 1), a < 2 ^ n ∨ ∃ i, i < 2 ^ n ∧ a = 2 ^ n + i) ∧
    ∀ i < 2 ^ n, ∀ j < 2 ^ n, r.readout () ⟨n, i⟩ j = 2 ^ n + (i ^^^ j) ∧
      (2 ^ n + i) ^^^ j = 2 ^ n + (i ^^^ j) ∧ (2 ^ n + i) ^^^ (2 ^ n + j) = i ^^^ j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := ((h 0).2 0 one_pos 0 one_pos).1
  change (0 : ℕ) = 2 ^ 0 + (0 ^^^ 0) at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  have h : (0 : ℕ) ^^^ (2 ^ 1 + 0) ≠ 0 ^^^ (2 ^ 1 + 1) := by decide
  exact h

def source : Registration arena (type_of% @index_halves) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@index_halves, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@index_halves) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.index_halves.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.Halves.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p j => p.2 ^^^ (2 ^ p.1 + j))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Halves

namespace Products

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, Σ _ : ℕ → F, Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun p => letI := p.2.1; CD p.2.2.1 p.2.2.2.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p b =>
    letI := p.2.1; e p.2.2.1 p.2.2.2.1 p.2.2.2.2 * e p.2.2.1 p.2.2.2.1 b) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.2.1; (0 : CD p.2.2.1 p.2.2.2.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] {g : ℕ → F} (n : ℕ),
    (∀ k : Fin (2 ^ n), basis g n k = e g n k) ∧
    (∀ a < 2 ^ n, ∀ b < 2 ^ n,
      r.readout () ⟨F, field, g, n, a⟩ b = coeff g n a b • e g n (a ^^^ b)) ∧
    ∀ (a r : Fin (2 ^ n)) (x : CD g n), (basis g n).repr (e g n a * x) r =
      coeff g n a (a ^^^ r) *
        (basis g n).repr x ⟨a ^^^ r, Nat.xor_lt_two_pow a.2 r.2⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (g := G.{u}) 0).2.1 0 one_pos 0 one_pos
  change (0 : CD G.{u} 0) = _ at h0
  rw [← (basis_products (g := G.{u}) 0).2.1 0 one_pos 0 one_pos, e_zero_mul] at h0
  exact e_ne_zero one_pos h0.symm

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, G.{u}, 1, 0⟩, 0, 1, ?_⟩
  change e G.{u} 1 0 * e G.{u} 1 0 ≠ e G.{u} 1 0 * e G.{u} 1 1
  rw [e_zero_mul, e_zero_mul]
  exact e_ne (by norm_num) (by norm_num) (by norm_num)

def source : Registration arena.{u} (type_of% @basis_products.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@basis_products.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@basis_products.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.basis_products.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.Products.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b =>
    letI := p.2.1; e p.2.2.1 p.2.2.2.1 p.2.2.2.2 * e p.2.2.1 p.2.2.2.1 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "body", "body", "body",
          "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Products

namespace Conjugates

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, Σ _ : ℕ → F, ℕ)
    (fun _ => ℕ) (fun p => letI := p.2.1; CD p.2.2.1 p.2.2.2)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p a =>
    letI := p.2.1; star (e p.2.2.1 p.2.2.2 a)) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.2.1; (0 : CD p.2.2.1 p.2.2.2)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] {g : ℕ → F} {n a : ℕ}, a < 2 ^ n →
    r.readout () ⟨F, field, g, n⟩ a = (if a = 0 then 1 else -1 : F) • e g n a ∧
    e g n a * star (e g n a) = nrm g n a • 1

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (g := G.{u}) (n := 0) (a := 0) one_pos).1
  change (0 : CD G.{u} 0) = _ at h0
  rw [ite_eq_left rfl, one_smul] at h0
  exact e_ne_zero one_pos h0.symm

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, G.{u}, 1⟩, 0, 1, ?_⟩
  change star (e G.{u} 1 0) ≠ star (e G.{u} 1 1)
  exact star_injective.ne (e_ne (by norm_num) (by norm_num) (by norm_num))

def source : Registration arena.{u} (type_of% @star_basis.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@star_basis.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@star_basis.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.star_basis.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra.Conjugates.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p a =>
    letI := p.2.1; star (e p.2.2.1 p.2.2.2 a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Conjugates

end Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
