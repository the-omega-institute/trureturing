import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Tactic.NormNum

/-! Typed source bindings for literal Boolean chains and Walsh saturation. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity

open _root_.D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
open _root_.D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset Equiv

noncomputable section
universe u

private theorem oneRole (A : Arena) (actual bad : Realization A.signature)
    (role : A.signature.Role = Unit) (anchor : A.signature.Anchor = Empty)
    (rejected : ¬ A.Law bad) : Sensitivity A actual := by
  constructor
  · intro i
    refine ⟨bad, ?_, ?_, rejected⟩
    · intro j hj
      have : Subsingleton A.signature.Role := role ▸ inferInstanceAs (Subsingleton Unit)
      exact (hj (Subsingleton.elim _ _)).elim
    · funext a
      exact (cast anchor a).elim
  · intro a
    exact (cast anchor a).elim

private abbrev FiberSignature : Signature where
  Params := Σ n : ℕ, Finset (Fin n)
  State p := Perm (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Fin p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

private def fiberReadout : ∀ (_ : Unit) (p : Σ n : ℕ, Finset (Fin n)),
    Perm (Fin p.1) → Finset (Fin p.1) :=
  fun _ p σ => chainCell σ p.2.card

private def fiberBad : Realization FiberSignature :=
  realize _ (fun _ p _ => p.2) (fun e => nomatch e)

abbrev chain_fiber_cardArena : Arena where
  signature := FiberSignature
  Law f := ∀ {n : ℕ} (s : Finset (Fin n)),
    (univ.filter fun σ : Perm (Fin n) => f.readout () ⟨n, s⟩ σ = s).card =
      s.card.factorial * (n-s.card).factorial

private theorem fiberRejected : ¬ chain_fiber_cardArena.Law fiberBad := by
  intro h
  have h := h ({0} : Finset (Fin 2))
  norm_num [fiberBad, realize, Fintype.card_perm, Fintype.card_fin] at h

private theorem fiberDependence : ObservationalDependence FiberSignature
    (realize FiberSignature fiberReadout (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨2, {0}⟩, 1, Equiv.swap 0 1, ?_⟩
  change chainCell (1 : Perm (Fin 2)) ({0} : Finset (Fin 2)).card ≠
    chainCell (Equiv.swap (0 : Fin 2) 1) ({0} : Finset (Fin 2)).card
  decide

def chain_fiber_cardFamily :
    Registration chain_fiber_cardArena (type_of% @chain_fiber_card) where
  actual := realize FiberSignature fiberReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@chain_fiber_card, fiberBad, fiberRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl fiberRejected
  dependence := fiberDependence

private abbrev CellSignature (offset : ℕ → ℕ) : Signature where
  Params := Σ n : ℕ, Perm (Fin (offset n))
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Fin (offset p.1))
  Anchor := Empty
  finiteAnchor := inferInstance

private def cellReadout (offset : ℕ → ℕ) :
    ∀ (_ : Unit) (p : Σ n : ℕ, Perm (Fin (offset n))), ℕ → Finset (Fin (offset p.1)) :=
  fun _ p => chainCell p.2

private def cellBad (offset : ℕ → ℕ) : Realization (CellSignature offset) :=
  realize _ (fun _ _ _ => (univ.filter fun i => i.val = 0 : Finset _)) (fun e => nomatch e)

private abbrev next (n : ℕ) := n + 1

private theorem firstCell : (univ.filter fun i : Fin 2 => i.val = 0) = {0} := by
  decide

abbrev rank_of_hits_all_chainsArena : Arena where
  signature := CellSignature next
  Law f := ∀ {n : ℕ} {A : Set (Finset (Fin (n+1)))} (_ha : IsAntichain (· ⊆ ·) A),
    (∀ σ : Perm (Fin (n+1)), ∃ r ≤ n+1, f.readout () ⟨n, σ⟩ r ∈ A) ↔
      ∃ r ≤ n+1, ∀ s : Finset (Fin (n+1)), s ∈ A ↔ s.card = r

private theorem rankRejected : ¬ rank_of_hits_all_chainsArena.Law (cellBad next) := by
  intro h
  let A : Set (Finset (Fin 2)) := {{0}}
  have hA : IsAntichain (· ⊆ ·) A := by simp [A]
  have hHits : ∀ σ : Perm (Fin 2),
      ∃ r ≤ 2, (cellBad next).readout () ⟨1, σ⟩ r ∈ A := by
    intro σ
    exact ⟨0, Nat.zero_le _, by
      change (univ.filter fun i : Fin 2 => i.val = 0) ∈ A
      rw [firstCell]
      simp [A]⟩
  obtain ⟨r, _, hRank⟩ := (h (n := 1) hA).mp hHits
  have hr : ({0} : Finset (Fin 2)).card = r := (hRank {0}).mp (by simp [A])
  have hmem : ({1} : Finset (Fin 2)) ∈ A :=
    (hRank {1}).mpr (by simpa using hr)
  exact (by decide : ({1} : Finset (Fin 2)) ∉ A) hmem

private theorem rankDependence : ObservationalDependence (CellSignature next)
    (realize (CellSignature next) (cellReadout next) (fun e => nomatch e)) := by
  rintro ⟨⟩
  exact ⟨⟨0, 1⟩, 0, 1, by decide⟩

def rank_of_hits_all_chainsFamily :
    Registration rank_of_hits_all_chainsArena (type_of% @rank_of_hits_all_chains) where
  actual := realize (CellSignature next) (cellReadout next) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@rank_of_hits_all_chains, cellBad next, rankRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl rankRejected
  dependence := rankDependence

abbrev exact_hit_countArena : Arena where
  signature := CellSignature id
  Law f := ∀ {n : ℕ} (A : Finset (Finset (Fin n)))
    (_ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))),
    (univ.filter fun σ : Perm (Fin n) => ∃ r ≤ n, f.readout () ⟨n, σ⟩ r ∈ A).card =
      ∑ s ∈ A, s.card.factorial * (n-s.card).factorial

private theorem countRejected : ¬ exact_hit_countArena.Law (cellBad id) := by
  intro h
  let A : Finset (Finset (Fin 2)) := {{0}}
  have hA : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 2))) := by simp [A]
  have hEq := h A hA
  rw [filter_true_of_mem, card_univ, Fintype.card_perm, Fintype.card_fin] at hEq
  · norm_num [A] at hEq
  · intro σ _
    exact ⟨0, Nat.zero_le _, by
      change (univ.filter fun i : Fin 2 => i.val = 0) ∈ A
      rw [firstCell]
      simp [A]⟩

private theorem countDependence : ObservationalDependence (CellSignature id)
    (realize (CellSignature id) (cellReadout id) (fun e => nomatch e)) := by
  rintro ⟨⟩
  exact ⟨⟨1, 1⟩, 0, 1, by decide⟩

def exact_hit_countFamily :
    Registration exact_hit_countArena (type_of% @exact_hit_count) where
  actual := realize (CellSignature id) (cellReadout id) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@exact_hit_count, cellBad id, countRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl countRejected
  dependence := countDependence

private abbrev SumParams := Σ R : Type u, Σ _ : Field R, ℕ

private abbrev SumSignature : Signature where
  Params := SumParams.{u}
  State p := Finset (Fin (p.2.2 + 1)) → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def sumReadout : ∀ (_ : Unit) (p : SumParams.{u}),
    (Finset (Fin (p.2.2 + 1)) → p.1) → p.1 :=
  fun _ p f => letI : Field p.1 := p.2.1; ∑ U, f U

private def sumBad : Realization SumSignature.{u} :=
  realize _ (fun _ p _ => letI : Field p.1 := p.2.1; 1) (fun e => nomatch e)

abbrev weightedWalsh_inverse_plateauArena : Arena where
  signature := SumSignature.{u}
  Law f := ∀ {R : Type u} [field : Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (a b t : R) (_hb : 0 < b) (_hab : b ≤ a)
    (w : Fin (n+1) → R) (_hw : ∀ i, a ≤ w i) (p M : ℕ) (_hMpos : 0 < M)
    (_hM : ∀ k ≤ n+1, k % 2 = p → (n+1).choose k ≤ M),
    (f.readout () ⟨R, field, n⟩ (fun U =>
        (if U.card % 2 = p then pairParity a b (signedShift t w U)
          else -pairParity a b (signedShift t w U)) + discardTent a b (signedShift t w U)) =
      (M : R)*b) ↔
    ∃ r ≤ n+1, (r % 2 = p) ∧ (n+1).choose r = M ∧
      (∀ U : Finset (Fin (n+1)),
        (U.card % 2 = p ∧ 0 < pairParity a b (signedShift t w U)) ↔ U.card = r) ∧
      ∀ U : Finset (Fin (n+1)), U.card = r → |signedShift t w U| ≤ a

private local instance : IsStrictOrderedRing (ULift.{u} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)

private theorem sumRejected : ¬ weightedWalsh_inverse_plateauArena.{u}.Law sumBad.{u} := by
  intro h
  have hh := h (R := ULift.{u} ℚ) (n := 0) 1 1 5 (by decide) le_rfl
    (fun _ => 1) (fun _ => le_rfl) 0 1 (by decide)
    (fun k hk hp => by
      obtain rfl : k = 0 := by omega
      simp)
  obtain ⟨r, hr, hp, _, _, hWindow⟩ := hh.mp (by simp [sumBad, realize])
  have hr0 : r = 0 := by omega
  have h := le_trans (le_abs_self _) (hWindow ∅ (by simp [hr0]))
  have hShift : signedShift (5 : ULift.{u} ℚ) (fun _ : Fin (0+1) => 1) ∅ = 5 - 1 := by
    simp [signedShift]
  rw [hShift] at h
  change (5 : ℚ) - 1 ≤ 1 at h
  norm_num at h

private theorem sumDependence : ObservationalDependence SumSignature.{u}
    (realize SumSignature.{u} sumReadout (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, inferInstance, 0⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  simp [sumReadout, realize, Fintype.card_finset]

def weightedWalsh_inverse_plateauFamily : Registration weightedWalsh_inverse_plateauArena.{u}
    (type_of% @weightedWalsh_inverse_plateau.{u}) where
  actual := realize SumSignature.{u} sumReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@weightedWalsh_inverse_plateau.{u}, sumBad, sumRejected⟩
  sensitivity := oneRole _ _ _ rfl rfl sumRejected
  dependence := sumDependence

def chain_fiber_cardRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chain_fiber_card) (Realization FiberSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.chain_fiber_card.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.chain_fiber_cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chain_fiber_cardArena⟩
  objectArena := .source ⟨chain_fiber_cardArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chain_fiber_cardArena ⟨chain_fiber_cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FiberSignature fiberReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def rank_of_hits_all_chainsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_of_hits_all_chains) (Realization (CellSignature next)) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.rank_of_hits_all_chains.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.rank_of_hits_all_chainsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rank_of_hits_all_chainsArena⟩
  objectArena := .source ⟨rank_of_hits_all_chainsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rank_of_hits_all_chainsArena ⟨rank_of_hits_all_chainsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (CellSignature next) (cellReadout next) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "arg", "body", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def exact_hit_countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_hit_count) (Realization (CellSignature id)) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.exact_hit_count.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.exact_hit_countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exact_hit_countArena⟩
  objectArena := .source ⟨exact_hit_countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exact_hit_countArena ⟨exact_hit_countFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (CellSignature id) (cellReadout id) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg", "body", "fn",
        "fn", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def weightedWalsh_inverse_plateauRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weightedWalsh_inverse_plateau.{u}) (Realization SumSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.weightedWalsh_inverse_plateau.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity.weightedWalsh_inverse_plateauFamily
  realizationSource := none
  generated := false
  arena := .source ⟨weightedWalsh_inverse_plateauArena.{u}⟩
  objectArena := .source ⟨weightedWalsh_inverse_plateauArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightedWalsh_inverse_plateauArena.{u} ⟨weightedWalsh_inverse_plateauFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SumSignature.{u} sumReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
