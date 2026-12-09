/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/GlobalDecorations
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Global Decorations for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.BlockChoices

set_option autoImplicit false

open Equiv Equiv.Perm Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

section Fixed
variable {P A : Type}

private def principalSubtypeEquiv (r : P → ℕ) (k : A → ℕ) (ell : ℕ) :
    (∀ l, BlockPerm r k ell l) ≃
      {p : ∀ l, Perm (Fin (blockSize r k ell l)) //
        ∀ x : P, IsAnchored (p (some (.inl x)))} where
  toFun p := ⟨fun
    | none => p none
    | some (.inl x) => (p (some (.inl x))).val
    | some (.inr j) => p (some (.inr j)),
    fun x => (p (some (.inl x))).prop⟩
  invFun p
    | none => p.val none
    | some (.inl x) => ⟨p.val (some (.inl x)), p.prop x⟩
    | some (.inr j) => p.val (some (.inr j))
  left_inv p := by funext l; rcases l with _ | (_ | _) <;> rfl
  right_inv p := by apply Subtype.ext; funext l; rcases l with _ | (_ | _) <;> rfl

/-- The one global permutation preserves the letter assignment. Its split
on an active principal block must have the required least-letter two-cycle. -/
abbrev GlobalPerm (r : P → ℕ) (k : A → ℕ) (ell : ℕ) {n : ℕ}
    (a : Assignments (blockSize r k ell) n) :=
  {σ : {σ : Perm (Fin n) // ∀ x, a.val (σ x) = a.val x} //
    ∀ x : P, IsAnchored ((blockPermEquiv a).symm σ (some (.inl x)))}

/-- Join the local actions and recover them by restricting the global action. -/
noncomputable def globalPermEquiv (r : P → ℕ) (k : A → ℕ) (ell : ℕ) {n : ℕ}
    (a : Assignments (blockSize r k ell) n) :
    (∀ l, BlockPerm r k ell l) ≃ GlobalPerm r k ell a :=
  (principalSubtypeEquiv r k ell).trans
    ((blockPermEquiv a).subtypeEquiv (fun p => by
      rw [(blockPermEquiv a).symm_apply_apply p]))

/-- Reconstruction of the direct two-cycle condition on the least global letter. -/
theorem global_anchor {r : P → ℕ} {k : A → ℕ} {ell n : ℕ}
    {a : Assignments (blockSize r k ell) n} (σ : GlobalPerm r k ell a) (x : P) :
    let i := ((orderedFiber (blockSize r k ell) a (some (.inl x))) (0 : Fin (r x + 2))).val
    σ.val.val i ≠ i ∧ σ.val.val (σ.val.val i) = i := by
  let l : BlockLabel P A := some (.inl x)
  let e := orderedFiber (blockSize r k ell) a l
  let p := (blockPermEquiv a).symm σ.val l
  have hp : IsAnchored p := σ.prop x
  have h (j : Fin (r x + 2)) : (e (p j)).val = σ.val.val (e j).val := by
    unfold p blockPermEquiv
    simp [Equiv.permCongr_def, Function.comp_def, e]
  let z : Fin (r x + 2) := 0
  change σ.val.val (e z).val ≠ (e z).val ∧
    σ.val.val (σ.val.val (e z).val) = (e z).val
  constructor
  · rw [← h]
    exact fun he => hp.1 (e.injective (Subtype.ext he))
  · calc
      σ.val.val (σ.val.val (e z).val) = σ.val.val (e (p z)).val :=
        congrArg (fun i => σ.val.val i) (h z).symm
      _ = (e (p (p z))).val := (h (p z)).symm
      _ = (e z).val := congrArg (fun i : Fin (r x + 2) => (e i).val) hp.2

noncomputable instance (r : P → ℕ) (k : A → ℕ) (ell : ℕ) {n : ℕ}
    [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]
    (a : Assignments (blockSize r k ell) n) :
    Fintype (GlobalPerm r k ell a) :=
  Fintype.ofEquiv _ (globalPermEquiv r k ell a)

abbrev FixedDecorations (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ) :=
  Σ a : Assignments (blockSize r k ell) n,
    Σ σ : GlobalPerm r k ell a,
      ∀ l, BlockChoices r k v ell l ((globalPermEquiv r k ell a).symm σ l)

noncomputable def fixedStat [Fintype P] [Fintype A] (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ)
    (d : FixedDecorations r k v ell n) : ℕ :=
  ∑ l, blockStat r k v ell l ((globalPermEquiv r k ell d.1).symm d.2.1 l) (d.2.2 l)

noncomputable def fixedDecorationsEquiv (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ) :
    (Assignments (blockSize r k ell) n × BlockDecorations r k v ell) ≃
      FixedDecorations r k v ell n :=
  (Equiv.sigmaEquivProd _ _).symm.trans <| Equiv.sigmaCongrRight fun a =>
    (globalPermEquiv r k ell a).sigmaCongr
      (fun p => Equiv.cast (congrArg
        (fun q => ∀ l, BlockChoices r k v ell l (q l))
        ((globalPermEquiv r k ell a).symm_apply_apply p).symm))

variable [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]

omit [DecidableEq P] [DecidableEq A] in
private theorem blockDecorationsStat_cast (r : P → ℕ) (k v : A → ℕ) (ell : ℕ)
    {p q : ∀ l, BlockPerm r k ell l} (h : p = q) (d : ∀ l, BlockChoices r k v ell l (p l)) :
    blockDecorationsStat r k v ell
      ⟨q, Equiv.cast (congrArg (fun t => ∀ l, BlockChoices r k v ell l (t l)) h) d⟩ =
        blockDecorationsStat r k v ell ⟨p, d⟩ := by
  subst q
  rfl

theorem fixedDecorations_poly (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ) :
    (∑ d : FixedDecorations r k v ell n, (X : ℚ[X]) ^ fixedStat r k v ell n d) =
      assembledSum r k v ell n := by
  classical
  rw [← Fintype.sum_equiv (fixedDecorationsEquiv r k v ell n)
    (fun d => X ^ blockDecorationsStat r k v ell d.2) _ (fun d => by
      rcases d with ⟨a, p, d⟩
      congr 1
      exact (blockDecorationsStat_cast r k v ell
        ((globalPermEquiv r k ell a).symm_apply_apply p).symm d).symm)]
  rw [Fintype.sum_prod_type, assembledSum]
  simp only [blockDecorations_poly]

end Fixed

end ThawinrakRegroup
