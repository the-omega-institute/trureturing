/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/SquarefreeValues
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/SquarefreeValues
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Factorial-normalized squarefree coefficients of symmetric polynomials. -/

module

public import OmegaBuild.Commands
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Field

/-!
Factorial-normalized squarefree coefficients of products of complete homogeneous polynomials.
-/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace Omega.SquarefreeValues

variable {σ : Type*} [DecidableEq σ]

/-- Exponents of the squarefree product over a finite set of variables. -/
def squarefree (S : Finset σ) : σ →₀ ℕ := Multiset.toFinsupp S.val

/-- The squarefree coefficient, divided by the degree factorial, on all variable subsets. -/
def HasValue (p : MvPolynomial σ ℚ) (d : ℕ) (c : ℚ) : Prop :=
  ∀ S : Finset σ, p.coeff (squarefree S) = if S.card = d then (d.factorial : ℚ) * c else 0

private theorem squarefree_apply (S : Finset σ) (x : σ) :
    squarefree S x = if x ∈ S then 1 else 0 := by
  rw [squarefree, Multiset.toFinsupp_apply]
  by_cases h : x ∈ S
  · exact (Multiset.count_eq_one_of_mem S.nodup h).trans (ite_eq_left h).symm
  · exact (Multiset.count_eq_zero_of_notMem h).trans (ite_eq_right h).symm

private theorem squarefree_injective : Function.Injective (squarefree (σ := σ)) := by
  intro T U h
  exact Finset.val_injective (Multiset.toFinsupp.injective h)

private theorem squarefree_split (S T : Finset σ) (hT : T ⊆ S) :
    squarefree T + squarefree (S \ T) = squarefree S := by
  ext x
  simp only [Finsupp.add_apply, squarefree_apply, mem_sdiff]
  by_cases hx : x ∈ T
  · simp [hx, hT hx]
  · simp [hx]

private theorem exists_squarefree_split {S : Finset σ} {a b : σ →₀ ℕ}
    (h : a + b = squarefree S) :
    ∃ T ⊆ S, a = squarefree T ∧ b = squarefree (S \ T) := by
  have ha : Finsupp.toMultiset a ≤ S.val := by
    have h' := congrArg Finsupp.toMultiset h
    rw [Finsupp.toMultiset_add, squarefree, Multiset.toFinsupp_toMultiset] at h'
    rw [← h']
    exact le_self_add
  let T : Finset σ := ⟨Finsupp.toMultiset a, Multiset.nodup_of_le ha S.nodup⟩
  have hT : T ⊆ S := fun x hx => Multiset.mem_of_le ha hx
  have haT : a = squarefree T := (Finsupp.toMultiset_toFinsupp _).symm
  refine ⟨T, hT, haT, ?_⟩
  apply add_left_cancel (a := a)
  rw [h, haT, squarefree_split S T hT]

private theorem coeff_mul_squarefree (p q : MvPolynomial σ ℚ) (S : Finset σ) :
    (p * q).coeff (squarefree S) =
      ∑ T ∈ S.powerset, p.coeff (squarefree T) * q.coeff (squarefree (S \ T)) := by
  classical
  rw [MvPolynomial.coeff_mul]
  symm
  refine Finset.sum_bij (fun T _ => (squarefree T, squarefree (S \ T))) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_antidiagonal.mpr (squarefree_split S T (mem_powerset.mp hT))
  · intro T _ U _ h
    exact squarefree_injective (congrArg Prod.fst h)
  · rintro ⟨a, b⟩ hab
    obtain ⟨T, hT, rfl, rfl⟩ := exists_squarefree_split (Finset.mem_antidiagonal.mp hab)
    exact ⟨T, mem_powerset.mpr hT, rfl⟩
  · intros
    rfl

theorem HasValue.one : HasValue (1 : MvPolynomial σ ℚ) 0 1 := by
  intro S
  rw [MvPolynomial.coeff_one]
  have h : (0 : σ →₀ ℕ) = squarefree S ↔ S.card = 0 := by
    change squarefree ∅ = squarefree S ↔ S.card = 0
    simp [squarefree_injective.eq_iff, eq_comm (a := (∅ : Finset σ))]
  simp [h]

theorem HasValue.mul {p q : MvPolynomial σ ℚ} {a b : ℕ} {x y : ℚ}
    (hp : HasValue p a x) (hq : HasValue q b y) : HasValue (p * q) (a+b) (x*y) := by
  intro S
  rw [coeff_mul_squarefree]
  unfold HasValue at hp hq
  simp_rw [hp, hq]
  have hchoose : ((a+b).choose a : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ) =
      ((a+b).factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial b a
    rw [Nat.add_comm b a, Nat.mul_right_comm] at h
    exact_mod_cast h
  by_cases hs : S.card = a + b
  · rw [ite_eq_left hs]
    calc
      _ = ∑ T ∈ S.powerset, if T.card = a then
          ((a.factorial : ℚ) * x) * ((b.factorial : ℚ) * y) else 0 := by
        refine sum_congr rfl fun T hT => ?_
        rw [card_sdiff_of_subset (mem_powerset.mp hT), hs]
        split
        · rename_i ha
          rw [ite_eq_left (by omega)]
        · simp
      _ = ((S.card.choose a : ℕ) : ℚ) * (((a.factorial : ℚ) * x) * ((b.factorial : ℚ) * y)) := by
        rw [← sum_filter]
        have hf : S.powerset.filter (fun T => T.card = a) = S.powersetCard a := by
          ext T
          simp [mem_powersetCard]
        rw [hf, sum_const, card_powersetCard, nsmul_eq_mul]
      _ = ((a+b).factorial : ℚ) * (x*y) := by
        rw [hs, ← hchoose]
        ac_rfl
  · rw [ite_eq_right hs]
    apply sum_eq_zero
    intro T hT
    by_cases hTa : T.card = a
    · rw [ite_eq_left hTa, ite_eq_right, mul_zero]
      intro hh
      have hsub := card_le_card (mem_powerset.mp hT)
      rw [card_sdiff_of_subset (mem_powerset.mp hT)] at hh
      omega
    · simp [hTa]

theorem HasValue.prod {ι : Type*} (I : Finset ι) (p : ι → MvPolynomial σ ℚ)
    (d : ι → ℕ) (c : ι → ℚ) (h : ∀ i, HasValue (p i) (d i) (c i)) :
    HasValue (∏ i ∈ I, p i) (∑ i ∈ I, d i) (∏ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (HasValue.one (σ := σ))
  | insert i I hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact (h i).mul ih

private theorem multiset_X_eq_monomial (m : Multiset σ) :
    (m.map (MvPolynomial.X (R := ℚ))).prod = MvPolynomial.monomial (Multiset.toFinsupp m) 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | cons i m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem coeff_hsymm [Fintype σ] (n : ℕ) (S : Finset σ) :
    (MvPolynomial.hsymm σ ℚ n).coeff (squarefree S) = if S.card = n then 1 else 0 := by
  classical
  have heq (m : Sym σ n) : Multiset.toFinsupp m.val = squarefree S ↔ m.val = S.val :=
    Multiset.toFinsupp.injective.eq_iff
  simp only [MvPolynomial.hsymm, multiset_X_eq_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, heq]
  by_cases hs : S.card = n
  · rw [ite_eq_left hs]
    let m : Sym σ n := ⟨S.val, hs⟩
    rw [Finset.sum_eq_single m]
    · simp [m]
    · intro b _ hbm
      exact ite_eq_right (fun h => hbm (Subtype.ext h))
    · simp
  · rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro b _
    refine ite_eq_right ?_
    intro h
    have hc := b.property
    rw [h] at hc
    exact hs hc

theorem hasValue_hsymm [Fintype σ] (n : ℕ) :
    HasValue (MvPolynomial.hsymm σ ℚ n) n ((n.factorial : ℚ)⁻¹) := by
  intro S
  rw [coeff_hsymm]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ h]

end Omega.SquarefreeValues
