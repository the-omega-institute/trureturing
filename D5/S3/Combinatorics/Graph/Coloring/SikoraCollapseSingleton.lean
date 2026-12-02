/- GID: D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseSingleton
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/SikoraCollapseSingleton
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adding singleton parts extends a bounded nonzero coefficient of the collapsed polynomial. -/

import D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseTransfer
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.WithBot

/-!
# Adding singleton parts to the collapse polynomial
-/

namespace D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseSingleton

namespace JoinCoefficient

open scoped BigOperators

variable {V R : Type*} [CommRing R]

/-- Extend the old exponents by assigning the new vertex exponent `n`. -/
private theorem coeff_optionEquivLeft (Q : MvPolynomial (Option V) R) (a : V →₀ ℕ) (n : ℕ) :
    ((MvPolynomial.optionEquivLeft R V Q).coeff n).coeff a = Q.coeff (a.optionElim n) :=
  MvPolynomial.optionEquivLeft_coeff_coeff R Q n a

private theorem optionEquivLeft_rename_some (P : MvPolynomial V R) :
    MvPolynomial.optionEquivLeft R V (MvPolynomial.rename some P) = Polynomial.C P := by
  have h : (MvPolynomial.optionEquivLeft R V).toAlgHom.comp (MvPolynomial.rename some) =
      (Polynomial.CAlgHom : MvPolynomial V R →ₐ[R] Polynomial (MvPolynomial V R)) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp
  exact DFunLike.congr_fun h P

private theorem coeff_prod_X_sub_C_card (c : V → R) (s : Finset V) :
    (∏ v ∈ s, (Polynomial.X - Polynomial.C (c v))).coeff s.card = 1 := by
  simpa [Polynomial.coeff_sub] using
    (Polynomial.coeff_prod_of_natDegree_le (s := s)
      (fun v => Polynomial.X - Polynomial.C (c v)) 1
      (fun v _ => Polynomial.natDegree_X_sub_C_le (c v)))

variable [Fintype V]

/-- Adjoin one new variable and the factor for each edge from it to an old vertex. -/
private noncomputable def join (P : MvPolynomial V R) : MvPolynomial (Option V) R :=
  MvPolynomial.rename some P *
    ∏ v : V, (MvPolynomial.X none - MvPolynomial.X (some v))

/-- Taking the coefficient at the number of old vertices in the new variable recovers
the entire original polynomial. -/
private theorem coeff_newVariable_join (P : MvPolynomial V R) :
    (MvPolynomial.optionEquivLeft R V (join P)).coeff (Fintype.card V) = P := by
  simp only [join, map_mul, map_prod, map_sub, MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some, optionEquivLeft_rename_some, Polynomial.coeff_C_mul]
  rw [← Finset.card_univ, coeff_prod_X_sub_C_card, mul_one]

/-- The joined polynomial has the original coefficient at the extended exponent vector. -/
private theorem coeff_join (P : MvPolynomial V R) (a : V →₀ ℕ) :
    (join P).coeff (a.optionElim (Fintype.card V)) = P.coeff a := by
  rw [← coeff_optionEquivLeft, coeff_newVariable_join]

/-- A nonzero coefficient whose exponents are at most `D` survives the join at the same
cap whenever the number of old vertices is at most `D`. -/
private theorem coeff_join_at_cap (P : MvPolynomial V R) (a : V →₀ ℕ) {D : ℕ}
    (ha : ∀ v, a v ≤ D) (hcard : Fintype.card V ≤ D) (hcoeff : P.coeff a ≠ 0) :
    (join P).coeff (a.optionElim (Fintype.card V)) ≠ 0 ∧
      ∀ v, a.optionElim (Fintype.card V) v ≤ D := by
  refine ⟨by rwa [coeff_join], ?_⟩
  intro v
  cases v with
  | none => simpa using hcard
  | some v => simpa using ha v

end JoinCoefficient

section CollapseSingleton

open scoped BigOperators
open MvPolynomial SikoraCollapseTransfer

variable {I : Type*}

/-- Extend the sizes by a singleton at the new bottom index. -/
private def extend (m : I → ℕ) : Option I → ℕ
  | none => 1
  | some i => m i

@[simp] private theorem extend_none (m : I → ℕ) : extend m none = 1 := rfl

@[simp] private theorem extend_some (m : I → ℕ) (i : I) : extend m (some i) = m i := rfl

/-- The bottom-first order on the Option carrier. -/
scoped instance optionLinearOrder {J : Type*} [LinearOrder J] : LinearOrder (Option J) :=
  WithBot.linearOrder

@[simp] private theorem none_lt_some [LinearOrder I] (i : I) :
    @LT.lt (Option I) optionLinearOrder.toLT none (some i) :=
  WithBot.bot_lt_coe i

@[simp] private theorem not_lt_none [LinearOrder I] (i : Option I) :
    ¬ @LT.lt (Option I) optionLinearOrder.toLT i none :=
  WithBot.not_lt_bot (α := I) i

@[simp] private theorem some_lt_some [LinearOrder I] (i j : I) :
    @LT.lt (Option I) optionLinearOrder.toLT (some i) (some j) ↔ i < j :=
  WithBot.coe_lt_coe

variable [Fintype I] [LinearOrder I]

/-- Split the collapsed polynomial into its old factors and the factors incident to the singleton. -/
private theorem collapsed_extend (m : I → ℕ) :
    collapsed (I := Option I) (extend m) = rename some (collapsed m) *
      ∏ i : I, (X none - X (some i)) := by
  classical
  let old : (I × I) ↪ (Option I × Option I) :=
    ⟨fun p => (some p.1, some p.2), by
      intro p q h
      exact Prod.ext (Option.some.inj (congrArg Prod.fst h))
        (Option.some.inj (congrArg Prod.snd h))⟩
  let cross : I ↪ (Option I × Option I) :=
    ⟨fun i => (none, some i), fun _ _ h => Option.some.inj (congrArg Prod.snd h)⟩
  have old_apply (p : I × I) : old p = (some p.1, some p.2) := rfl
  have cross_apply (i : I) : cross i = (none, some i) := rfl
  have hsplit : (upperPairs : Finset (Option I × Option I)) =
      upperPairs.map old ∪ Finset.univ.map cross := by
    ext ⟨a, b⟩
    cases a <;> cases b <;>
      simp [upperPairs, Finset.mem_map, old_apply, cross_apply]
  have hdisjoint : Disjoint (upperPairs.map old) (Finset.univ.map cross) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hq
    have h := congrArg Prod.fst (ha.trans hb.symm)
    change (some a.1 : Option I) = none at h
    cases h
  unfold collapsed
  rw [hsplit, Finset.prod_union hdisjoint, Finset.prod_map, Finset.prod_map]
  simp [old_apply, cross_apply, map_prod]

/-- At the new exponent `card I`, a bounded nonzero coefficient survives at the same cap. -/
private theorem coeff_extend_at_cap (m : I → ℕ) (a : I →₀ ℕ) {D : ℕ}
    (ha : ∀ i, a i ≤ D) (hcard : Fintype.card I ≤ D)
    (hcoeff : (collapsed m).coeff a ≠ 0) :
    (collapsed (I := Option I) (extend m)).coeff
      (a.optionElim (Fintype.card I)) ≠ 0 ∧
      ∀ i, a.optionElim (Fintype.card I) i ≤ D := by
  rw [collapsed_extend]
  exact JoinCoefficient.coeff_join_at_cap (collapsed m) a ha hcard hcoeff

/-- The ordered part indices after inserting `k` singletons at the bottom. -/
def Parts (I : Type*) : ℕ → Type _
  | 0 => I
  | k + 1 => Option (Parts I k)

instance partsFintype : (k : ℕ) → Fintype (Parts I k)
  | 0 => ‹Fintype I›
  | k + 1 =>
    letI := partsFintype k
    inferInstanceAs (Fintype (Option (Parts I k)))

instance partsLinearOrder : (k : ℕ) → LinearOrder (Parts I k)
  | 0 => ‹LinearOrder I›
  | k + 1 =>
    letI := partsLinearOrder k
    optionLinearOrder

omit [LinearOrder I] in
@[simp] theorem card_parts (k : ℕ) : Fintype.card (Parts I k) = Fintype.card I + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Option (Parts I k)) = Fintype.card I + (k + 1)
    rw [Fintype.card_option, ih, Nat.add_assoc]

/-- Iterate the size extension on the actual part indices. -/
def extendSizes (m : I → ℕ) : (k : ℕ) → Parts I k → ℕ
  | 0 => m
  | k + 1 => extend (extendSizes m k)

/-- Each new exponent is the number of parts present just before its insertion. -/
noncomputable def extendExponents (a : I →₀ ℕ) : (k : ℕ) → Parts I k →₀ ℕ
  | 0 => a
  | k + 1 => (extendExponents a k).optionElim (Fintype.card (Parts I k))

/-- Keep the same cap throughout all insertions. In particular one can take
`D = Fintype.card I + k - 1` from the start. -/
theorem coeff_extendSizes_at_cap (m : I → ℕ) (a : I →₀ ℕ) {k D : ℕ}
    (hD : Fintype.card I + k - 1 ≤ D) (ha : ∀ i, a i ≤ D)
    (hcoeff : (collapsed m).coeff a ≠ 0) :
    (collapsed (extendSizes m k)).coeff (extendExponents a k) ≠ 0 ∧
      ∀ i, extendExponents a k i ≤ D := by
  induction k with
  | zero => exact ⟨hcoeff, ha⟩
  | succ k ih =>
    obtain ⟨hprev, hbound⟩ := ih (by omega)
    have hcard : Fintype.card (Parts I k) ≤ D := by
      rw [card_parts]
      omega
    exact coeff_extend_at_cap (extendSizes m k) (extendExponents a k) hbound hcard hprev

private def sumFinSuccEquiv (k : ℕ) : (I ⊕ Fin (k + 1)) ≃ Option (I ⊕ Fin k) where
  toFun
    | .inl i => some (.inl i)
    | .inr j => Fin.lastCases none (fun j => some (.inr j)) j
  invFun
    | none => .inr (Fin.last k)
    | some (.inl i) => .inl i
    | some (.inr j) => .inr j.castSucc
  left_inv := by
    rintro (i | j)
    · rfl
    · cases j using Fin.lastCases <;> simp
  right_inv := by
    rintro (_ | (i | j))
    · simp
    · rfl
    · simp

/-- Label original parts by `I` and singletons by their insertion order. -/
def partEquiv : (k : ℕ) → (I ⊕ Fin k) ≃ Parts I k
  | 0 => Equiv.sumEmpty I (Fin 0)
  | k + 1 => (sumFinSuccEquiv k).trans (partEquiv k).optionCongr

omit [Fintype I] [LinearOrder I] in
private theorem partEquiv_last (k : ℕ) :
    (partEquiv (I := I) (k + 1) (.inr (Fin.last k)) : Option (Parts I k)) = none := by
  change Option.map (partEquiv k) (Fin.lastCases none (fun j => some (.inr j)) (Fin.last k)) = none
  rw [Fin.lastCases_last]
  rfl

omit [Fintype I] [LinearOrder I] in
private theorem partEquiv_castSucc (k : ℕ) (j : Fin k) :
    (partEquiv (k + 1) (.inr j.castSucc) : Option (Parts I k)) =
      some (partEquiv k (.inr j)) := by
  change Option.map (partEquiv k) (Fin.lastCases none (fun i => some (.inr i)) j.castSucc) = _
  rw [Fin.lastCases_castSucc]
  rfl

omit [Fintype I] [LinearOrder I] in
theorem extendSizes_original (m : I → ℕ) (k : ℕ) (i : I) :
    extendSizes m k (partEquiv k (.inl i)) = m i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

omit [Fintype I] [LinearOrder I] in
theorem extendSizes_singleton (m : I → ℕ) (k : ℕ) (j : Fin k) :
    extendSizes m k (partEquiv k (.inr j)) = 1 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    change extend (extendSizes m k) (partEquiv (k + 1) (.inr j)) = 1
    cases j using Fin.lastCases with
    | last => rw [partEquiv_last, extend_none]
    | cast j => rw [partEquiv_castSucc, extend_some, ih]

omit [Fintype I] [LinearOrder I] in
theorem extendSizes_pos (m : I → ℕ) (hm : ∀ i, 0 < m i) (k : ℕ) (p : Parts I k) :
    0 < extendSizes m k p := by
  obtain ⟨i | j, rfl⟩ := (partEquiv k).surjective p
  · rw [extendSizes_original]
    exact hm i
  · rw [extendSizes_singleton]
    exact Nat.one_pos

end CollapseSingleton

end D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseSingleton
