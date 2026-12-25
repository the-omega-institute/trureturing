/- GID: D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Valuations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Valuations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Additive valuations, deletion bounds, bisection, matching, and perturbation. -/

import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Envy-free allocation after deleting any two goods

Ashuri, Gkatzelis and Sgouritsa, arXiv:2412.00254v2, Theorem 3.1
and Section 4. The additive extremal argument follows AlyciaBHZ's
Lean4Human 9CBB discussion (CC BY 4.0):
https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7944571671
The Lean formalization and proof decomposition were developed for 9CBB.
-/

namespace D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

section
/-- The bundle of agent `i` under a complete allocation `A`, which gives every good to exactly
one agent. -/
def allocBundle {n m : ℕ} (A : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => A g = i)

/-- The additive value of a set `S` of goods for agent `i`. -/
def goodsValue {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, v i g

/-- Envy-freeness up to one good (Definition 2.1 with `ρ = 1`): for every pair of agents
`i, j` with a nonempty bundle for `j`, some good of `j` can be removed so that `i` no longer
envies the rest. -/
def IsEF1 {n m : ℕ} (v : Fin n → Fin m → ℝ) (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, (allocBundle A j).Nonempty →
    ∃ g ∈ allocBundle A j,
      goodsValue v i (allocBundle A j \ {g}) ≤ goodsValue v i (allocBundle A i)

/-- Envy-freeness up to any `k` goods (Definition 2.1 with `ρ = 1`): for every pair of agents
`i, j` and every set `D` of `min k |A_j|` goods of `j`, possibly of value zero to `i`, agent `i`
values her own bundle at least as much as the rest of the bundle of `j`. For `k = 1` this is
EFX. -/
def IsEFkX {n m : ℕ} (k : ℕ) (v : Fin n → Fin m → ℝ) (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, ∀ D ⊆ allocBundle A j, D.card = min k (allocBundle A j).card →
    goodsValue v i (allocBundle A j \ D) ≤ goodsValue v i (allocBundle A i)

/-- Every instance with between one and four agents and nonnegative additive valuations has an
EF2X allocation. -/
def EF2XExistence : Prop :=
  ∀ n m : ℕ, 0 < n → n ≤ 4 → ∀ v : Fin n → Fin m → ℝ, (∀ i g, 0 ≤ v i g) →
    ∃ A : Fin m → Fin n, IsEFkX 2 v A
end


section
namespace Construction

open Finset
variable {G : Type}

def value (u : G → ℝ) (S : Finset G) : ℝ := ∑ g ∈ S, u g

def subbundles (k : Nat) (S : Finset G) : Finset (Finset G) :=
  S.powerset.filter fun T => T.card ≤ S.card - k

private theorem mem_subbundles {k : Nat} {S T : Finset G} :
    T ∈ subbundles k S ↔ T ⊆ S ∧ T.card ≤ S.card - k := by
  simp [subbundles]

private theorem empty_mem (k : Nat) (S : Finset G) : ∅ ∈ subbundles k S :=
  mem_subbundles.mpr ⟨empty_subset _, by simp⟩

noncomputable def trim (k : Nat) (u : G → ℝ) (S : Finset G) : ℝ :=
  (subbundles k S).sup' ⟨∅, empty_mem k S⟩ (value u)

theorem trim_le_iff {k : Nat} {u : G → ℝ} {S : Finset G} {a : ℝ} :
    trim k u S ≤ a ↔ ∀ T ⊆ S, T.card ≤ S.card - k → value u T ≤ a := by
  constructor
  · intro h T hT hc
    have hm : T ∈ subbundles k S := mem_subbundles.mpr ⟨hT, hc⟩
    exact (le_sup' (value u) hm).trans h
  · intro h
    exact Finset.sup'_le _ _ (fun T hm => h T (mem_subbundles.mp hm).1 (mem_subbundles.mp hm).2)

theorem value_le_trim {k : Nat} {u : G → ℝ} {S T : Finset G}
    (h : T ⊆ S) (hc : T.card ≤ S.card - k) : value u T ≤ trim k u S :=
  le_sup' (value u) (mem_subbundles.mpr ⟨h, hc⟩)

private theorem trim_possesses {k : Nat} {u : G → ℝ} {S : Finset G} :
    ∃ T ⊆ S, T.card ≤ S.card - k ∧ trim k u S = value u T := by
  unfold trim
  obtain ⟨T, hT, he⟩ := exists_mem_eq_sup' ⟨∅, empty_mem k S⟩ (value u)
  exact ⟨T, (mem_subbundles.mp hT).1, (mem_subbundles.mp hT).2, he⟩

theorem value_mono {u : G → ℝ} (hn : ∀ g, 0 ≤ u g) {S T : Finset G} (h : S ⊆ T) :
    value u S ≤ value u T :=
  sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hn g)

theorem value_nonneg {u : G → ℝ} (hn : ∀ g, 0 ≤ u g) (S : Finset G) :
    0 ≤ value u S := sum_nonneg (fun g _ => hn g)

theorem trim_le_full {k : Nat} {u : G → ℝ} (hn : ∀ g, 0 ≤ u g) (S : Finset G) :
    trim k u S ≤ value u S := trim_le_iff.mpr (fun _ h _ => value_mono hn h)

private theorem trim_nonneg (k : Nat) (u : G → ℝ) (S : Finset G) : 0 ≤ trim k u S := by
  simpa only [value, sum_empty] using
    (value_le_trim (u := u) (k := k) (empty_subset S) (by simp))

theorem trim_mono {k : Nat} {u : G → ℝ} {S T : Finset G} (h : S ⊆ T) :
    trim k u S ≤ trim k u T :=
  trim_le_iff.mpr (fun _ hU hc =>
    value_le_trim (hU.trans h) (hc.trans (Nat.sub_le_sub_right (card_le_card h) k)))

theorem trim_delete_antitone {k l : Nat} {u : G → ℝ} {S : Finset G} (h : k ≤ l) :
    trim l u S ≤ trim k u S :=
  trim_le_iff.mpr (fun _ hU hc => value_le_trim hU (hc.trans (Nat.sub_le_sub_left h _)))

theorem trim_small {k : Nat} {u : G → ℝ} {S : Finset G} (h : S.card ≤ k) :
    trim k u S = 0 := by
  apply le_antisymm _ (trim_nonneg k u S)
  apply trim_le_iff.mpr
  intro T _ hc
  have hT : T = ∅ := card_eq_zero.mp (by omega)
  simp [hT, value]

variable [DecidableEq G]

theorem trim_erase_le {k : Nat} {u : G → ℝ} {S : Finset G} {g : G} (hg : g ∈ S) :
    trim k u (S.erase g) ≤ trim (k + 1) u S := by
  apply trim_le_iff.mpr
  intro T hT hc
  apply value_le_trim (hT.trans (erase_subset g S))
  have hs := card_erase_of_mem hg
  omega

theorem trim_erase_min {k : Nat} {u : G → ℝ} {S : Finset G} {g : G}
    (hg : g ∈ S) (hmin : ∀ j ∈ S, u g ≤ u j) :
    trim k u (S.erase g) = trim (k + 1) u S := by
  refine le_antisymm (trim_erase_le hg) ?_
  apply trim_le_iff.mpr
  intro T hT hc
  have hs := card_erase_of_mem hg
  by_cases ht : g ∈ T
  · have hlt : T.card < S.card := by
      have hpos : 0 < T.card := card_pos.mpr ⟨g, ht⟩
      omega
    obtain ⟨j, hj, hjT⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hjg : j ≠ g := fun e => hjT (e ▸ ht)
    have hsub : insert j (T.erase g) ⊆ S.erase g := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_erase.mpr ⟨hjg, hj⟩
      · exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hT (mem_erase.mp hx).2⟩
    have hcard : (insert j (T.erase g)).card = T.card := by
      rw [card_insert_of_notMem (fun hj' => hjT (erase_subset _ _ hj')), card_erase_of_mem ht]
      exact Nat.sub_add_cancel (card_pos.mpr ⟨g, ht⟩)
    have hv := value_le_trim (k := k) (u := u) hsub (by omega)
    have h1 : value u (insert j (T.erase g)) = u j + value u (T.erase g) :=
      sum_insert (fun hj' => hjT (erase_subset _ _ hj'))
    have h2 : value u (T.erase g) + u g = value u T := sum_erase_add T u ht
    linarith [hmin j hj]
  · apply value_le_trim (fun j hj => mem_erase.mpr ⟨fun e : j = g => ht (e ▸ hj), hT hj⟩)
    omega

theorem trim_insert_le {k : Nat} {u : G → ℝ} {S : Finset G} {g : G} (hg : g ∉ S) :
    trim (k + 1) u (insert g S) ≤ max (trim k u S) (trim (k + 1) u S + u g) := by
  apply trim_le_iff.mpr
  intro T hT hc
  rw [card_insert_of_notMem hg] at hc
  by_cases ht : g ∈ T
  · have hsub : T.erase g ⊆ S := by
      intro j hj
      exact (mem_insert.mp (hT (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    have hcount := card_erase_of_mem ht
    have hv := value_le_trim (k := k + 1) (u := u) hsub (by omega)
    have hs : value u (T.erase g) + u g = value u T := sum_erase_add T u ht
    exact le_trans (by linarith : value u T ≤ trim (k + 1) u S + u g) (le_max_right _ _)
  · have hsub : T ⊆ S := by
      intro j hj
      exact (mem_insert.mp (hT hj)).resolve_left (fun e => ht (e ▸ hj))
    exact le_trans (value_le_trim hsub (by omega)) (le_max_left _ _)

private theorem trim_eq_remove_criterion {k : Nat} {u : G → ℝ} {S : Finset G} {a : ℝ}
    (hn : ∀ g, 0 ≤ u g) :
    trim k u S ≤ a ↔
      ∀ D ⊆ S, D.card = min k S.card → value u (S \ D) ≤ a := by
  constructor
  · intro h D hD hc
    apply le_trans (value_le_trim sdiff_subset _) h
    rw [card_sdiff_of_subset hD, hc]
    omega
  · intro h
    apply trim_le_iff.mpr
    intro T hT hc
    have hs := card_sdiff_of_subset hT
    have hcard : min k S.card ≤ (S \ T).card := by omega
    obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq hcard
    have hDS : D ⊆ S := hD.trans sdiff_subset
    apply le_trans (value_mono hn _) (h D hDS hDc)
    intro g hg
    exact mem_sdiff.mpr ⟨hT hg, fun hd => (mem_sdiff.mp (hD hd)).2 hg⟩

theorem frozen_iff {n m k : Nat} {v : Fin n → Fin m → ℝ} {A : Fin m → Fin n}
    (hn : ∀ i g, 0 ≤ v i g) :
    IsEFkX k v A ↔ ∀ i j, trim k (v i) (allocBundle A j) ≤ value (v i) (allocBundle A i) := by
  unfold IsEFkX goodsValue
  constructor
  · intro h i j
    exact (trim_eq_remove_criterion (hn i)).mpr (h i j)
  · intro h i j
    exact (trim_eq_remove_criterion (hn i)).mp (h i j)

end Construction
end


section
namespace Construction

open Finset
variable {G : Type} [DecidableEq G]

def mutualSupport (u v : G → ℝ) (A B : Finset G) : Prop :=
  trim 1 u B ≤ value u A ∧ trim 1 v A ≤ value v B

omit [DecidableEq G] in
theorem split_value {u : G → ℝ} {P Q S : Finset G} [DecidableEq G]
    (hU : P ∪ Q = S) (hd : Disjoint P Q) : value u P + value u Q = value u S := by
  unfold value
  rw [← sum_union hd, hU]

private theorem maximizing_bisection (pool : Finset G) (u : G → ℝ) (hu : ∀ g, 0 ≤ u g) :
    ∃ P ⊆ pool, (∀ R ⊆ pool,
      min (value u R) (value u (pool \ R)) ≤ min (value u P) (value u (pool \ P))) ∧
        trim 1 u (pool \ P) ≤ value u P ∧ trim 1 u P ≤ value u (pool \ P) := by
  classical
  let lefts := pool.powerset.filter fun P => value u P ≤ value u (pool \ P)
  have hLeft (P : Finset G) : P ∈ lefts ↔ P ⊆ pool ∧ value u P ≤ value u (pool \ P) := by
    simp [lefts]
  have hne : lefts.Nonempty := ⟨∅, (hLeft ∅).mpr ⟨empty_subset _, by
    simpa only [value, sum_empty] using value_nonneg hu (pool \ ∅)⟩⟩
  obtain ⟨P₀, hp₀, hm₀⟩ := exists_max_image lefts (value u) hne
  let optimizers := lefts.filter fun P => value u P = value u P₀
  have hopt (P : Finset G) : P ∈ optimizers ↔ P ∈ lefts ∧ value u P = value u P₀ := by
    simp [optimizers]
  obtain ⟨P, hp, hm⟩ := exists_max_image optimizers card ⟨P₀, (hopt _).mpr ⟨hp₀, rfl⟩⟩
  have hPsub := (hLeft P).mp ((hopt P).mp hp).1
  have hPmax (R : Finset G) (h : R ∈ lefts) : value u R ≤ value u P := by
    rw [((hopt P).mp hp).2]
    exact hm₀ R h
  let Q := pool \ P
  have hmin (R : Finset G) (hR : R ⊆ pool) :
      min (value u R) (value u (pool \ R)) ≤ value u P := by
    by_cases h : value u R ≤ value u (pool \ R)
    · rw [min_eq_left h]
      exact hPmax R ((hLeft R).mpr ⟨hR, h⟩)
    · rw [min_eq_right (le_of_not_ge h)]
      apply hPmax (pool \ R) ((hLeft _).mpr ⟨sdiff_subset, ?_⟩)
      have he : pool \ (pool \ R) = R := by
        ext x
        by_cases hx : x ∈ R
        · simp [hx, hR hx]
        · simp [hx]
      rw [he]
      exact le_of_not_ge h
  refine ⟨P, hPsub.1, fun R hR => ?_, ?_, (trim_le_full hu P).trans hPsub.2⟩
  · rw [min_eq_left hPsub.2]
    exact hmin R hR
  · classical
    by_contra! hbad
    have hcriterion : ¬∀ D ⊆ Q, D.card = min 1 Q.card → value u (Q \ D) ≤ value u P :=
      fun h => (not_le.mpr hbad) ((trim_eq_remove_criterion hu).2 h)
    push Not at hcriterion
    obtain ⟨D, hD, hDc, hbadD⟩ := hcriterion
    have hQ : Q.Nonempty := by
      by_contra! hempty
      rw [hempty, empty_sdiff] at hbadD
      simp only [value, sum_empty] at hbadD
      exact (not_lt_of_ge (value_nonneg hu P)) hbadD
    have hD1 : D.card = 1 := by
      rw [hDc, min_eq_left (card_pos.mpr hQ)]
    obtain ⟨g, rfl⟩ := card_eq_one.mp hD1
    have hg : g ∈ Q := hD (mem_singleton_self g)
    have hgn : g ∉ P := (mem_sdiff.mp hg).2
    have hgpool : g ∈ pool := (mem_sdiff.mp hg).1
    let R := insert g P
    have hRsub : R ⊆ pool := insert_subset hgpool hPsub.1
    have hRcompl : pool \ R = Q \ {g} := by
      ext x
      simp [R, Q, and_left_comm, and_comm]
    have hRval : value u R = u g + value u P := sum_insert hgn
    have hRge : value u P ≤ value u R := by linarith [hu g]
    have hRle : value u R ≤ value u P := by
      have hmR := hmin R hRsub
      rw [hRcompl] at hmR
      by_contra! hstrict
      exact (not_lt.mpr hmR) (lt_min hstrict hbadD)
    have hrLeft : R ∈ lefts := (hLeft _).mpr ⟨hRsub, by
      rw [hRcompl]
      exact hRle.trans hbadD.le⟩
    have hrOpt : R ∈ optimizers := (hopt _).mpr
      ⟨hrLeft, (le_antisymm hRle hRge).trans ((hopt P).mp hp).2⟩
    have hrc := hm R hrOpt
    have hcard : R.card = P.card + 1 := card_insert_of_notMem hgn
    omega

theorem threshold_split (pool : Finset G) (u v : G → ℝ)
    (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g) (a b : ℝ)
    (hc : ∃ R ⊆ pool, a ≤ value u R ∧ a ≤ value u (pool \ R))
    (ht : b + b ≤ value v pool) :
    ∃ A B : Finset G, A ∪ B = pool ∧ Disjoint A B ∧ mutualSupport u v A B ∧
      a ≤ value u A ∧ b ≤ value v B := by
  obtain ⟨P, hP, hm, hpq, hqp⟩ := maximizing_bisection pool u hu
  let Q := pool \ P
  obtain ⟨R, hR, hRa, hRb⟩ := hc
  have hm' := (le_min hRa hRb).trans (hm R hR)
  have hA := (le_min_iff.mp hm').1
  have hB := (le_min_iff.mp hm').2
  have hU : P ∪ Q = pool := union_sdiff_of_subset hP
  have hD : Disjoint P Q := disjoint_sdiff
  have htotal := split_value (u := v) hU hD
  rcases le_total (value v P) (value v Q) with hp | hq
  · exact ⟨P, Q, hU, hD, ⟨hpq, (trim_le_full hv P).trans hp⟩, hA, by linarith⟩
  · exact ⟨Q, P, by rw [union_comm, hU], hD.symm,
      ⟨hqp, (trim_le_full hv Q).trans hq⟩, hB, by linarith⟩

theorem add_or_bisect (u v : G → ℝ) (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g)
    (C D R : Finset G) (hCD : Disjoint C D) (hCR : Disjoint C R) (hDR : Disjoint D R)
    (hmut : mutualSupport u v C D) :
    ∃ A B : Finset G, A ∪ B = C ∪ D ∪ R ∧ Disjoint A B ∧ mutualSupport u v A B ∧
      value u C ≤ value u A ∧ value v D ≤ value v B := by
  by_cases hvC : trim 1 v (C ∪ R) ≤ value v D
  · exact ⟨C ∪ R, D, by ac_rfl, disjoint_union_left.mpr ⟨hCD, hDR.symm⟩,
      ⟨hmut.1.trans (value_mono hu subset_union_left), hvC⟩,
      value_mono hu subset_union_left, le_rfl⟩
  by_cases huD : trim 1 u (D ∪ R) ≤ value u C
  · exact ⟨C, D ∪ R, by ac_rfl, disjoint_union_right.mpr ⟨hCD, hCR⟩,
      ⟨huD, hmut.2.trans (value_mono hv subset_union_left)⟩,
      le_rfl, value_mono hv subset_union_left⟩
  let pool := C ∪ D ∪ R
  have hCsub : C ⊆ pool := subset_union_left.trans subset_union_left
  have heq : pool \ C = D ∪ R := by
    ext g
    simp only [pool, mem_sdiff, mem_union]
    have hd : g ∈ C → g ∉ D := fun h => disjoint_left.mp hCD h
    have hr : g ∈ C → g ∉ R := fun h => disjoint_left.mp hCR h
    tauto
  have hvtotal : value v D + value v (C ∪ R) = value v pool :=
    split_value (by dsimp [pool]; ac_rfl) (disjoint_union_right.mpr ⟨hCD.symm, hDR⟩)
  have hcU := (lt_of_not_ge huD).trans_le (trim_le_full hu (D ∪ R))
  have hcV := (lt_of_not_ge hvC).trans_le (trim_le_full hv (C ∪ R))
  exact threshold_split pool u v hu hv (value u C) (value v D)
    ⟨C, hCsub, le_rfl, heq.symm ▸ hcU.le⟩ (by linarith)

end Construction
end


section
namespace Construction

open Finset

variable {G I : Type} [DecidableEq G] [DecidableEq I]

def Supports (k : Nat) (u : G → ℝ) (B : I → Finset G) (i : I) : Prop :=
  ∀ j, trim k u (B j) ≤ value u (B i)

omit [DecidableEq G] [DecidableEq I] in
private theorem improve_support (k : Nat) (u : G → ℝ) {B B' : I → Finset G} {i : I}
    (hn : ∀ g, 0 ≤ u g) (hs : Supports k u B i)
    (hv : value u (B i) ≤ value u (B' i)) (hb : ∀ j, j ≠ i → B' j ⊆ B j) :
    Supports k u B' i := by
  intro j
  by_cases h : j = i
  · subst j
    exact trim_le_full hn _
  · exact ((trim_mono (hb j h)).trans (hs j)).trans hv

omit [DecidableEq G] [DecidableEq I] in
theorem best_support (k : Nat) (u : G → ℝ) (B : I → Finset G) (i : I)
    (hn : ∀ g, 0 ≤ u g) (h : ∀ j, trim k u (B j) ≤ trim k u (B i)) :
    Supports k u B i :=
  fun j => (h j).trans (trim_le_full hn _)

omit [DecidableEq I] in
theorem minimal_above (u : G → ℝ) (pool : Finset G) {a : ℝ}
    (h : a < value u pool) :
    ∃ B ⊆ pool, a < value u B ∧ ∀ g ∈ B, value u (B.erase g) ≤ a := by
  classical
  let xs := pool.powerset.filter fun S => a < value u S
  have hmem (S : Finset G) : S ∈ xs ↔ S ⊆ pool ∧ a < value u S := by simp [xs]
  obtain ⟨B, hB, hmin⟩ := exists_min_image xs card
    ⟨pool, (hmem _).mpr ⟨Subset.rfl, h⟩⟩
  have hh := (hmem _).mp hB
  refine ⟨B, hh.1, hh.2, ?_⟩
  intro g hg
  by_contra! hc
  have hm := hmin (B.erase g) ((hmem _).mpr ⟨(erase_subset _ _).trans hh.1, hc⟩)
  rw [card_erase_of_mem hg] at hm
  have hp := card_pos.mpr ⟨g, hg⟩
  omega

omit [DecidableEq I] in
theorem trim_one_le {u : G → ℝ} {S : Finset G} {a : ℝ} (hn : ∀ g, 0 ≤ u g) (ha : 0 ≤ a)
    (h : ∀ g ∈ S, value u (S.erase g) ≤ a) :
    trim 1 u S ≤ a := by
  apply trim_le_iff.mpr
  intro T hTS hTc
  by_cases hs : S.Nonempty
  · have hl : T.card < S.card := by
      have hp := card_pos.mpr hs
      omega
    obtain ⟨g, hg, hgt⟩ := exists_mem_notMem_of_card_lt_card hl
    have hsub : T ⊆ S.erase g := by
      intro x hx
      exact mem_erase.mpr ⟨fun e => hgt (e ▸ hx), hTS hx⟩
    exact (value_mono hn hsub).trans (h g hg)
  · have hs' : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    have ht' : T = ∅ := subset_empty.mp (hs' ▸ hTS)
    simpa [ht', value] using ha

end Construction
end


section
namespace Construction

open Finset

variable {G : Type} [DecidableEq G]

def PartitionOn {n : Nat} (B : Fin n → Finset G) (S : Finset G) : Prop :=
  (∀ i, B i ⊆ S) ∧ (∀ g ∈ S, ∃ i, g ∈ B i) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j))

theorem partition_to_alloc {n m : Nat} {B : Fin n → Finset (Fin m)}
    (h : PartitionOn B univ) :
    ∃ A : Fin m → Fin n, ∀ i, allocBundle A i = B i := by
  classical
  choose A hA using fun g => h.2.1 g (mem_univ g)
  refine ⟨A, fun i => ?_⟩
  ext g
  simp only [allocBundle, mem_filter, mem_univ, true_and]
  constructor
  · intro he
    exact he ▸ hA g
  · intro hg
    by_contra hne
    exact disjoint_left.mp (h.2.2 (A g) i hne) (hA g) hg

theorem one_agent {m k : Nat} (v : Fin 1 → Fin m → ℝ) (hn : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin m → Fin 1, IsEFkX k v A := by
  refine ⟨fun _ => 0, (frozen_iff hn).mpr (fun i j => ?_)⟩
  rw [Subsingleton.elim j i]
  exact trim_le_full (hn i) _

theorem two_agents {m : Nat} (v : Fin 2 → Fin m → ℝ) (hn : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin m → Fin 2, IsEFkX 1 v A := by
  classical
  have hcut : ∃ P Q : Finset (Fin m), P ∪ Q = univ ∧ Disjoint P Q ∧
      mutualSupport (v 0) (v 1) P Q := by
    obtain ⟨P, Q, hm, hd, hs, _, _⟩ :=
      threshold_split univ (v 0) (v 1) (hn 0) (hn 1) 0 0
        ⟨∅, empty_subset _, value_nonneg (hn 0) _, value_nonneg (hn 0) _⟩
        (by simpa using value_nonneg (hn 1) univ)
    exact ⟨P, Q, hm, hd, hs⟩
  obtain ⟨P, Q, hU, hD, hPQ⟩ := hcut
  let B : Fin 2 → Finset (Fin m) := ![P, Q]
  have hB : PartitionOn B univ := by
    refine ⟨fun i => subset_univ _, ?_, ?_⟩
    · intro g _
      have hm : g ∈ P ∪ Q := hU.symm ▸ mem_univ g
      rcases mem_union.mp hm with hp | hq
      · exact ⟨0, hp⟩
      · exact ⟨1, hq⟩
    · intro i j hne
      fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · exact hD
      · exact hD.symm
      · exact False.elim (hne rfl)
  obtain ⟨A, hBA⟩ := partition_to_alloc hB
  refine ⟨A, (frozen_iff hn).mpr ?_⟩
  intro i j
  rw [hBA, hBA]
  fin_cases i <;> fin_cases j
  · exact trim_le_full (hn _) _
  · exact hPQ.1
  · exact hPQ.2
  · exact trim_le_full (hn _) _

private theorem pick_two (pool : Finset G) (u : G → ℝ) (hu : ∀ g, 0 ≤ u g) :
    ∃ P ⊆ pool, P.card = min 2 pool.card ∧
      ∀ T ⊆ pool, T.card ≤ 2 → value u T ≤ value u P := by
  classical
  let allowed := pool.powersetCard (min 2 pool.card)
  obtain ⟨P₀, hP₀, hcP₀⟩ := exists_subset_card_eq (min_le_right 2 pool.card)
  have hP₀' : P₀ ∈ allowed := mem_powersetCard.mpr ⟨hP₀, hcP₀⟩
  obtain ⟨P, hp, hmax⟩ := exists_max_image allowed (value u) ⟨P₀, hP₀'⟩
  obtain ⟨hP, hPc⟩ := mem_powersetCard.mp hp
  refine ⟨P, hP, hPc, fun T hT hTc => ?_⟩
  have hTc' : T.card ≤ min 2 pool.card := le_min hTc (card_le_card hT)
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq
    (show min 2 pool.card - T.card ≤ (pool \ T).card by
      rw [card_sdiff_of_subset hT]
      exact Nat.sub_le_sub_right (min_le_right _ _) _)
  have hDU : Disjoint T U := disjoint_sdiff.mono_right hU
  have hsub : T ∪ U ⊆ pool := union_subset hT (hU.trans sdiff_subset)
  have hcard : (T ∪ U).card = min 2 pool.card := by
    rw [card_union_of_disjoint hDU, hUc]
    omega
  exact (value_mono hu subset_union_left).trans (hmax _ (mem_powersetCard.mpr ⟨hsub, hcard⟩))

private theorem small_partition {n : Nat} (hn : 0 < n) (pool : Finset G)
    (hsize : pool.card ≤ 2 * n + 2) (v : Fin n → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ B : Fin n → Finset G, PartitionOn B pool ∧
      (∀ i, (B i).card ≤ 4) ∧ ∀ i, Supports 2 (v i) B i := by
  induction n generalizing pool with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨fun _ => pool, ⟨fun _ => Subset.rfl, fun g hg => ⟨0, hg⟩, ?_⟩,
        fun _ => by omega, fun i _ => trim_le_full (hv i) pool⟩
      intro i j hne
      exact False.elim (hne (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)))
    obtain ⟨P, hP, hPc, hmax⟩ := pick_two pool (v 0) (hv 0)
    let Q := pool \ P
    have hQ : Q.card ≤ 2 * n + 2 := by
      rw [show Q.card = pool.card - P.card from card_sdiff_of_subset hP, hPc]
      omega
    obtain ⟨C, hc, hcard, hs⟩ :=
      ih (by omega) Q hQ (fun i => v i.succ) (fun i => hv i.succ)
    let B : Fin (n + 1) → Finset G := Fin.cases P C
    refine ⟨B, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      refine Fin.cases hP (fun j => (hc.1 j).trans sdiff_subset) i
    · intro g hg
      by_cases h : g ∈ P
      · exact ⟨0, h⟩
      · obtain ⟨j, hj⟩ := hc.2.1 g (mem_sdiff.mpr ⟨hg, h⟩)
        exact ⟨j.succ, hj⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim)
          (fun j _ => disjoint_sdiff.mono_right (hc.1 j)) j
      · refine Fin.cases (fun _ => (disjoint_sdiff.mono_right (hc.1 i)).symm)
          (fun j hne => hc.2.2 i j (fun e => hne (congrArg Fin.succ e))) j
    · exact Fin.cases (by change P.card ≤ 4; omega) hcard
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (trim_le_full (hv 0) P) (fun j => ?_) j
        apply trim_le_iff.mpr
        intro T hT hTc
        apply hmax T (hT.trans ((hc.1 j).trans sdiff_subset))
        change T.card ≤ (C j).card - 2 at hTc
        have hl := hcard j
        omega
      · refine Fin.cases ?_ (fun j => hs i j) j
        have hsmall : P.card ≤ 2 := by omega
        change trim 2 (v i.succ) P ≤ value (v i.succ) (C i)
        rw [trim_small hsmall]
        exact value_nonneg (hv i.succ) (C i)

theorem small_goods {n m : Nat} (hn : 0 < n) (hsize : m ≤ 2 * n + 2)
    (v : Fin n → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin m → Fin n, IsEFkX 2 v A := by
  obtain ⟨B, hB, _, hSup⟩ := small_partition hn univ (by simpa using hsize) v hv
  obtain ⟨A, hA⟩ := partition_to_alloc hB
  exact ⟨A, (frozen_iff hv).mpr (fun i j => by rw [hA, hA]; exact hSup i j)⟩

end Construction
end


section
namespace Construction

open Finset
open scoped Classical

theorem hall_alloc {n m k : Nat} {v : Fin n → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {B : Fin n → Finset (Fin m)} (hp : PartitionOn B univ)
    (h : ∀ s : Finset (Fin n), s.card ≤
      (s.biUnion fun i => univ.filter fun j => Supports k (v i) B j).card) :
    ∃ P : Fin m → Fin n, IsEFkX k v P := by
  classical
  let neighbors (i : Fin n) := univ.filter fun j => Supports k (v i) B j
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' neighbors).mp h
  let label := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  obtain ⟨P,hP⟩ := partition_to_alloc hp
  have bun (i : Fin n) : allocBundle (label.symm ∘ P) i = B (label i) := by
    rw [← hP]
    ext g
    simp only [allocBundle, mem_filter, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun he => by rw [← he, label.apply_symm_apply], fun he => by rw [he, label.symm_apply_apply]⟩
  refine ⟨label.symm ∘ P, (frozen_iff hn).mpr ?_⟩
  intro i j
  rw [bun i,bun j]
  exact (mem_filter.mp (hm i)).2 (label j)

private theorem two_mem_if_three {S : Finset (Fin 4)} (h : 3 ≤ S.card) :
    (0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S)) ∨ (1 ∈ S ∧ 2 ∈ S) := by
  have result : ∀ T : Finset (Fin 4), 3 ≤ T.card →
      (0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T)) ∨ (1 ∈ T ∧ 2 ∈ T) := by decide +kernel
  exact result S h

private theorem one_mem_if_two {S : Finset (Fin 4)} (h : 2 ≤ S.card) :
    0 ∈ S ∨ 1 ∈ S ∨ 2 ∈ S := by
  have result : ∀ T : Finset (Fin 4), 2 ≤ T.card → 0 ∈ T ∨ 1 ∈ T ∨ 2 ∈ T := by decide +kernel
  exact result S h

theorem four_neighbors (N : Fin 4 → Finset (Fin 4))
    (h0a : 0 ∈ N 0) (h0b : 1 ∈ N 0) (h1 : 2 ∈ N 1) (h2 : 3 ∈ N 2)
    (hn1 : 2 ≤ (N 1).card) (hn2 : 2 ≤ (N 2).card) (hn3 : (N 3).Nonempty)
    (hac : 0 ∈ N 1 ∨ 1 ∈ N 1 ∨ 0 ∈ N 2 ∨ 1 ∈ N 2) :
    ∀ S : Finset (Fin 4), S.card ≤ (S.biUnion N).card := by
  intro S
  let Q := S.biUnion N
  have hs : S.card ≤ 4 := by
    simpa using (card_le_univ S)
  have pushes {i j : Fin 4} (hi : i ∈ S) (hj : j ∈ N i) : j ∈ Q :=
    mem_biUnion.mpr ⟨i,hi,hj⟩
  have grows {i : Fin 4} (hi : i ∈ S) : (N i).card ≤ Q.card :=
    card_le_card (fun _ hj => pushes hi hj)
  have newTriple (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) : 3 ≤ Q.card := by
    have hcard : ({a,b,c} : Finset (Fin 4)).card = 3 := by simp [hab,hac,hbc]
    have hsub : ({a,b,c} : Finset (Fin 4)) ⊆ Q := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact hcard ▸ card_le_card hsub
  change S.card ≤ Q.card
  by_cases he : S.card = 4
  · have hS : S = univ := eq_univ_of_card S (by simpa using he)
    subst S
    have hQ : Q = univ := by
      apply eq_univ_of_forall
      intro i
      fin_cases i
      · exact pushes (mem_univ 0) h0a
      · exact pushes (mem_univ 0) h0b
      · exact pushes (mem_univ 1) h1
      · exact pushes (mem_univ 2) h2
    simp [hQ]
  by_cases he' : S.card = 3
  · rw [he']
    rcases two_mem_if_three (by omega : 3 ≤ S.card) with ⟨h0,h1' | h2'⟩ | ⟨h1',h2'⟩
    · exact newTriple 0 1 2 (by decide) (by decide) (by decide) (pushes h0 h0a)
        (pushes h0 h0b) (pushes h1' h1)
    · exact newTriple 0 1 3 (by decide) (by decide) (by decide) (pushes h0 h0a)
        (pushes h0 h0b) (pushes h2' h2)
    · have hw : 0 ∈ Q ∨ 1 ∈ Q := by
        rcases hac with h | h | h | h
        · exact Or.inl (pushes h1' h)
        · exact Or.inr (pushes h1' h)
        · exact Or.inl (pushes h2' h)
        · exact Or.inr (pushes h2' h)
      rcases hw with h | h
      · exact newTriple 0 2 3 (by decide) (by decide) (by decide) h (pushes h1' h1) (pushes h2' h2)
      · exact newTriple 1 2 3 (by decide) (by decide) (by decide) h (pushes h1' h1) (pushes h2' h2)
  by_cases he'' : S.card = 2
  · rw [he'']
    rcases one_mem_if_two (by omega : 2 ≤ S.card) with h | h | h
    · have hN0 : ({0,1} : Finset (Fin 4)) ⊆ N 0 := by simp [insert_subset_iff, h0a, h0b]
      exact (show 2 ≤ (N 0).card by simpa using card_le_card hN0).trans (grows h)
    · exact hn1.trans (grows h)
    · exact hn2.trans (grows h)
  by_cases he''' : S.card = 0
  · omega
  · have hh : S.card = 1 := by omega
    rw [hh]
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
    have hN : (N i).Nonempty := by
      fin_cases i
      · exact ⟨0,h0a⟩
      · exact ⟨2,h1⟩
      · exact ⟨3,h2⟩
      · exact hn3
    obtain ⟨j,hj⟩ := hN
    exact card_pos.mpr ⟨j,pushes hi hj⟩

end Construction
end


section
namespace Construction

open Finset Filter Topology

noncomputable def color {m : Nat} (g : Fin m) : ℝ := (2 : ℝ) ^ g.val

private theorem color_pos {m : Nat} (g : Fin m) : 0 < color g := by
  unfold color
  positivity

private theorem color_injective (m : Nat) : Function.Injective (value (color (m := m))) := by
  intro A B hab
  let e : Fin m ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
  have hc (S : Finset (Fin m)) :
      value color S = (Finset.equivBitIndices.symm (S.map e) : ℝ) := by
    simp [value, color, Finset.equivBitIndices_symm_apply, e]
  rw [hc A, hc B] at hab
  have he := Finset.equivBitIndices.symm.injective (by exact_mod_cast hab)
  exact Finset.map_injective e he

noncomputable def perturbed {n m : Nat} (v : Fin n → Fin m → ℝ) (e : ℝ) :
    Fin n → Fin m → ℝ := fun i g => v i g + e * color g

private theorem perturbed_value {n m : Nat} (v : Fin n → Fin m → ℝ) (e : ℝ)
    (i : Fin n) (S : Finset (Fin m)) :
    value (perturbed v e i) S = value (v i) S + e * value color S := by
  simp [value, perturbed, sum_add_distrib, mul_sum]

private theorem perturb_for_pair {n m : Nat} (v : Fin n → Fin m → ℝ)
    (i : Fin n) (S T : Finset (Fin m)) :
    ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      (value (v i) S < value (v i) T →
        value (perturbed v e i) S < value (perturbed v e i) T) ∧
      (S ≠ T → value (perturbed v e i) S ≠ value (perturbed v e i) T) := by
  have lt_preserved (h : value (v i) S < value (v i) T) :
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), value (perturbed v e i) S < value (perturbed v e i) T := by
    have h₁ : Continuous (fun e : ℝ => value (v i) S + e * value color S) := by fun_prop
    have h₂ : Continuous (fun e : ℝ => value (v i) T + e * value color T) := by fun_prop
    have ht₁ := h₁.continuousAt.tendsto (x := (0 : ℝ))
    have ht₂ := h₂.continuousAt.tendsto (x := (0 : ℝ))
    have answer := Filter.Tendsto.eventually_lt ht₁ ht₂ (by simpa using h)
    exact (answer.filter_mono nhdsWithin_le_nhds).mono (by
      intro e he
      simpa only [perturbed_value] using he)
  rcases lt_trichotomy (value (v i) S) (value (v i) T) with h | h | h
  · exact (lt_preserved h).mono (fun _ hh => ⟨fun _ => hh, fun _ => ne_of_lt hh⟩)
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with e he
    refine ⟨fun h' => False.elim ((ne_of_lt h') h), fun hst h' => ?_⟩
    apply hst
    apply color_injective m
    rw [perturbed_value, perturbed_value, h] at h'
    exact mul_left_cancel₀ (ne_of_gt he) (add_left_cancel h')
  · have h₁ : Continuous (fun e : ℝ => value (v i) T + e * value color T) := by fun_prop
    have h₂ : Continuous (fun e : ℝ => value (v i) S + e * value color S) := by fun_prop
    have ht₁ := h₁.continuousAt.tendsto (x := (0 : ℝ))
    have ht₂ := h₂.continuousAt.tendsto (x := (0 : ℝ))
    have answer := Filter.Tendsto.eventually_lt ht₁ ht₂ (by simpa using h)
    apply (answer.filter_mono nhdsWithin_le_nhds).mono
    intro e he
    refine ⟨fun hh => False.elim (lt_asymm h hh), fun _ => ?_⟩
    rw [perturbed_value, perturbed_value]
    exact ne_of_gt he

theorem positive_nondegenerate {n m : Nat} (v : Fin n → Fin m → ℝ)
    (hn : ∀ i g, 0 ≤ v i g) :
    ∃ w : Fin n → Fin m → ℝ,
      (∀ i g, 0 < w i g) ∧
      (∀ i, Function.Injective (value (w i))) ∧
      (∀ i S T, value (v i) S < value (v i) T → value (w i) S < value (w i) T) := by
  have h : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ (i : Fin n) (S T : Finset (Fin m)),
      (value (v i) S < value (v i) T → value (perturbed v e i) S < value (perturbed v e i) T) ∧
      (S ≠ T → value (perturbed v e i) S ≠ value (perturbed v e i) T) :=
    eventually_all.mpr fun i => eventually_all.mpr fun S => eventually_all.mpr fun T =>
      perturb_for_pair v i S T
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, hc⟩ := (hpos.and h).exists
  refine ⟨perturbed v e, fun i g => add_pos_of_nonneg_of_pos (hn i g) (mul_pos he (color_pos g)),
    fun i S T heq => by_contra (fun hst => (hc i S T).2 hst heq), fun i S T => (hc i S T).1⟩

theorem reduce_to_positive_nondegenerate :
    EF2XExistence ↔
      ∀ n m : Nat, 0 < n → n ≤ 4 → ∀ w : Fin n → Fin m → ℝ,
        (∀ i g, 0 < w i g) → (∀ i, Function.Injective (value (w i))) →
        ∃ A : Fin m → Fin n, IsEFkX 2 w A := by
  constructor
  · intro h n m hn h4 w hw _
    exact h n m hn h4 w (fun i g => (hw i g).le)
  · intro h n m hn h4 v hv
    obtain ⟨w, wp, wi, hlt⟩ := positive_nondegenerate v hv
    obtain ⟨A, hA⟩ := h n m hn h4 w wp wi
    refine ⟨A, fun i j D hd hD => ?_⟩
    by_contra! hV
    exact not_lt_of_ge (hA i j D hd hD)
      (hlt i (allocBundle A i) (allocBundle A j \ D) hV)

end Construction
end


section
namespace Construction

open Finset

variable {G : Type} [DecidableEq G]

def DisjointBundles (B : Fin 3 → Finset G) : Prop :=
  ∀ i j, i ≠ j → Disjoint (B i) (B j)

def ThreeConfiguration (v : Fin 3 → G → ℝ)
    (B : Fin 3 → Finset G) (assigned : Option (Fin 3)) : Prop :=
  DisjointBundles B ∧
    match assigned with
    | none => True
    | some a => a ≠ 0 ∧ Supports 1 (v a) B 2

noncomputable def three_score (v : Fin 3 → G → ℝ)
    (B : Fin 3 → Finset G) (assigned : Option (Fin 3)) : ℝ :=
  match assigned with
  | none => min (value (v 0) (B 0)) (min (value (v 0) (B 1)) (value (v 0) (B 2)))
  | some _ => min (value (v 0) (B 0)) (value (v 0) (B 1))

private theorem config_subset [Fintype G] {B : Fin 3 → Finset G} (h : DisjointBundles B) :
    ∀ i j, i ≠ j → B i ⊆ univ \ B j := by
  intro i j hij g hg
  exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (h i j hij) hg⟩

omit [DecidableEq G] in
theorem tuple_disjoint {A B C : Finset G} (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C) : DisjointBundles ![A,B,C] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact hab | exact hac | exact hbc | exact hab.symm |
      exact hac.symm | exact hbc.symm | exact False.elim (hij rfl)

theorem tuple_complete [Fintype G] {A B C : Finset G} (h : DisjointBundles ![A,B,C])
    (hu : A ∪ B ∪ C = univ) : PartitionOn ![A,B,C] univ := by
  refine ⟨fun _ => subset_univ _, ?_, h⟩
  intro g _
  have hm : g ∈ A ∪ B ∪ C := hu.symm ▸ mem_univ _
  rcases mem_union.mp hm with hm | hc
  · rcases mem_union.mp hm with ha | hb
    · exact ⟨0, ha⟩
    · exact ⟨1, hb⟩
  · exact ⟨2, hc⟩

omit [DecidableEq G] in
theorem supports_iff_tuple {u : G → ℝ} {A B C : Finset G} {i : Fin 3} :
    Supports 1 u ![A,B,C] i ↔
      trim 1 u A ≤ value u (![A,B,C] i) ∧
      trim 1 u B ≤ value u (![A,B,C] i) ∧
      trim 1 u C ≤ value u (![A,B,C] i) := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨hA,hB,hC⟩ j
    fin_cases j
    · exact hA
    · exact hB
    · exact hC

omit [DecidableEq G] in
theorem support_self_tuple {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) {A B C : Finset G}
    (ha : trim 1 u A ≤ value u C) (hb : trim 1 u B ≤ value u C) :
    Supports 1 u ![A,B,C] 2 :=
  supports_iff_tuple.mpr ⟨ha,hb,trim_le_full hu _⟩

omit [DecidableEq G] in
theorem exchange_bundles {A B C : Finset G} {u : G → ℝ}
    (hs : Supports 1 u ![A,B,C] 0) : Supports 1 u ![B,A,C] 1 := by
  obtain ⟨ha,hb,hc⟩ := supports_iff_tuple.mp hs
  exact supports_iff_tuple.mpr ⟨hb,ha,hc⟩

omit [DecidableEq G] in
theorem tuple_max_best {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) (B : Fin 3 → Finset G) :
    ∃ i, (∀ j, trim 1 u (B j) ≤ trim 1 u (B i)) ∧ Supports 1 u B i := by
  obtain ⟨i, _, h⟩ := exists_max_image univ (fun i => trim 1 u (B i)) univ_nonempty
  exact ⟨i, fun j => h j (mem_univ j), best_support 1 u B i hu (fun j => h j (mem_univ j))⟩

omit [DecidableEq G] in
theorem config_exists_max [Fintype G] (v : Fin 3 → G → ℝ) :
    ∃ B k, ThreeConfiguration v B k ∧
      ∀ C l, ThreeConfiguration v C l → three_score v C l ≤ three_score v B k := by
  classical
  let t := (univ : Finset ((Fin 3 → Finset G) × Option (Fin 3))).filter
    fun p => ThreeConfiguration v p.1 p.2
  have hE : ThreeConfiguration v (fun _ => ∅) none := by
    exact ⟨fun _ _ _ => disjoint_empty_left _, trivial⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image t
    (fun p => three_score v p.1 p.2) ⟨⟨_,none⟩, mem_filter.mpr ⟨mem_univ _,hE⟩⟩
  exact ⟨p.1,p.2,(mem_filter.mp hp).2,fun C l h =>
    hmax (C,l) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end Construction
end


section
namespace Construction

open Finset

theorem three_pick {m : Nat} {v : Fin 3 → Fin m → ℝ}
    (hn : ∀ i g, 0 ≤ v i g) {A B C : Finset (Fin m)} {a b : Fin 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hp : PartitionOn (![A,B,C] : Fin 3 → Finset (Fin m)) univ)
    (h0 : Supports 1 (v 0) ![A,B,C] 0) (ha' : Supports 1 (v a) ![A,B,C] 1)
    (hb' : Supports 1 (v b) ![A,B,C] 2) :
    ∃ P : Fin m → Fin 3, IsEFkX 1 v P := by
  let label : Fin 3 → Fin 3 := ![0,a,b]
  have il : Function.Injective label := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (ha e.symm).elim | exact (hb e.symm).elim |
        exact (ha e).elim | exact (hb e).elim | exact (hab e).elim | exact (hab e.symm).elim
  let e := Equiv.ofBijective label ⟨il, Finite.surjective_of_injective il⟩
  obtain ⟨P, hP⟩ := partition_to_alloc hp
  refine ⟨e ∘ P, (frozen_iff hn).mpr ?_⟩
  have hbun (i : Fin 3) : allocBundle (e ∘ P) (e i) = (![A,B,C] : Fin 3 → Finset (Fin m)) i := by
    rw [← hP]
    ext g
    simp [allocBundle, e.injective.eq_iff]
  have hs (i : Fin 3) : Supports 1 (v (e i)) ![A,B,C] i := by
    fin_cases i
    · exact h0
    · exact ha'
    · exact hb'
  intro i j
  obtain ⟨i', rfl⟩ := e.surjective i
  obtain ⟨j', rfl⟩ := e.surjective j
  rw [hbun, hbun]
  exact hs i' j'

end Construction
end


section
namespace Construction

open Finset

def dominantScore {m : Nat} (v : Fin 3 → Fin m → ℝ) (a : ℝ) : Prop :=
  ∀ B k, ThreeConfiguration v B k → three_score v B k ≤ a

theorem forbid_unassigned {m : Nat} {v : Fin 3 → Fin m → ℝ} {t : ℝ}
    (ht : dominantScore v t) {A B C : Finset (Fin m)}
    (hd : DisjointBundles ![A,B,C])
    (ha : t < value (v 0) A) (hb : t < value (v 0) B) (hc : t < value (v 0) C) : False := by
  have hm := ht ![A,B,C] none ⟨hd, trivial⟩
  change min (value (v 0) A) (min (value (v 0) B) (value (v 0) C)) ≤ t at hm
  exact (not_lt.mpr hm) (lt_min ha (lt_min hb hc))

theorem forbid_assigned {m : Nat} {v : Fin 3 → Fin m → ℝ} {t : ℝ}
    (ht : dominantScore v t) {A B C : Finset (Fin m)} {i : Fin 3} (hi : i ≠ 0)
    (hd : DisjointBundles ![A,B,C])
    (ha : t < value (v 0) A) (hb : t < value (v 0) B)
    (hs : Supports 1 (v i) ![A,B,C] 2) : False := by
  have hm := ht ![A,B,C] (some i) ⟨hd, hi, hs⟩
  change min (value (v 0) A) (value (v 0) B) ≤ t at hm
  exact (not_lt.mpr hm) (lt_min ha hb)

theorem disjoint_insert_erase {G : Type} [DecidableEq G] {P Q : Finset G}
    {g : G} (hd : Disjoint P Q) :
    Disjoint (insert g P) (Q.erase g) := by
  apply disjoint_left.mpr
  intro x hx hq
  rcases mem_insert.mp hx with h | hp
  · exact (mem_erase.mp hq).1 h
  · exact disjoint_left.mp hd hp (mem_erase.mp hq).2

theorem above_trim_one {G : Type} [DecidableEq G] {u : G → ℝ}
    (hu : ∀ g, 0 ≤ u g) {S : Finset G} {a : ℝ} (ha : 0 ≤ a)
    (h : a < trim 1 u S) : ∃ g ∈ S, a < value u (S.erase g) := by
  by_contra! hf
  exact not_lt_of_ge (trim_one_le hu ha hf) h

theorem min_item {G : Type} [DecidableEq G] (u : G → ℝ) {S : Finset G}
    (hu : ∀ g, 0 ≤ u g) (hS : S.Nonempty) : ∃ g ∈ S, value u (S.erase g) = trim 1 u S := by
  obtain ⟨g, hg, hmin⟩ := exists_min_image S u hS
  have h := trim_erase_min (k := 0) hg hmin
  have eq0 (T : Finset G) : trim 0 u T = value u T := by
    exact le_antisymm (trim_le_full hu T) (value_le_trim Subset.rfl (by simp))
  rw [eq0] at h
  exact ⟨g,hg,h⟩

end Construction
end

end D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
