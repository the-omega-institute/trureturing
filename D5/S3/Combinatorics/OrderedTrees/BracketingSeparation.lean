/- GID: D5/S3/Combinatorics/OrderedTrees/BracketingSeparation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/OrderedTrees/BracketingSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two bracketings of the same factors are separated by three marked positions filled with a nonassociating triple; the number of functions they define is Catalan. -/
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Card

/-!
# Bracketings over an operation with an identity

A bracketing of `m` factors is a binary tree with `m` leaves. Its factors are read from left to
right. Two different bracketings of `m` factors come with three positions `i < j < k` such that
placing `u`, `v`, `w` there and the identity elsewhere makes one of them equal to `(u * v) * w` and
the other equal to `u * (v * w)`. The positions, and which of the two trees gives `(u * v) * w`,
depend on the trees alone and serve every operation with a two-sided identity.
Consequently, the bracketings of `m` factors define a single function when the operation is
associative and `catalan (m - 1)` functions when it is not.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.OrderedTrees.BracketingSeparation

open BinaryTree

/-- Multiply the entries `x n, x (n + 1), ...` in the order prescribed by the tree; a leaf reads
one entry, and the right subtree starts after the leaves of the left subtree. -/
def productFrom {G : Type*} [Mul G] (x : ℕ → G) : BinaryTree Unit → ℕ → G
  | nil, n => x n
  | node _ l r, n => productFrom x l n * productFrom x r (n + l.numLeaves)

/-- The product of `x 0, ..., x (m - 1)` bracketed by a tree with `m` leaves. -/
def bracketedProduct {G : Type*} [MulOneClass G] {m : ℕ} (T : BinaryTree Unit)
    (x : Fin m → G) : G :=
  productFrom (fun n => if h : n < m then x ⟨n, h⟩ else 1) T 0

/-- The input with `u`, `v`, `w` at the positions `i`, `j`, `k` and the identity elsewhere. -/
def tripleInput {G : Type*} [One G] {m : ℕ} (i j k : Fin m) (u v w : G) : Fin m → G :=
  fun n => if n = i then u else if n = j then v else if n = k then w else 1

private theorem productFrom_ones {G : Type*} [MulOneClass G] (x : ℕ → G) (T : BinaryTree Unit) :
    ∀ n, (∀ p, n ≤ p → p < n + T.numLeaves → x p = 1) → productFrom x T n = 1 := by
  induction T with
  | nil => intro n h; exact h n le_rfl (by simp)
  | node a l r hl hr =>
    intro n h
    simp only [numLeaves] at h
    rw [productFrom, hl n fun p _ _ => h p (by omega) (by omega),
      hr _ fun p _ _ => h p (by omega) (by omega), one_mul]

private theorem productFrom_single {G : Type*} [MulOneClass G] (x : ℕ → G) (i : ℕ)
    (T : BinaryTree Unit) : ∀ n, n ≤ i → i < n + T.numLeaves →
      (∀ p, n ≤ p → p < n + T.numLeaves → p ≠ i → x p = 1) → productFrom x T n = x i := by
  induction T with
  | nil =>
    intro n h₁ h₂ _
    simp only [numLeaves] at h₂
    rw [productFrom, show n = i by omega]
  | node a l r hl hr =>
    intro n h₁ h₂ h
    simp only [numLeaves] at h h₂
    rw [productFrom]
    by_cases hi : i < n + l.numLeaves
    · rw [hl n h₁ hi fun p _ _ => h p (by omega) (by omega),
        productFrom_ones x r _ fun p _ _ => h p (by omega) (by omega) (by omega), mul_one]
    · rw [productFrom_ones x l n fun p _ _ => h p (by omega) (by omega) (by omega),
        hr _ (by omega) (by omega) fun p _ _ => h p (by omega) (by omega), one_mul]

private theorem productFrom_pair {G : Type*} [MulOneClass G] (x : ℕ → G) (i j : ℕ) (hij : i < j)
    (T : BinaryTree Unit) : ∀ n, n ≤ i → j < n + T.numLeaves →
      (∀ p, n ≤ p → p < n + T.numLeaves → p ≠ i → p ≠ j → x p = 1) →
      productFrom x T n = x i * x j := by
  induction T with
  | nil => intro n h₁ h₂ _; simp only [numLeaves] at h₂; omega
  | node a l r hl hr =>
    intro n h₁ h₂ h
    simp only [numLeaves] at h h₂
    rw [productFrom]
    by_cases hj : j < n + l.numLeaves
    · rw [hl n h₁ hj fun p _ _ => h p (by omega) (by omega),
        productFrom_ones x r _ fun p _ _ => h p (by omega) (by omega) (by omega) (by omega),
        mul_one]
    by_cases hi : i < n + l.numLeaves
    · rw [productFrom_single x i l n h₁ hi
          fun p _ _ hp => h p (by omega) (by omega) hp (by omega),
        productFrom_single x j r _ (by omega) (by omega)
          fun p _ _ hp => h p (by omega) (by omega) (by omega) hp]
    · rw [productFrom_ones x l n fun p _ _ => h p (by omega) (by omega) (by omega) (by omega),
        hr _ (by omega) (by omega) fun p _ _ => h p (by omega) (by omega), one_mul]

/-- `x` carries only identities on the block of length `L` starting at `n`, except at `i`, `j`,
`k`. -/
private def OnlyAt {G : Type*} [One G] (x : ℕ → G) (n L i j k : ℕ) : Prop :=
  ∀ p, n ≤ p → p < n + L → p ≠ i → p ≠ j → p ≠ k → x p = 1

/-- If the root of `S` cuts the block earlier than the root of `T`, mark the first position of the
block, the first position after the earlier cut and the first position after the later cut. -/
private theorem root_cut {G : Type*} [MulOneClass G] (a b : Unit)
    (l r l' r' : BinaryTree Unit) (n : ℕ) (hlt : l.numLeaves < l'.numLeaves)
    (hlen : l.numLeaves + r.numLeaves = l'.numLeaves + r'.numLeaves) (x : ℕ → G)
    (hx : OnlyAt x n (l.numLeaves + r.numLeaves) n (n + l.numLeaves) (n + l'.numLeaves)) :
    productFrom x (node a l r) n
        = x n * (x (n + l.numLeaves) * x (n + l'.numLeaves)) ∧
      productFrom x (node b l' r') n
        = x n * x (n + l.numLeaves) * x (n + l'.numLeaves) := by
  have h₁ := l.numLeaves_pos
  have h₂ := r'.numLeaves_pos
  rw [productFrom, productFrom]
  constructor
  · rw [productFrom_single x n l n le_rfl (by omega)
        fun p _ _ _ => hx p (by omega) (by omega) (by omega) (by omega) (by omega),
      productFrom_pair x (n + l.numLeaves) (n + l'.numLeaves) (by omega) r _ le_rfl (by omega)
        fun p _ _ _ _ => hx p (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [productFrom_pair x n (n + l.numLeaves) (by omega) l' n le_rfl (by omega)
        fun p _ _ _ _ => hx p (by omega) (by omega) (by omega) (by omega) (by omega),
      productFrom_single x (n + l'.numLeaves) r' _ le_rfl (by omega)
        fun p _ _ _ => hx p (by omega) (by omega) (by omega) (by omega) (by omega)]

universe u

private theorem separate_block (S : BinaryTree Unit) :
    ∀ (T : BinaryTree Unit) (n : ℕ), S.numLeaves = T.numLeaves → S ≠ T →
      ∃ i j k, n ≤ i ∧ i < j ∧ j < k ∧ k < n + S.numLeaves ∧
        ((∀ (G : Type u) [MulOneClass G] (x : ℕ → G), OnlyAt x n S.numLeaves i j k →
          productFrom x S n = x i * x j * x k ∧ productFrom x T n = x i * (x j * x k)) ∨
         (∀ (G : Type u) [MulOneClass G] (x : ℕ → G), OnlyAt x n S.numLeaves i j k →
          productFrom x S n = x i * (x j * x k) ∧ productFrom x T n = x i * x j * x k)) := by
  induction S with
  | nil =>
    intro T n hlen hne
    cases T with
    | nil => exact absurd rfl hne
    | node b l' r' =>
      have := l'.numLeaves_pos
      have := r'.numLeaves_pos
      simp only [numLeaves] at hlen
      omega
  | node a l r hl hr =>
    intro T n hlen hne
    cases T with
    | nil =>
      have := l.numLeaves_pos
      have := r.numLeaves_pos
      simp only [numLeaves] at hlen
      omega
    | node b l' r' =>
      have pl := l.numLeaves_pos
      have pr := r.numLeaves_pos
      have pl' := l'.numLeaves_pos
      have pr' := r'.numLeaves_pos
      simp only [numLeaves] at hlen ⊢
      rcases lt_trichotomy l.numLeaves l'.numLeaves with hlt | heq | hgt
      · refine ⟨n, n + l.numLeaves, n + l'.numLeaves, le_rfl, by omega, by omega, by omega,
          Or.inr ?_⟩
        intro G _ x hx
        exact root_cut a b l r l' r' n hlt hlen x hx
      · by_cases hll : l = l'
        · subst hll
          have hrr : r ≠ r' := fun h => hne (by rw [h])
          obtain ⟨i, j, k, h₁, h₂, h₃, h₄, h⟩ := hr r' (n + l.numLeaves) (by omega) hrr
          refine ⟨i, j, k, by omega, h₂, h₃, by omega,
            h.imp (fun h => ?_) (fun h => ?_)⟩
          all_goals
          intro G _ x hx
          have h1 : productFrom x l n = 1 := productFrom_ones x l n
            fun p _ _ => hx p (by omega) (by omega) (by omega) (by omega) (by omega)
          have := h G x fun p _ _ => hx p (by omega) (by omega)
          simpa only [productFrom, h1, one_mul] using this
        · obtain ⟨i, j, k, h₁, h₂, h₃, h₄, h⟩ := hl l' n heq hll
          refine ⟨i, j, k, h₁, h₂, h₃, by omega,
            h.imp (fun h => ?_) (fun h => ?_)⟩
          all_goals
          intro G _ x hx
          have h1 : productFrom x r (n + l.numLeaves) = 1 := productFrom_ones x r _
            fun p _ _ => hx p (by omega) (by omega) (by omega) (by omega) (by omega)
          have h2 : productFrom x r' (n + l'.numLeaves) = 1 := productFrom_ones x r' _
            fun p _ _ => hx p (by omega) (by omega) (by omega) (by omega) (by omega)
          have := h G x fun p _ _ => hx p (by omega) (by omega)
          simpa only [productFrom, h1, h2, mul_one] using this
      · refine ⟨n, n + l'.numLeaves, n + l.numLeaves, le_rfl, by omega, by omega, by omega,
          Or.inl ?_⟩
        intro G _ x hx
        exact (root_cut b a l' r' l r n hgt hlen.symm x (hlen ▸ hx)).symm

/-- Two different bracketings `S`, `T` of `m` factors have three positions `i < j < k` such that the
input with `u`, `v`, `w` at these positions and the identity elsewhere gives `(u * v) * w` under one
of the two bracketings and `u * (v * w)` under the other. The positions, and which of the two trees
gives `(u * v) * w`, depend on `S` and `T` alone: they are the same for every operation with a
two-sided identity and all `u`, `v`, `w`. In particular this input separates `S` and `T` whenever
`(u * v) * w ≠ u * (v * w)`. -/
theorem exists_positions_separating {m : ℕ} {S T : BinaryTree Unit}
    (hS : S.numLeaves = m) (hT : T.numLeaves = m) (hST : S ≠ T) :
    ∃ i j k : Fin m, i < j ∧ j < k ∧
      ((∀ (G : Type u) [MulOneClass G] (u v w : G),
          bracketedProduct S (tripleInput i j k u v w) = u * v * w ∧
          bracketedProduct T (tripleInput i j k u v w) = u * (v * w)) ∨
        (∀ (G : Type u) [MulOneClass G] (u v w : G),
          bracketedProduct S (tripleInput i j k u v w) = u * (v * w) ∧
          bracketedProduct T (tripleInput i j k u v w) = u * v * w)) := by
  obtain ⟨i, j, k, -, hij, hjk, hk, h⟩ := separate_block.{u} S T 0 (hS.trans hT.symm) hST
  rw [zero_add, hS] at hk
  refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk⟩, hij, hjk,
    h.imp (fun h => ?_) (fun h => ?_)⟩
  all_goals
    intro G _ u v w
    have key := h G (fun n => if h : n < m then
      tripleInput ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ u v w ⟨n, h⟩ else 1) (by
        intro p _ _ h₁ h₂ h₃
        simp [tripleInput, Fin.ext_iff, h₁, h₂, h₃])
    have hi : i < m := by omega
    have hj : j < m := by omega
    simp only [tripleInput, Fin.ext_iff, hi, hj, hk, dite_true, ite_true, hij.ne', hjk.ne',
      (hij.trans hjk).ne', ite_false] at key
    simpa only [bracketedProduct, tripleInput, Fin.ext_iff] using key

/-- The product along a tree does not depend on the tree when the operation is associative. -/
private theorem productFrom_eq_of_assoc {G : Type*} [MulOneClass G]
    (hG : ∀ a b c : G, a * b * c = a * (b * c)) (x : ℕ → G) (S : BinaryTree Unit) :
    ∀ n, productFrom x S n = (List.range' n S.numLeaves).foldr (fun p y => x p * y) 1 := by
  have foldr_mul : ∀ (L : List ℕ) (y : G), L.foldr (fun p y => x p * y) 1 * y
      = L.foldr (fun p y => x p * y) y := by
    intro L y
    induction L with
    | nil => exact one_mul y
    | cons p L ih => rw [List.foldr_cons, List.foldr_cons, hG, ih]
  induction S with
  | nil => intro n; simp [productFrom]
  | node a l r hl hr =>
    intro n
    rw [productFrom, hl, hr, foldr_mul, numLeaves, ← List.range'_append_1, List.foldr_append]

/-- The functions of `m` variables defined by the bracketings of `m` factors: there is one such
function if the operation is associative, and there are `catalan (m - 1)` of them, one for each
bracketing, if it is not. -/
theorem ncard_bracketedProduct (G : Type u) [MulOneClass G] {m : ℕ} (hm : 1 ≤ m) :
    ((∀ u v w : G, u * v * w = u * (v * w)) →
      {f : (Fin m → G) → G | ∃ T : BinaryTree Unit, T.numLeaves = m ∧
        bracketedProduct T = f}.ncard = 1) ∧
    ((∃ u v w : G, u * v * w ≠ u * (v * w)) →
      {f : (Fin m → G) → G | ∃ T : BinaryTree Unit, T.numLeaves = m ∧
        bracketedProduct T = f}.ncard = catalan (m - 1)) := by
  have himage : {f : (Fin m → G) → G | ∃ T : BinaryTree Unit, T.numLeaves = m ∧
      bracketedProduct T = f} =
      (bracketedProduct : BinaryTree Unit → (Fin m → G) → G) ''
        (treesOfNumNodesEq (m - 1) : Set (BinaryTree Unit)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_treesOfNumNodesEq,
      numLeaves_eq_numNodes_succ]
    exact exists_congr fun T => and_congr_left fun _ => by omega
  rw [himage]
  constructor
  · intro hG
    obtain ⟨T₀, hT₀⟩ : (treesOfNumNodesEq (m - 1)).Nonempty := by
      induction m - 1 with
      | zero => exact ⟨nil, mem_treesOfNumNodesEq.2 rfl⟩
      | succ n ih =>
        obtain ⟨T, hT⟩ := ih
        exact ⟨node () nil T, by simp_all [mem_treesOfNumNodesEq]⟩
    rw [Set.ncard_eq_one]
    refine ⟨bracketedProduct T₀, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨T₀, hT₀, rfl⟩, ?_⟩⟩
    rintro f ⟨T, hT, rfl⟩
    funext x
    rw [Finset.mem_coe, mem_treesOfNumNodesEq] at hT
    rw [mem_treesOfNumNodesEq] at hT₀
    simp only [bracketedProduct, productFrom_eq_of_assoc hG, numLeaves_eq_numNodes_succ, hT, hT₀]
  · rintro ⟨u, v, w, hne⟩
    rw [Set.InjOn.ncard_image, Set.ncard_coe_finset, treesOfNumNodesEq_card_eq_catalan]
    intro S hS T hT heq
    by_contra hST
    rw [Finset.mem_coe, mem_treesOfNumNodesEq] at hS hT
    obtain ⟨i, j, k, -, -, h⟩ := exists_positions_separating.{u} (m := m)
      (by rw [numLeaves_eq_numNodes_succ]; omega) (by rw [numLeaves_eq_numNodes_succ]; omega) hST
    have hx := congrFun heq (tripleInput i j k u v w)
    rcases h with h | h
    · exact hne ((h G u v w).1.symm.trans (hx.trans (h G u v w).2))
    · exact hne ((h G u v w).2.symm.trans (hx.symm.trans (h G u v w).1))

end D5.S3.Combinatorics.OrderedTrees.BracketingSeparation
