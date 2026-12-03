/- GID: D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.Int.Defs, mathlib/module/Mathlib.Algebra.Ring.Parity, mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Data.Fintype.Basic, mathlib/module/Mathlib.Data.Sym.Sym2]
   utility: none
   digest: Reversing the longest odd induced prefix solves the descent-sign involution problem on all oriented simple graphs. -/

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Sym.Sym2

/-!
# Last odd prefix reversal for digraph Eulerian polynomials

Celano, Sieger and Spiro, *Eulerian Polynomials for Digraphs*,
Problem 6.3 and Definition 1.3, https://arxiv.org/abs/2309.07240v2.

Use the actual bijections from the vertex type to the labels, with labels
zero-based as in `Fin n`. Adding one recovers the paper's labels. A finite
orientation is a finite set of ordered arcs with no loops or opposing pair.
The underlying undirected edges are unordered pairs. The inverse labeling
lists vertices in increasing label order.

The involution reverses the prefix of greatest length with odd induced edge
count, taking the identity if no odd prefix exists. Prefix vertex sets at
or beyond that length stay the same, and precisely the internal arcs toggle
their descent status. This construction needs no bipartiteness hypothesis.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution

open Finset

variable {V : Type*} {n : ℕ}

/-- An orientation of a finite simple graph. -/
def IsOrientation (E : Finset (V × V)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ e.swap ∉ E

/-- The exact number of directed descents of a vertex labeling. -/
def descentCount (E : Finset (V × V)) (σ : V ≃ Fin n) : ℕ :=
  (E.filter fun e => σ e.2 < σ e.1).card

/-- The arcs whose endpoints both belong to the first `k` labels. -/
def prefixArcs (E : Finset (V × V)) (σ : V ≃ Fin n) (k : ℕ) :
    Finset (V × V) :=
  E.filter fun e => (σ e.1).val < k ∧ (σ e.2).val < k

/-- The vertices of the first `k` positions of a vertex ordering. -/
def prefixVertices (ρ : Fin n ≃ V) (k : ℕ) : Finset V :=
  (univ.filter fun i : Fin n => i.val < k).map ρ.toEmbedding

/-- The underlying unordered edges induced by the first `k` vertices. -/
def inducedEdges [DecidableEq V] (E : Finset (V × V)) (ρ : Fin n ≃ V) (k : ℕ) :
    Finset (Sym2 V) :=
  (E.filter fun e => e.1 ∈ prefixVertices ρ k ∧
    e.2 ∈ prefixVertices ρ k).image (fun e => Sym2.mk e.1 e.2)

/-- Definition 1.3, with positive prefix lengths through the full order. -/
def IsEvenSequence [DecidableEq V] (E : Finset (V × V)) (ρ : Fin n ≃ V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → Even (inducedEdges E ρ k).card

private theorem mem_prefixVertices (ρ : Fin n ≃ V) (k : ℕ) (v : V) :
    v ∈ prefixVertices ρ k ↔ (ρ.symm v).val < k := by
  simp only [prefixVertices, mem_map, mem_filter, mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro hv
    exact ⟨ρ.symm v, hv, ρ.apply_symm_apply v⟩

/-- Forgetting the orientation counts each induced simple edge exactly once. -/
theorem inducedEdges_card [DecidableEq V] (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) (k : ℕ) :
    (inducedEdges E σ.symm k).card = (prefixArcs E σ k).card := by
  unfold inducedEdges
  have heq : (E.filter fun e => e.1 ∈ prefixVertices σ.symm k ∧
      e.2 ∈ prefixVertices σ.symm k) = prefixArcs E σ k := by
    ext e
    simp [prefixArcs, mem_prefixVertices]
  rw [heq]
  apply card_image_of_injOn
  intro a ha b hb hab
  rcases Sym2.mk_eq_mk_iff.mp hab with h | h
  · exact h
  · have haE := (mem_filter.mp ha).1
    have hbE := (mem_filter.mp hb).1
    exact False.elim ((hE b hbE).2 (h ▸ haE))

/-- Reverse the first `k` zero-based labels and leave the suffix fixed.
For a length outside the order, this total function is the identity. -/
def reverseIndex (k : ℕ) (i : Fin n) : Fin n :=
  if h : i.val < k ∧ k ≤ n then ⟨k - 1 - i.val, by omega⟩ else i

private theorem reverseIndex_lt (k : ℕ) (hk : k ≤ n) (i : Fin n)
    (hi : i.val < k) : (reverseIndex k i).val = k - 1 - i.val := by
  simp [reverseIndex, hi, hk]

private theorem reverseIndex_ge (k : ℕ) (i : Fin n)
    (hi : k ≤ i.val) : reverseIndex k i = i := by
  simp [reverseIndex, show ¬ i.val < k by omega]

private theorem reverseIndex_involutive (k : ℕ) :
    Function.Involutive (reverseIndex (n := n) k) := by
  intro i
  by_cases h : i.val < k ∧ k ≤ n
  · have hi := reverseIndex_lt k h.2 i h.1
    have hj : (reverseIndex k i).val < k := by omega
    apply Fin.ext
    rw [reverseIndex_lt k h.2 _ hj, hi]
    omega
  · have hi : reverseIndex k i = i := by simp [reverseIndex, h]
    rw [hi, hi]

/-- Postcomposition on labels is reversal of the initial segment of the
inverse ordering. -/
def reversePrefix (k : ℕ) (σ : V ≃ Fin n) : V ≃ Fin n :=
  σ.trans {
    toFun := reverseIndex k
    invFun := reverseIndex k
    left_inv := reverseIndex_involutive k
    right_inv := reverseIndex_involutive k }

theorem reversePrefix_symm_apply (k : ℕ) (σ : V ≃ Fin n) (i : Fin n) :
    (reversePrefix k σ).symm i = σ.symm (reverseIndex k i) := rfl

private theorem reversePrefix_apply (k : ℕ) (σ : V ≃ Fin n) (v : V) :
    reversePrefix k σ v = reverseIndex k (σ v) := rfl

private theorem reversePrefix_twice (k : ℕ) (σ : V ≃ Fin n) :
    reversePrefix k (reversePrefix k σ) = σ := by
  apply Equiv.ext
  intro v
  exact reverseIndex_involutive k (σ v)

private theorem reversePrefix_zero (σ : V ≃ Fin n) :
    reversePrefix 0 σ = σ := by
  apply Equiv.ext
  intro v
  exact reverseIndex_ge 0 (σ v) (Nat.zero_le _)

private theorem reverseIndex_prefix_iff (k l : ℕ) (hk : k ≤ n) (hkl : k ≤ l)
    (i : Fin n) : (reverseIndex k i).val < l ↔ i.val < l := by
  by_cases hi : i.val < k
  · rw [reverseIndex_lt k hk i hi]
    omega
  · rw [reverseIndex_ge k i (by omega)]

private theorem prefixArcs_reverse (E : Finset (V × V)) (σ : V ≃ Fin n)
    (k l : ℕ) (hk : k ≤ n) (hkl : k ≤ l) :
    prefixArcs E (reversePrefix k σ) l = prefixArcs E σ l := by
  ext e
  simp only [prefixArcs, mem_filter, reversePrefix_apply,
    reverseIndex_prefix_iff k l hk hkl]

private theorem prefixArcs_zero (E : Finset (V × V)) (σ : V ≃ Fin n) :
    prefixArcs E σ 0 = ∅ := by
  simp [prefixArcs]

/-- The finite set of lengths with odd induced edge cardinality. -/
def oddPrefixes (E : Finset (V × V)) (σ : V ≃ Fin n) : Finset ℕ :=
  (range (n + 1)).filter fun k => (prefixArcs E σ k).card % 2 = 1

/-- The longest odd prefix, or zero if there is none. -/
def lastOddPrefix (E : Finset (V × V)) (σ : V ≃ Fin n) : ℕ :=
  (insert 0 (oddPrefixes E σ)).max' ⟨0, mem_insert_self _ _⟩

/-- The choice set contains exactly the positive lengths of odd induced prefixes. -/
theorem mem_oddPrefixes [DecidableEq V] (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) (k : ℕ) :
    k ∈ oddPrefixes E σ ↔ 1 ≤ k ∧ k ≤ n ∧ Odd (inducedEdges E σ.symm k).card := by
  rw [inducedEdges_card E hE σ, Nat.odd_iff]
  simp only [oddPrefixes, mem_filter, mem_range]
  constructor
  · rintro ⟨hkn, ho⟩
    have hk : k ≠ 0 := by
      rintro rfl
      simp [prefixArcs_zero] at ho
    exact ⟨by omega, by omega, ho⟩
  · rintro ⟨_, hkn, ho⟩
    exact ⟨by omega, ho⟩

private theorem last_mem (E : Finset (V × V)) (σ : V ≃ Fin n) :
    lastOddPrefix E σ ∈ insert 0 (oddPrefixes E σ) :=
  max'_mem _ _

private theorem last_bound (E : Finset (V × V)) (σ : V ≃ Fin n) :
    lastOddPrefix E σ ≤ n := by
  have h := last_mem E σ
  simp only [mem_insert, oddPrefixes, mem_filter, mem_range] at h
  omega

private theorem last_odd (E : Finset (V × V)) (σ : V ≃ Fin n)
    (h : lastOddPrefix E σ ≠ 0) :
    (prefixArcs E σ (lastOddPrefix E σ)).card % 2 = 1 := by
  have hm := last_mem E σ
  simp only [mem_insert, oddPrefixes, mem_filter, mem_range] at hm
  omega

private theorem le_last (E : Finset (V × V)) (σ : V ≃ Fin n) (k : ℕ)
    (hk : k ≤ n) (ho : (prefixArcs E σ k).card % 2 = 1) :
    k ≤ lastOddPrefix E σ := by
  apply le_max'
  exact mem_insert_of_mem (by simp [oddPrefixes, ho, show k < n + 1 by omega])

/-- The chosen length is unchanged by performing its prefix reversal. -/
theorem lastOddPrefix_reverse (E : Finset (V × V)) (σ : V ≃ Fin n) :
    lastOddPrefix E (reversePrefix (lastOddPrefix E σ) σ) = lastOddPrefix E σ := by
  let k := lastOddPrefix E σ
  have hk : k ≤ n := last_bound E σ
  apply le_antisymm
  · by_contra! h
    let l := lastOddPrefix E (reversePrefix k σ)
    have hkl : k < l := h
    have hlo := last_odd E (reversePrefix k σ) (show l ≠ 0 by omega)
    rw [prefixArcs_reverse E σ k l hk hkl.le] at hlo
    have hle := le_last E σ l (last_bound E (reversePrefix k σ)) hlo
    omega
  · by_cases hz : k = 0
    · omega
    have ho := last_odd E σ hz
    apply le_last E (reversePrefix k σ) k hk
    rw [prefixArcs_reverse E σ k k hk le_rfl]
    exact ho

/-- The explicit function on actual vertex-label permutations. -/
def lastOddPrefixReversal (E : Finset (V × V)) (σ : V ≃ Fin n) :
    V ≃ Fin n :=
  reversePrefix (lastOddPrefix E σ) σ

/-- Applying the construction twice returns the original bijection. -/
theorem lastOddPrefixReversal_involutive (E : Finset (V × V)) :
    Function.Involutive (lastOddPrefixReversal (n := n) E) := by
  intro σ
  unfold lastOddPrefixReversal
  rw [lastOddPrefix_reverse, reversePrefix_twice]

private theorem reversal_toggles_inside (k : ℕ) (hk : k ≤ n)
    (i j : Fin n) (hi : i.val < k) (hj : j.val < k) (hij : i ≠ j) :
    reverseIndex k j < reverseIndex k i ↔ ¬ j < i := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  change (reverseIndex k j).val < (reverseIndex k i).val ↔ ¬ j.val < i.val
  rw [reverseIndex_lt k hk j hj, reverseIndex_lt k hk i hi]
  omega

private theorem reversal_preserves_outside (k : ℕ) (hk : k ≤ n)
    (i j : Fin n) (hout : ¬ (i.val < k ∧ j.val < k)) :
    reverseIndex k j < reverseIndex k i ↔ j < i := by
  by_cases hi : i.val < k
  · have hj : k ≤ j.val := by omega
    rw [reverseIndex_ge k j hj]
    change j.val < (reverseIndex k i).val ↔ j.val < i.val
    rw [reverseIndex_lt k hk i hi]
    omega
  · rw [reverseIndex_ge k i (by omega)]
    by_cases hj : j.val < k
    · change (reverseIndex k j).val < i.val ↔ j.val < i.val
      rw [reverseIndex_lt k hk j hj]
      omega
    · rw [reverseIndex_ge k j (by omega)]

/-- The two descent counts sum to the prefix edge count plus twice the
number of descending arcs outside that prefix. -/
theorem descentCount_reverse_sum (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) (k : ℕ) (hk : k ≤ n) :
    descentCount E (reversePrefix k σ) + descentCount E σ =
      (prefixArcs E σ k).card +
      2 * ((E.filter fun e => ¬ ((σ e.1).val < k ∧ (σ e.2).val < k)).filter
        fun e => σ e.2 < σ e.1).card := by
  let p := fun e : V × V => (σ e.1).val < k ∧ (σ e.2).val < k
  let d := fun e : V × V => σ e.2 < σ e.1
  let d' := fun e : V × V => reversePrefix k σ e.2 < reversePrefix k σ e.1
  have hsplit (f : V × V → Prop) [DecidablePred f] :
      (E.filter f).card =
      ((E.filter p).filter f).card + ((E.filter fun e => ¬ p e).filter f).card := by
    have h := (E.filter f).card_filter_add_card_filter_not p
    simpa only [filter_filter, and_comm] using h.symm
  have hin : (E.filter p).filter d' = (E.filter p).filter fun e => ¬ d e := by
    ext e
    simp only [mem_filter]
    refine and_congr_right ?_
    rintro ⟨he, hp⟩
    exact reversal_toggles_inside k hk (σ e.1) (σ e.2) hp.1 hp.2
      (fun h => (hE e he).1 (σ.injective h))
  have hout : (E.filter fun e => ¬ p e).filter d' =
      (E.filter fun e => ¬ p e).filter d := by
    ext e
    simp only [mem_filter]
    refine and_congr_right ?_
    rintro ⟨_, hp⟩
    exact reversal_preserves_outside k hk (σ e.1) (σ e.2) hp
  change (E.filter d').card + (E.filter d).card =
    (E.filter p).card + 2 * ((E.filter fun e => ¬ p e).filter d).card
  rw [hsplit d', hsplit d, hin, hout]
  have hpartition := (E.filter p).card_filter_add_card_filter_not d
  omega

/-- In an odd prefix reversal, precisely the parity of the original
descent count changes. -/
theorem descentCount_reverse_parity (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) (k : ℕ) (hk : k ≤ n)
    (ho : (prefixArcs E σ k).card % 2 = 1) :
    descentCount E (reversePrefix k σ) % 2 = 1 - descentCount E σ % 2 := by
  have hsum := descentCount_reverse_sum E hE σ k hk
  omega

private theorem last_zero_iff_even [DecidableEq V] (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) :
    lastOddPrefix E σ = 0 ↔ IsEvenSequence E σ.symm := by
  constructor
  · intro hz k hk hkn
    rw [inducedEdges_card E hE σ k, Nat.even_iff]
    by_contra! h
    have ho : (prefixArcs E σ k).card % 2 = 1 := by omega
    have hle := le_last E σ k hkn ho
    omega
  · intro he
    by_contra hn
    have hk : 1 ≤ lastOddPrefix E σ := by omega
    have h := he _ hk (last_bound E σ)
    rw [inducedEdges_card E hE σ, Nat.even_iff] at h
    have ho := last_odd E σ hn
    omega

/-- The fixed labelings are exactly the inverses of even sequences. -/
theorem fixed_iff_evenSequence [DecidableEq V] (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) :
    lastOddPrefixReversal E σ = σ ↔ IsEvenSequence E σ.symm := by
  rw [← last_zero_iff_even E hE σ]
  constructor
  · intro hf
    by_contra hn
    have hp := descentCount_reverse_parity E hE σ _ (last_bound E σ) (last_odd E σ hn)
    change reversePrefix (lastOddPrefix E σ) σ = σ at hf
    rw [hf] at hp
    omega
  · intro hz
    simp [lastOddPrefixReversal, hz, reversePrefix_zero]

/-- The original descent count changes parity at every nonfixed labeling. -/
theorem lastOddPrefixReversal_descent_parity (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) (hf : lastOddPrefixReversal E σ ≠ σ) :
    descentCount E (lastOddPrefixReversal E σ) % 2 = 1 - descentCount E σ % 2 := by
  have hn : lastOddPrefix E σ ≠ 0 := by
    intro hz
    apply hf
    simp [lastOddPrefixReversal, hz, reversePrefix_zero]
  exact descentCount_reverse_parity E hE σ _ (last_bound E σ) (last_odd E σ hn)

/-- The paper's original powers of minus one cancel for every nonfixed labeling. -/
theorem sign_reversing (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) (hf : lastOddPrefixReversal E σ ≠ σ) :
    (-1 : ℤ) ^ descentCount E σ =
      -((-1 : ℤ) ^ descentCount E (lastOddPrefixReversal E σ)) := by
  have hp := lastOddPrefixReversal_descent_parity E hE σ hf
  rw [neg_one_pow_eq_pow_mod_two (R := ℤ) (descentCount E σ),
    neg_one_pow_eq_pow_mod_two (R := ℤ)
    (descentCount E (lastOddPrefixReversal E σ))]
  have hcases : descentCount E σ % 2 = 0 ∨ descentCount E σ % 2 = 1 := by omega
  rcases hcases with h | h
  · have h' : descentCount E (lastOddPrefixReversal E σ) % 2 = 1 := by omega
    simp [h, h']
  · have h' : descentCount E (lastOddPrefixReversal E σ) % 2 = 0 := by omega
    simp [h, h']

/-- Problem 6.3 on the original permutations, for every orientation of
every finite simple graph. The witness is the specified explicit function. -/
theorem problem_6_3 [DecidableEq V] (E : Finset (V × V)) (hE : IsOrientation E) :
    Function.Involutive (lastOddPrefixReversal (n := n) E) ∧
    (∀ σ : V ≃ Fin n, lastOddPrefixReversal E σ = σ ↔ IsEvenSequence E σ.symm) ∧
    (∀ σ : V ≃ Fin n, lastOddPrefixReversal E σ ≠ σ →
      (-1 : ℤ) ^ descentCount E σ =
        -((-1 : ℤ) ^ descentCount E (lastOddPrefixReversal E σ))) :=
  ⟨lastOddPrefixReversal_involutive E, fixed_iff_evenSequence E hE, sign_reversing E hE⟩

/-- No odd choice is represented by zero and leaves the labeling fixed. -/
theorem no_odd_prefix (E : Finset (V × V)) (σ : V ≃ Fin n)
    (h : oddPrefixes E σ = ∅) :
    lastOddPrefix E σ = 0 ∧ lastOddPrefixReversal E σ = σ := by
  have hz : lastOddPrefix E σ = 0 := by
    have hm := last_mem E σ
    simpa [h] using hm
  exact ⟨hz, by simp [lastOddPrefixReversal, hz, reversePrefix_zero]⟩

/-- At orders zero and one every orientation is edgeless and every
labeling is an even sequence fixed by the involution. -/
theorem order_at_most_one [DecidableEq V] (E : Finset (V × V)) (hE : IsOrientation E)
    (σ : V ≃ Fin n) (hn : n ≤ 1) :
    E = ∅ ∧ lastOddPrefix E σ = 0 ∧
      lastOddPrefixReversal E σ = σ ∧ IsEvenSequence E σ.symm := by
  have he : E = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e hm
    have hv : σ e.1 = σ e.2 := by
      apply Fin.ext
      have h1 := (σ e.1).isLt
      have h2 := (σ e.2).isLt
      omega
    exact (hE e hm).1 (σ.injective hv)
  have hodd : oddPrefixes E σ = ∅ := by simp [oddPrefixes, prefixArcs, he]
  obtain ⟨hz, hf⟩ := no_odd_prefix E σ hodd
  exact ⟨he, hz, hf, (fixed_iff_evenSequence E hE σ).mp hf⟩

/-- If the whole graph has odd edge count, the selected prefix is the
entire order, and every label is replaced by its reverse rank. -/
theorem full_reversal (E : Finset (V × V)) (σ : V ≃ Fin n)
    (ho : E.card % 2 = 1) :
    lastOddPrefix E σ = n ∧
    ∀ v : V, (lastOddPrefixReversal E σ v).val = n - 1 - (σ v).val := by
  have he : prefixArcs E σ n = E := by
    simp [prefixArcs]
  have hle := le_last E σ n le_rfl (by simpa [he] using ho)
  have hn := le_antisymm (last_bound E σ) hle
  refine ⟨hn, fun v => ?_⟩
  simp only [lastOddPrefixReversal, hn, reversePrefix_apply]
  exact reverseIndex_lt n le_rfl (σ v) (σ v).isLt

#print axioms lastOddPrefixReversal
#print axioms inducedEdges_card
#print axioms reversePrefix_symm_apply
#print axioms mem_oddPrefixes
#print axioms lastOddPrefix_reverse
#print axioms lastOddPrefixReversal_involutive
#print axioms descentCount_reverse_sum
#print axioms descentCount_reverse_parity
#print axioms lastOddPrefixReversal_descent_parity
#print axioms fixed_iff_evenSequence
#print axioms sign_reversing
#print axioms problem_6_3
#print axioms no_odd_prefix
#print axioms order_at_most_one
#print axioms full_reversal

end D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
