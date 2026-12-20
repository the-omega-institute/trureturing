/- GID: D5/S3/Combinatorics/Latin/MaximalASMBoundary
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Latin/MaximalASMBoundary
   mirror-E: none(waiver:general-existence)
   anchors: []
   utility: none
   digest: The maximal-boundary ASM–AST bijection preserves inversion and minus-one statistics. -/

/-
admission_basis: escape-witness (inversion preservation on the maximal-boundary restriction, #45937).
Direct frozen dependency module: D5/S3/Combinatorics/Latin/AlternatingSignMargins,
statement_id sha256:111090226a359b32da79ba66bb6ba42471f46a293dba9f9c4a1ea44f33fa600b;
reused declarations Signed and Alternates. The other imports are pinned Mathlib.

The content consists of Gangl's exact-boundary equivalence and the additional
inversion reindexing. The live intermediate result is inversion_rotate:
reversing both indices and exchanging the two cells preserves the ordered-pair
condition. Its conclusion is used through inversion_toASM in the joint-fiber
equivalence. The final cardinality step applies Nat.card_congr to the constructed equivalence,
which uses the inversion and minus-one preservation proofs on its live path.

alternatingEndpoints: proof_shape: content
  Inductively cancel adjacent opposite endpoints.
columnSum_of_topOne: proof_shape: content
  Use the endpoint sum formula and exhaust the signed last entry.
sum_one_iff_endpoints: proof_shape: content
  The endpoint sum formula forces both endpoints to be one, and conversely.
rotate_rotate: proof_shape: bind-only
  Consumed by toASM_toAST and toAST_toASM.
inversion_rotate: proof_shape: content
  Reindex the ordered pair of cells by reversing both coordinates and swapping the cells.
minusOnes_rotate: proof_shape: bind-only
  Cell-permutation sum equivalence, consumed by minusOnes_toASM.
inversion_crop: proof_shape: content
  Order embedding preserves the pair-order tests and omitted zero columns contribute zero.
minusOnes_crop: proof_shape: content
  Zero entries outside the embedding give vanishing indicator terms.
pad_inside: proof_shape: bind-only
  Consumed by crop_pad, pad_crop, AlternatingRows.pad and toAST_mem.
pad_outside: proof_shape: bind-only
  Consumed by pad_crop, AlternatingRows.pad, columnSum_pad_outside and toAST_mem.
crop_pad: proof_shape: bind-only
  Consumed by toASM_toAST.
pad_crop: proof_shape: content
  Split an arbitrary column according to membership in the embedded range.
AlternatingRows.crop: proof_shape: content
  Transfer alternation and sums through the order embedding and vanishing outside columns.
AlternatingRows.pad: proof_shape: content
  Transfer line constraints with zero extension and range cases.
AlternatingRows.rotate: proof_shape: content
  Transfer alternation by reversing consecutive nonzero indices and reindex the row sums.
columnSum_crop: proof_shape: bind-only
  Consumed by toASM_mem.
columnSum_rotate: proof_shape: bind-only
  Consumed by toASM_mem and toAST_mem.
columnSum_pad_inside: proof_shape: bind-only
  Consumed by toAST_mem.
columnSum_pad_outside: proof_shape: bind-only
  Consumed by toAST_mem.
inTriangle_iff_oneBased: proof_shape: bind-only
  Consumed by rotated_window_support in the actual proof of the corner inequalities.
triangleInversion_eq: proof_shape: content
  Extend the pair-index domain; terms with an exterior cell vanish.
triangleMinusOnes_eq: proof_shape: content
  Extend the single-cell domain; exterior zero entries have zero indicator.
isAST_iff_source: proof_shape: content
  Use the new signed-line endpoint argument through columnSum_of_topOne.
isASM_iff_source: proof_shape: content
  Translate both signed row and column conditions using the endpoint characterization.
window_val: proof_shape: bind-only
  Consumed by outside_window_iff to establish membership of the explicitly constructed retained column.
outside_window_iff: proof_shape: content
  Construct the retained column index j-l, and prove the two-sided range characterization.
rotated_window_support: proof_shape: bind-only
  Consumed by toASM_mem and toAST_mem to transfer support and corner constraints.
window_columns_one: proof_shape: content
  The cropped unit row sums force every column deficit to vanish through all_columns_one.
topOne_iff_columnSums_at_boundary: proof_shape: content
  Retained columns have sum one; outside columns vanish, proving the converse.
asm_exact_boundary: proof_shape: content
  A nonzero cell in the first row rules out either enlargement of the prescribed corners.
ast_exact_boundary: proof_shape: content
  Unit sums of the endpoint retained columns rule out either enlargement.
toASM_mem: proof_shape: content
  Crop and rotate the line laws and transfer the triangular support to the exact two corner predicates.
toAST_mem: proof_shape: content
  Construct the padded inverse and verify triangular support, column sums, and the source topmost condition.
toASM_toAST: proof_shape: bind-only
  Simplify crop_pad and rotate_rotate; consumed by exactBoundaryEquiv.
toAST_toASM: proof_shape: content
  Use the new padding reconstruction of zero exterior columns via pad_crop.
inversion_toASM: proof_shape: content
  Compose the new pair reindexing proofs inversion_rotate and inversion_crop.
minusOnes_toASM: proof_shape: content
  Compose minusOnes_rotate and the zero-exterior sum construction in minusOnes_crop.
maximalBoundary_counts: proof_shape: content
  Apply Nat.card_congr to maximalBoundaryFiberEquiv, using the explicit boundary equivalence and the new inversion-preserving construction.
-/

import D5.S3.Combinatorics.Latin.AlternatingSignMargins
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi

/-!
# The maximal-boundary slice of Behrend's four-statistic conjecture

The boundaries are those of Fischer §8 (arXiv:1804.03630v1).
The AST carrier and inversion sum follow Ayyer–Behrend–Fischer Definition 2.1
and §5.4 (arXiv:1611.03823v2). Gangl Lemma 2.1 (arXiv:2612.28892v1)
gives the crop, half-turn, inverse, and preservation of the number of minus ones.
The additional conclusion here is inversion preservation by that same map,
which yields equality of each joint four-statistic fiber on l + r = n - 1.
-/

namespace D5.S3.Combinatorics.Latin.MaximalASMBoundary

open D5.S3.Combinatorics.Latin.AlternatingSignMargins (Signed Alternates)
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

def First {d : ℕ} (v : Fin d → ℤ) (a : Fin d) : Prop :=
  v a ≠ 0 ∧ ∀ b, b < a → v b = 0

def Last {d : ℕ} (v : Fin d → ℤ) (a : Fin d) : Prop :=
  v a ≠ 0 ∧ ∀ b, a < b → v b = 0

/-- A nonzero alternating line has twice its sum equal to the sum of its endpoints. -/
theorem alternatingEndpoints {d : ℕ} (v : Fin d → ℤ)
    (signed : ∀ i, Signed (v i)) (alt : Alternates v) :
    (∀ i, v i = 0) ∨
      ∃ a b, First v a ∧ Last v b ∧ 2 * (∑ i, v i) = v a + v b := by
  induction d with
  | zero => exact Or.inl (fun i => Fin.elim0 i)
  | succ d ih =>
    let tail : Fin d → ℤ := fun i => v i.succ
    have tailAlt : Alternates tail := by
      intro a b hab ha hb hz
      apply alt a.succ b.succ (by simpa using hab) ha hb
      intro c hac hcb
      refine Fin.cases ?_ (fun k hk₁ hk₂ => ?_) c hac hcb
      · simp
      · exact hz k (by simpa using hk₁) (by simpa using hk₂)
    have hsum : (∑ i, v i) = v 0 + ∑ i, tail i := Fin.sum_univ_succ v
    rcases ih tail (fun i => signed i.succ) tailAlt with hz | ⟨a, b, ha, hb, heq⟩
    · have htail : (∑ i, tail i) = 0 := by simp [hz]
      by_cases h0 : v 0 = 0
      · left
        exact Fin.cases h0 hz
      · right
        refine ⟨0, 0, ⟨h0, by simp⟩, ⟨h0, ?_⟩, ?_⟩
        · exact Fin.cases (by simp) (fun k _ => hz k)
        · rw [hsum, htail]
          omega
    · have last : Last v b.succ := ⟨hb.1, by
        intro c
        exact Fin.cases (by simp) (fun k hk => hb.2 k (by simpa using hk)) c⟩
      by_cases h0 : v 0 = 0
      · have first : First v a.succ := ⟨ha.1, by
          intro c
          exact Fin.cases (fun _ => h0) (fun k hk => ha.2 k (by simpa using hk)) c⟩
        exact Or.inr ⟨a.succ, b.succ, first, last, by simpa [hsum, h0] using heq⟩
      · have opposite : v 0 ≠ v a.succ := by
          apply alt 0 a.succ (Fin.succ_pos a) h0 ha.1
          intro c
          exact Fin.cases (by simp) (fun k _ hk => ha.2 k (by simpa using hk)) c
        have hcancel : v 0 + v a.succ = 0 := by
          have hfirst : v a.succ ≠ 0 := ha.1
          rcases signed 0 with h | h | h <;> rcases signed a.succ with k | k | k <;>
            omega
        right
        refine ⟨0, b.succ, ⟨h0, by simp⟩, last, ?_⟩
        change 2 * (∑ i, tail i) = v a.succ + v b.succ at heq
        rw [hsum]
        omega

def TopOne {d : ℕ} (v : Fin d → ℤ) : Prop :=
  ∀ a, First v a → v a = 1

def BottomOne {d : ℕ} (v : Fin d → ℤ) : Prop :=
  ∀ a, Last v a → v a = 1

theorem columnSum_of_topOne {d : ℕ} (v : Fin d → ℤ)
    (signed : ∀ i, Signed (v i)) (alt : Alternates v) (top : TopOne v) :
    (∑ i, v i) = 0 ∨ (∑ i, v i) = 1 := by
  rcases alternatingEndpoints v signed alt with hz | ⟨a, b, ha, hb, heq⟩
  · left
    simp [hz]
  · have ht := top a ha
    rcases signed b with h | h | h <;> have hn := hb.1 <;> omega

private theorem first_unique {d : ℕ} {v : Fin d → ℤ} {a b : Fin d}
    (ha : First v a) (hb : First v b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (ha.1 (hb.2 a h)).elim
  · exact h
  · exact (hb.1 (ha.2 b h)).elim

private theorem last_unique {d : ℕ} {v : Fin d → ℤ} {a b : Fin d}
    (ha : Last v a) (hb : Last v b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (hb.1 (ha.2 b h)).elim
  · exact h
  · exact (ha.1 (hb.2 a h)).elim

/-- For signed alternating lines, a sum of one is exactly the ASM endpoint condition. -/
theorem sum_one_iff_endpoints {d : ℕ} (v : Fin d → ℤ)
    (signed : ∀ i, Signed (v i)) (alt : Alternates v) :
    (∑ i, v i) = 1 ↔ (∃ a, v a ≠ 0) ∧ TopOne v ∧ BottomOne v := by
  rcases alternatingEndpoints v signed alt with hz | ⟨a, b, ha, hb, heq⟩
  · simp [hz]
  · constructor
    · intro hsum
      have hab : v a = 1 ∧ v b = 1 := by
        rcases signed a with h | h | h <;> rcases signed b with k | k | k <;> omega
      exact ⟨⟨a, ha.1⟩,
        fun i hi => first_unique ha hi ▸ hab.1,
        fun i hi => last_unique hb hi ▸ hab.2⟩
    · rintro ⟨_, ht, hb'⟩
      have hfirst := ht a ha
      have hlast := hb' b hb
      omega


abbrev Grid (n w : ℕ) := Matrix (Fin n) (Fin w) ℤ

/-- Sum over an embedded finite index when the terms outside its image vanish. -/
private theorem sum_embed {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ↪ β) (f : β → R) (hz : ∀ b, b ∉ Set.range e → f b = 0) :
    (∑ a, f (e a)) = ∑ b, f b := by
  classical
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hz b
  rintro ⟨a, rfl⟩
  exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)

def crop {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n W) : Grid n w :=
  fun i j => A i (e j)

def rotate {n w : ℕ} (A : Grid n w) : Grid n w :=
  fun i j => A i.rev j.rev

@[simp] theorem rotate_rotate {n w : ℕ} (A : Grid n w) : rotate (rotate A) = A := by
  funext i j
  simp [rotate]

private def inversionTerm {n w : ℕ} (A : Grid n w) (p q : Fin n × Fin w) : ℤ :=
  if p.1 < q.1 ∧ q.2 ≤ p.2 then A p.1 p.2 * A q.1 q.2 else 0

/-- ABF §5.4, with rows increasing strictly and columns decreasing weakly. -/
def inversion {n w : ℕ} (A : Grid n w) : ℤ :=
  ∑ p : Fin n × Fin w, ∑ q : Fin n × Fin w, inversionTerm A p q

def minusOnes {n w : ℕ} (A : Grid n w) : ℤ :=
  ∑ p : Fin n × Fin w, if A p.1 p.2 = -1 then (1 : ℤ) else 0

/-- Reverse both coordinates and exchange the two entries in each summand. -/
theorem inversion_rotate {n w : ℕ} (A : Grid n w) :
    inversion (rotate A) = inversion A := by
  rw [inversion, inversion, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let reverseCell : (Fin n × Fin w) ≃ (Fin n × Fin w) :=
    Equiv.prodCongr Fin.revPerm Fin.revPerm
  let reverseSwap := (Equiv.prodCongr reverseCell reverseCell).trans (Equiv.prodComm _ _)
  refine Fintype.sum_equiv reverseSwap _ _ ?_
  rintro ⟨⟨i, j⟩, ⟨k, h⟩⟩
  change (if i < k ∧ h ≤ j then A i.rev j.rev * A k.rev h.rev else 0) =
    if k.rev < i.rev ∧ j.rev ≤ h.rev then A k.rev h.rev * A i.rev j.rev else 0
  simp [mul_comm]

theorem minusOnes_rotate {n w : ℕ} (A : Grid n w) :
    minusOnes (rotate A) = minusOnes A := by
  unfold minusOnes
  exact Fintype.sum_equiv (Equiv.prodCongr Fin.revPerm Fin.revPerm) _ _ (fun _ => rfl)

private theorem sum_pairs_embed {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → β → ℤ)
    (hz : ∀ p q, p ∉ Set.range e ∨ q ∉ Set.range e → f p q = 0) :
    (∑ p, ∑ q, f (e p) (e q)) = ∑ p, ∑ q, f p q := by
  calc
    _ = ∑ p, ∑ q, f (e p) q :=
      Finset.sum_congr rfl (fun p _ => sum_embed e (f (e p)) (fun q h => hz _ _ (Or.inr h)))
    _ = _ := by
      refine sum_embed e (fun p => ∑ q, f p q) ?_
      intro p h
      simp [fun q => hz p q (Or.inl h)]

private def cropCells {n w W : ℕ} (e : Fin w ↪o Fin W) : (Fin n × Fin w) ↪ (Fin n × Fin W) :=
  (Function.Embedding.refl _).prodMap e.toEmbedding

private theorem outside_cropCells {n w W : ℕ} (e : Fin w ↪o Fin W) (p : Fin n × Fin W)
    (hp : p ∉ Set.range (cropCells e)) : p.2 ∉ Set.range e := by
  rintro ⟨j, hj⟩
  exact hp ⟨(p.1, j), Prod.ext rfl hj⟩

theorem inversion_crop {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n W)
    (hz : ∀ i j, j ∉ Set.range e → A i j = 0) :
    inversion (crop e A) = inversion A := by
  unfold inversion
  calc
    _ = ∑ p : Fin n × Fin w, ∑ q : Fin n × Fin w,
        inversionTerm A (cropCells e p) (cropCells e q) := by
      apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ _
      apply Finset.sum_congr rfl
      rintro ⟨k, h⟩ _
      change (if i < k ∧ h ≤ j then A i (e j) * A k (e h) else 0) =
        if i < k ∧ e h ≤ e j then A i (e j) * A k (e h) else 0
      simp only [e.le_iff_le]
    _ = _ := by
      refine sum_pairs_embed (cropCells e) (inversionTerm A) ?_
      intro p q h
      rcases h with hp | hq
      · simp [inversionTerm, hz _ _ (outside_cropCells e p hp)]
      · simp [inversionTerm, hz _ _ (outside_cropCells e q hq)]

theorem minusOnes_crop {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n W)
    (hz : ∀ i j, j ∉ Set.range e → A i j = 0) :
    minusOnes (crop e A) = minusOnes A := by
  unfold minusOnes
  refine sum_embed (cropCells e) (fun p => if A p.1 p.2 = -1 then (1 : ℤ) else 0) ?_
  intro p hp
  simp [hz _ _ (outside_cropCells e p hp)]


noncomputable def pad {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n w) : Grid n W :=
  fun i => Function.extend e (A i) (fun _ => 0)

@[simp] theorem pad_inside {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n w)
    (i : Fin n) (j : Fin w) : pad e A i (e j) = A i j :=
  e.injective.extend_apply (A i) _ j

theorem pad_outside {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n w)
    (i : Fin n) (j : Fin W) (hj : j ∉ Set.range e) : pad e A i j = 0 :=
  Function.extend_apply' (A i) (fun _ => 0) j hj

@[simp] theorem crop_pad {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n w) :
    crop e (pad e A) = A := by
  funext i j
  exact pad_inside e A i j

theorem pad_crop {n w W : ℕ} (e : Fin w ↪o Fin W) (A : Grid n W)
    (hz : ∀ i j, j ∉ Set.range e → A i j = 0) : pad e (crop e A) = A := by
  funext i j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    exact pad_inside e (crop e A) i k
  · exact (pad_outside e (crop e A) i j hj).trans (hz i j hj).symm

private theorem alternates_embed {w W : ℕ} (e : Fin w ↪o Fin W) (v : Fin W → ℤ)
    (hz : ∀ j, j ∉ Set.range e → v j = 0) :
    Alternates (fun j => v (e j)) ↔ Alternates v := by
  constructor
  · intro alt a b hab ha hb hgap
    have ha' : a ∈ Set.range e := by
      by_contra h
      exact ha (hz a h)
    have hb' : b ∈ Set.range e := by
      by_contra h
      exact hb (hz b h)
    obtain ⟨i, rfl⟩ := ha'
    obtain ⟨j, rfl⟩ := hb'
    exact alt i j (e.lt_iff_lt.mp hab) ha hb
      (fun k hik hkj => hgap (e k) (e.strictMono hik) (e.strictMono hkj))
  · intro alt i j hij hi hj hgap
    refine alt (e i) (e j) (e.strictMono hij) hi hj ?_
    intro c hic hcj
    by_cases hc : c ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hc
      exact hgap k (e.lt_iff_lt.mp hic) (e.lt_iff_lt.mp hcj)
    · exact hz c hc

private theorem alternates_rev {d : ℕ} {v : Fin d → ℤ} (alt : Alternates v) :
    Alternates (fun i => v i.rev) := by
  intro a b hab ha hb hgap
  apply Ne.symm
  refine alt b.rev a.rev (Fin.rev_lt_rev.mpr hab) hb ha ?_
  intro c hbc hca
  have hac' : a < c.rev := by
    rw [← Fin.rev_lt_rev, Fin.rev_rev]
    exact hca
  have hcb' : c.rev < b := by
    rw [← Fin.rev_lt_rev, Fin.rev_rev]
    exact hbc
  simpa using hgap c.rev hac' hcb'

/-- Conditions common to the rectangular presentations of ASMs and ASTs. -/
structure AlternatingRows {n w : ℕ} (A : Grid n w) : Prop where
  signed : ∀ i j, Signed (A i j)
  rowAlt : ∀ i, Alternates (A i)
  colAlt : ∀ j, Alternates (fun i => A i j)
  rowSum : ∀ i, (∑ j, A i j) = 1

def columnSum {n w : ℕ} (A : Grid n w) (j : Fin w) : ℤ :=
  ∑ i, A i j

theorem AlternatingRows.crop {n w W : ℕ} {A : Grid n W} (hA : AlternatingRows A)
    (e : Fin w ↪o Fin W) (hz : ∀ i j, j ∉ Set.range e → A i j = 0) :
    AlternatingRows (D5.S3.Combinatorics.Latin.MaximalASMBoundary.crop e A) where
  signed i j := hA.signed i (e j)
  rowAlt i := (alternates_embed e (A i) (hz i)).mpr (hA.rowAlt i)
  colAlt j := hA.colAlt (e j)
  rowSum i := (sum_embed e.toEmbedding (A i) (hz i)).trans (hA.rowSum i)

theorem AlternatingRows.pad {n w W : ℕ} {A : Grid n w} (hA : AlternatingRows A)
    (e : Fin w ↪o Fin W) : AlternatingRows (D5.S3.Combinatorics.Latin.MaximalASMBoundary.pad e A) := by
  have hz := pad_outside e A
  constructor
  · intro i j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hj
      simpa only [pad_inside] using hA.signed i k
    · exact Or.inr (Or.inl (hz i j hj))
  · intro i
    apply (alternates_embed e _ (hz i)).mp
    simpa only [pad_inside] using hA.rowAlt i
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hj
      simpa only [pad_inside] using hA.colAlt k
    · intro i k _ hi
      exact (hi (hz i j hj)).elim
  · intro i
    rw [← sum_embed e.toEmbedding _ (hz i)]
    change (∑ j, D5.S3.Combinatorics.Latin.MaximalASMBoundary.pad e A i (e j)) = 1
    simpa only [pad_inside] using hA.rowSum i

theorem AlternatingRows.rotate {n w : ℕ} {A : Grid n w} (hA : AlternatingRows A) :
    AlternatingRows (D5.S3.Combinatorics.Latin.MaximalASMBoundary.rotate A) where
  signed i j := hA.signed i.rev j.rev
  rowAlt i := alternates_rev (hA.rowAlt i.rev)
  colAlt j := alternates_rev (hA.colAlt j.rev)
  rowSum i := (Equiv.sum_comp Fin.revPerm (A i.rev)).trans (hA.rowSum i.rev)

@[simp] theorem columnSum_crop {n w W : ℕ} (e : Fin w ↪o Fin W)
    (A : Grid n W) (j : Fin w) : columnSum (crop e A) j = columnSum A (e j) := rfl

@[simp] theorem columnSum_rotate {n w : ℕ} (A : Grid n w) (j : Fin w) :
    columnSum (rotate A) j = columnSum A j.rev :=
  Equiv.sum_comp Fin.revPerm (fun i => A i j.rev)

@[simp] theorem columnSum_pad_inside {n w W : ℕ} (e : Fin w ↪o Fin W)
    (A : Grid n w) (j : Fin w) : columnSum (pad e A) (e j) = columnSum A j := by
  simp [columnSum]

theorem columnSum_pad_outside {n w W : ℕ} (e : Fin w ↪o Fin W)
    (A : Grid n w) (j : Fin W) (hj : j ∉ Set.range e) :
    columnSum (pad e A) j = 0 := by
  simp [columnSum, pad_outside e A _ _ hj]

def width (n : ℕ) : ℕ := 2 * n - 1

/-- The zero-based form of the published triangular cell range. -/
def InTriangle {n : ℕ} (i : Fin n) (j : Fin (width n)) : Prop :=
  i.val ≤ j.val ∧ i.val + j.val < width n

theorem inTriangle_iff_oneBased {n : ℕ} (i : Fin n) (j : Fin (width n)) :
    InTriangle i j ↔ i.val + 1 ≤ j.val + 1 ∧ j.val + 1 ≤ 2 * n - (i.val + 1) := by
  unfold InTriangle width
  omega

def TriangularSupport {n : ℕ} (T : Grid n (width n)) : Prop :=
  ∀ i j, ¬ InTriangle i j → T i j = 0

abbrev TriangleCell (n : ℕ) :=
  {p : Fin n × Fin (width n) // InTriangle p.1 p.2}

/-- The ABF sum restricted to the cells actually present in the triangle. -/
noncomputable def triangleInversion {n : ℕ} (T : Grid n (width n)) : ℤ := by
  classical
  exact ∑ p : TriangleCell n, ∑ q : TriangleCell n, inversionTerm T p.val q.val

noncomputable def triangleMinusOnes {n : ℕ} (T : Grid n (width n)) : ℤ := by
  classical
  exact ∑ p : TriangleCell n, if T p.val.1 p.val.2 = -1 then (1 : ℤ) else 0

private theorem triangleCell_zero_outside {n : ℕ} {T : Grid n (width n)}
    (hs : TriangularSupport T) (p : Fin n × Fin (width n))
    (hp : p ∉ Set.range (Function.Embedding.subtype (fun q => InTriangle q.1 q.2))) :
    T p.1 p.2 = 0 :=
  hs p.1 p.2 (fun h => hp ⟨⟨p, h⟩, rfl⟩)

theorem triangleInversion_eq {n : ℕ} {T : Grid n (width n)} (hs : TriangularSupport T) :
    triangleInversion T = inversion T := by
  classical
  unfold triangleInversion inversion
  refine sum_pairs_embed (Function.Embedding.subtype (fun p => InTriangle p.1 p.2))
    (inversionTerm T) ?_
  intro p q hpq
  rcases hpq with hp | hq
  · simp [inversionTerm, triangleCell_zero_outside hs p hp]
  · simp [inversionTerm, triangleCell_zero_outside hs q hq]

theorem triangleMinusOnes_eq {n : ℕ} {T : Grid n (width n)} (hs : TriangularSupport T) :
    triangleMinusOnes T = minusOnes T := by
  classical
  unfold triangleMinusOnes minusOnes
  refine sum_embed (Function.Embedding.subtype (fun p : Fin n × Fin (width n) =>
      InTriangle p.1 p.2))
    (fun p => if T p.1 p.2 = -1 then (1 : ℤ) else 0) ?_
  intro p hp
  simp [triangleCell_zero_outside hs p hp]

structure IsAST {n : ℕ} (T : Grid n (width n)) : Prop where
  lines : AlternatingRows T
  support : TriangularSupport T
  colSum : ∀ j, columnSum T j = 0 ∨ columnSum T j = 1
  topOne : ∀ j, TopOne (fun i => T i j)

/-- The 0-or-1 sum field follows from the published topmost condition. -/
theorem isAST_iff_source {n : ℕ} (T : Grid n (width n)) :
    IsAST T ↔ AlternatingRows T ∧ TriangularSupport T ∧ (∀ j, TopOne (fun i => T i j)) := by
  constructor
  · intro h
    exact ⟨h.lines, h.support, h.topOne⟩
  · rintro ⟨lines, support, top⟩
    exact ⟨lines, support, fun j =>
      columnSum_of_topOne (fun i => T i j) (fun i => lines.signed i j)
        (lines.colAlt j) (top j), top⟩

structure IsASM {n : ℕ} (A : Grid n n) : Prop where
  lines : AlternatingRows A
  colSum : ∀ j, columnSum A j = 1

def OneEndpoints {d : ℕ} (v : Fin d → ℤ) : Prop :=
  (∃ a, v a ≠ 0) ∧ TopOne v ∧ BottomOne v

/-- Gangl's definition with nonempty lines starting and ending in +1. -/
theorem isASM_iff_source {n : ℕ} (A : Grid n n) :
    IsASM A ↔ (∀ i j, Signed (A i j)) ∧
      (∀ i, Alternates (A i) ∧ OneEndpoints (A i)) ∧
      (∀ j, Alternates (fun i => A i j) ∧ OneEndpoints (fun i => A i j)) := by
  constructor
  · intro h
    exact ⟨h.lines.signed, fun i => ⟨h.lines.rowAlt i,
      (sum_one_iff_endpoints _ (h.lines.signed i) (h.lines.rowAlt i)).mp (h.lines.rowSum i)⟩,
      fun j => ⟨h.lines.colAlt j,
        (sum_one_iff_endpoints _ (fun i => h.lines.signed i j) (h.lines.colAlt j)).mp (h.colSum j)⟩⟩
  · rintro ⟨signed, rows, cols⟩
    refine ⟨⟨signed, fun i => (rows i).1, fun j => (cols j).1, ?_⟩, ?_⟩
    · intro i
      exact (sum_one_iff_endpoints _ (signed i) (rows i).1).mpr (rows i).2
    · intro j
      exact (sum_one_iff_endpoints _ (fun i => signed i j) (cols j).1).mpr (cols j).2


/-- Fischer §8, with the inequalities for one-based indices given by Gangl §1. -/
def ASMLeft {n : ℕ} (A : Grid n n) (l : ℕ) : Prop :=
  ∀ i j, i.val + j.val < l → A i j = 0

def ASMRight {n : ℕ} (A : Grid n n) (r : ℕ) : Prop :=
  ∀ i j, n + i.val ≤ j.val + r → A i j = 0

def ASTLeft {n : ℕ} (T : Grid n (width n)) (l : ℕ) : Prop :=
  ∀ i j, j.val < l → T i j = 0

def ASTRight {n : ℕ} (T : Grid n (width n)) (r : ℕ) : Prop :=
  ∀ i j, width n ≤ j.val + r → T i j = 0

/-- A size realizes the source statistic when it is the greatest possible zero size. -/
def ExactSize (p : ℕ → Prop) (k : ℕ) : Prop :=
  p k ∧ ∀ k', p k' → k' ≤ k

private theorem width_at_boundary {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1) :
    width n = l + n + r := by
  unfold width
  omega

/-- Retain the contiguous window of (n) columns starting at zero-based column (l). -/
def window {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1) : Fin n ↪o Fin (width n) :=
  OrderEmbedding.ofStrictMono
    (fun j => ⟨l + j.val, by have := width_at_boundary hn hs; have := j.isLt; omega⟩)
    (fun _ _ h => Nat.add_lt_add_left h l)

@[simp] theorem window_val {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1) (j : Fin n) :
    (window hn hs j).val = l + j.val := rfl

theorem outside_window_iff {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    (j : Fin (width n)) :
    j ∉ Set.range (window hn hs) ↔ j.val < l ∨ width n ≤ j.val + r := by
  have hw := width_at_boundary hn hs
  constructor
  · intro h
    by_contra hj
    have hk : j.val - l < n := by omega
    apply h
    refine ⟨⟨j.val - l, hk⟩, Fin.ext ?_⟩
    exact (window_val hn hs ⟨j.val - l, hk⟩).trans (Nat.add_sub_of_le (by omega))
  · rintro h ⟨k, hk⟩
    have heq := congrArg Fin.val hk
    simp only [window_val] at heq
    have := k.isLt
    omega

/-- The cells outside the source triangle become precisely the two zero corners. -/
theorem rotated_window_support {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    (i j : Fin n) :
    ¬ InTriangle i.rev (window hn hs j.rev) ↔
      i.val + j.val < l ∨ n + i.val ≤ j.val + r := by
  have hw := width_at_boundary hn hs
  have hi := i.isLt
  have hj := j.isLt
  simp only [inTriangle_iff_oneBased, window_val, Fin.val_rev]
  omega

private theorem margins_zero_outside {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (hl : ASTLeft T l) (hr : ASTRight T r) :
    ∀ i j, j ∉ Set.range (window hn hs) → T i j = 0 := by
  intro i j hj
  rcases (outside_window_iff hn hs j).mp hj with hj | hj
  · exact hl i j hj
  · exact hr i j hj

private theorem all_columns_one {n : ℕ} {A : Grid n n} (hA : AlternatingRows A)
    (hcol : ∀ j, columnSum A j = 0 ∨ columnSum A j = 1) :
    ∀ j, columnSum A j = 1 := by
  have total : (∑ j, columnSum A j) = (∑ _ : Fin n, (1 : ℤ)) := by
    unfold columnSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => hA.rowSum i)
  have deficit : (∑ j, (1 - columnSum A j)) = 0 := by
    rw [Finset.sum_sub_distrib, total, sub_self]
  have nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 - columnSum A j := by
    intro j _
    rcases hcol j with h | h <;> omega
  intro j
  have h := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp deficit j (Finset.mem_univ j)
  omega

theorem window_columns_one {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (lines : AlternatingRows T)
    (cols : ∀ j, columnSum T j = 0 ∨ columnSum T j = 1)
    (hl : ASTLeft T l) (hr : ASTRight T r) :
    ∀ j, columnSum T (window hn hs j) = 1 :=
  all_columns_one (lines.crop _ (margins_zero_outside hn hs hl hr))
    (fun j => cols (window hn hs j))

/-- On the maximal slice, the sum condition also recovers the topmost condition. -/
theorem topOne_iff_columnSums_at_boundary {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (lines : AlternatingRows T) (hl : ASTLeft T l) (hr : ASTRight T r) :
    (∀ j, TopOne (fun i => T i j)) ↔ (∀ j, columnSum T j = 0 ∨ columnSum T j = 1) := by
  constructor
  · intro top j
    exact columnSum_of_topOne _ (fun i => lines.signed i j) (lines.colAlt j) (top j)
  · intro cols j
    by_cases hj : j ∈ Set.range (window hn hs)
    · obtain ⟨k, rfl⟩ := hj
      have hsum := window_columns_one hn hs lines cols hl hr k
      exact ((sum_one_iff_endpoints _ (fun i => lines.signed i _) (lines.colAlt _)).mp hsum).2.1
    · intro i hi
      exact (hi.1 (margins_zero_outside hn hs hl hr i j hj)).elim

/-- At the maximal boundary, the first row forces both ASM sizes to be exact. -/
theorem asm_exact_boundary {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {A : Grid n n} (hA : IsASM A) (hl : ASMLeft A l) (hr : ASMRight A r) :
    ExactSize (ASMLeft A) l ∧ ExactSize (ASMRight A) r := by
  let firstRow : Fin n := ⟨0, by omega⟩
  have hfirst : ∃ j, A firstRow j ≠ 0 := by
    by_contra! h
    have hsum := hA.lines.rowSum firstRow
    simp [h] at hsum
  obtain ⟨j, hj⟩ := hfirst
  have left : l ≤ j.val := by
    by_contra! h
    exact hj (hl firstRow j (by simpa [firstRow] using h))
  have right : j.val + r < n := by
    by_contra! h
    exact hj (hr firstRow j (by simpa [firstRow] using h))
  constructor
  · refine ⟨hl, fun l' hl' => ?_⟩
    by_contra! h
    exact hj (hl' firstRow j (by dsimp [firstRow]; omega))
  · refine ⟨hr, fun r' hr' => ?_⟩
    by_contra! h
    exact hj (hr' firstRow j (by dsimp [firstRow]; omega))

/-- At the maximal boundary the endpoint columns of the AST window both sum to one. -/
theorem ast_exact_boundary {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (hT : IsAST T) (hl : ASTLeft T l) (hr : ASTRight T r) :
    ExactSize (ASTLeft T) l ∧ ExactSize (ASTRight T) r := by
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hw := width_at_boundary hn hs
  have hc := window_columns_one hn hs hT.lines hT.colSum hl hr
  constructor
  · refine ⟨hl, fun l' hl' => ?_⟩
    by_contra! h
    have hz (i : Fin n) : T i (window hn hs first) = 0 :=
      hl' i _ (by simpa [first] using h)
    have hfirst := hc first
    simp [columnSum, hz] at hfirst
  · refine ⟨hr, fun r' hr' => ?_⟩
    by_contra! h
    have hz (i : Fin n) : T i (window hn hs last) = 0 :=
      hr' i _ (by simp only [window_val, last]; omega)
    have hlast := hc last
    simp [columnSum, hz] at hlast


/-- Gangl Lemma 2.1 deletes the zero margins and turns the remaining square. -/
def toASM {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    (T : Grid n (width n)) : Grid n n :=
  rotate (crop (window hn hs) T)

/-- Gangl's inverse turns the square back and restores the zero margins. -/
noncomputable def toAST {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    (A : Grid n n) : Grid n (width n) :=
  pad (window hn hs) (rotate A)

theorem toASM_mem {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (hT : IsAST T) (hl : ASTLeft T l) (hr : ASTRight T r) :
    IsASM (toASM hn hs T) ∧ ASMLeft (toASM hn hs T) l ∧ ASMRight (toASM hn hs T) r := by
  refine ⟨⟨(hT.lines.crop _ (margins_zero_outside hn hs hl hr)).rotate, ?_⟩, ?_, ?_⟩
  · intro j
    calc
      columnSum (toASM hn hs T) j = columnSum (crop (window hn hs) T) j.rev :=
        columnSum_rotate _ _
      _ = columnSum T (window hn hs j.rev) := columnSum_crop _ _ _
      _ = 1 := window_columns_one hn hs hT.lines hT.colSum hl hr j.rev
  · intro i j hij
    exact hT.support _ _ ((rotated_window_support hn hs i j).mpr (Or.inl hij))
  · intro i j hij
    exact hT.support _ _ ((rotated_window_support hn hs i j).mpr (Or.inr hij))

theorem toAST_mem {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {A : Grid n n} (hA : IsASM A) (hl : ASMLeft A l) (hr : ASMRight A r) :
    IsAST (toAST hn hs A) ∧ ASTLeft (toAST hn hs A) l ∧ ASTRight (toAST hn hs A) r := by
  let e := window hn hs
  have lines : AlternatingRows (toAST hn hs A) := hA.lines.rotate.pad e
  have vanish := pad_outside e (rotate A)
  have left : ASTLeft (toAST hn hs A) l := fun i j hj =>
    vanish i j ((outside_window_iff hn hs j).mpr (Or.inl hj))
  have right : ASTRight (toAST hn hs A) r := fun i j hj =>
    vanish i j ((outside_window_iff hn hs j).mpr (Or.inr hj))
  have cols (j : Fin (width n)) :
      columnSum (toAST hn hs A) j = 0 ∨ columnSum (toAST hn hs A) j = 1 := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hj
      right
      change columnSum (pad e (rotate A)) (e k) = 1
      rw [columnSum_pad_inside, columnSum_rotate]
      exact hA.colSum k.rev
    · exact Or.inl (columnSum_pad_outside e (rotate A) j hj)
  have top := (topOne_iff_columnSums_at_boundary hn hs lines left right).mpr cols
  refine ⟨(isAST_iff_source _).mpr ⟨lines, ?_, top⟩, left, right⟩
  intro i j hT
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    have hgeom : i.rev.val + k.rev.val < l ∨ n + i.rev.val ≤ k.rev.val + r := by
      apply (rotated_window_support hn hs i.rev k.rev).mp
      simpa only [Fin.rev_rev] using hT
    change pad e (rotate A) i (e k) = 0
    rw [pad_inside]
    rcases hgeom with h | h
    · exact hl _ _ h
    · exact hr _ _ h
  · exact vanish i j hj

theorem toASM_toAST {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1) (A : Grid n n) :
    toASM hn hs (toAST hn hs A) = A := by
  simp only [toASM, toAST, crop_pad, rotate_rotate]

theorem toAST_toASM {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (hl : ASTLeft T l) (hr : ASTRight T r) :
    toAST hn hs (toASM hn hs T) = T := by
  simp only [toASM, toAST, rotate_rotate]
  exact pad_crop _ T (margins_zero_outside hn hs hl hr)

theorem inversion_toASM {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (hl : ASTLeft T l) (hr : ASTRight T r) :
    inversion (toASM hn hs T) = inversion T :=
  (inversion_rotate _).trans (inversion_crop _ T (margins_zero_outside hn hs hl hr))

/-- Gangl Lemma 2.1 preserves the number of minus ones. -/
theorem minusOnes_toASM {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1)
    {T : Grid n (width n)} (hl : ASTLeft T l) (hr : ASTRight T r) :
    minusOnes (toASM hn hs T) = minusOnes T :=
  (minusOnes_rotate _).trans (minusOnes_crop _ T (margins_zero_outside hn hs hl hr))

def ASTBoundary (n l r : ℕ) :=
  {T : Grid n (width n) // IsAST T ∧ ExactSize (ASTLeft T) l ∧ ExactSize (ASTRight T) r}

def ASMBoundary (n l r : ℕ) :=
  {A : Grid n n // IsASM A ∧ ExactSize (ASMLeft A) l ∧ ExactSize (ASMRight A) r}

/-- Gangl's bijection on the slice where the prescribed boundaries are exact. -/
noncomputable def exactBoundaryEquiv {n l r : ℕ} (hn : 1 ≤ n) (hs : l + r = n - 1) :
    ASTBoundary n l r ≃ ASMBoundary n l r where
  toFun T := by
    obtain ⟨hA, hl, hr⟩ := toASM_mem hn hs T.property.1 T.property.2.1.1 T.property.2.2.1
    exact ⟨toASM hn hs T.val, hA, asm_exact_boundary hn hs hA hl hr⟩
  invFun A := by
    obtain ⟨hT, hl, hr⟩ := toAST_mem hn hs A.property.1 A.property.2.1.1 A.property.2.2.1
    exact ⟨toAST hn hs A.val, hT, ast_exact_boundary hn hs hT hl hr⟩
  left_inv T := Subtype.ext (toAST_toASM hn hs T.property.2.1.1 T.property.2.2.1)
  right_inv A := Subtype.ext (toASM_toAST hn hs A.val)

def ASTFiber (n l r : ℕ) (m k : ℤ) :=
  {T : ASTBoundary n l r // triangleMinusOnes T.val = m ∧ triangleInversion T.val = k}

def ASMFiber (n l r : ℕ) (m k : ℤ) :=
  {A : ASMBoundary n l r // minusOnes A.val = m ∧ inversion A.val = k}

/-- Every pair of weights gives an equivalence on the exact maximal-boundary slice. -/
noncomputable def maximalBoundaryFiberEquiv {n l r : ℕ} (hn : 1 ≤ n)
    (hs : l + r = n - 1) (m k : ℤ) : ASTFiber n l r m k ≃ ASMFiber n l r m k := by
  refine (exactBoundaryEquiv hn hs).subtypeEquiv ?_
  intro T
  change (triangleMinusOnes T.val = m ∧ triangleInversion T.val = k) ↔
    (minusOnes (toASM hn hs T.val) = m ∧ inversion (toASM hn hs T.val) = k)
  rw [triangleMinusOnes_eq T.property.1.support, triangleInversion_eq T.property.1.support,
    minusOnes_toASM hn hs T.property.2.1.1 T.property.2.2.1,
    inversion_toASM hn hs T.property.2.1.1 T.property.2.2.1]


private def signedCode (x : ℤ) : Fin 3 :=
  if x = -1 then 0 else if x = 0 then 1 else 2

private theorem signedCode_inj {x y : ℤ} (hx : Signed x) (hy : Signed y)
    (h : signedCode x = signedCode y) : x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | contradiction

private theorem finite_of_signed {n w : ℕ} {p : Grid n w → Prop}
    (hs : ∀ A, p A → ∀ i j, Signed (A i j)) : Finite {A // p A} := by
  let code : {A // p A} → (Fin n → Fin w → Fin 3) :=
    fun A i j => signedCode (A.val i j)
  apply Finite.of_injective code
  intro A B h
  apply Subtype.ext
  funext i j
  exact signedCode_inj (hs A.val A.property i j) (hs B.val B.property i j)
    (congrFun (congrFun h i) j)

instance (n l r : ℕ) : Finite (ASTBoundary n l r) :=
  finite_of_signed (fun _ h => h.1.lines.signed)

instance (n l r : ℕ) : Finite (ASMBoundary n l r) :=
  finite_of_signed (fun _ h => h.1.lines.signed)

instance (n l r : ℕ) (m k : ℤ) : Finite (ASTFiber n l r m k) :=
  Finite.of_injective Subtype.val Subtype.val_injective

instance (n l r : ℕ) (m k : ℤ) : Finite (ASMFiber n l r m k) :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem maximalBoundary_counts {n l r : ℕ} (hn : 1 ≤ n)
    (hs : l + r = n - 1) (m k : ℤ) :
    Nat.card (ASTFiber n l r m k) = Nat.card (ASMFiber n l r m k) :=
  Nat.card_congr (maximalBoundaryFiberEquiv hn hs m k)


end D5.S3.Combinatorics.Latin.MaximalASMBoundary
