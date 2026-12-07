/- GID: D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The ordinary distance polynomial and bounded integrality criterion for recursive C-graphs. -/

import D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation
import D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Ordinary distance spectra of recursive C-graphs

The ordinary-distance clause of Open Problem 14.6 in arXiv:2611.06981v1
asks for the quotient-matrix theory and an integrality criterion.
`MandalMannaDQDilworthRefutation` supplies the native C-graph of arXiv:2610.08599v1, §1.
Counting complements from the last creation block gives a single distance rule for
both parities. The quotient continuant reuses the adjacent-difference and
weighted path-matching identities from `MandalMannaDQQuotientDeterminant`.

The determinant factorization and the lattice criterion are the contents
of `registered_result` (#37186).
-/

open Matrix Polynomial
open scoped BigOperators Classical
open D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation
open D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant

namespace D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

section NativeCoordinates

private theorem vertices_nonempty (rev : List ℕ) (h : rev ≠ [])
    (hpos : ∀ a ∈ rev, 0 < a) : Nonempty (Vertices rev) := by
  cases rev with
  | nil => contradiction
  | cons a rest =>
    exact ⟨Sum.inr ⟨0, hpos a (by simp)⟩⟩

private theorem blockIndex_bounds (rev : List ℕ) (v : Vertices rev) :
    1 ≤ blockIndex rev v ∧ blockIndex rev v ≤ rev.length := by
  induction rev with
  | nil => exact PEmpty.elim v
  | cons a rest ih =>
    rcases v with v | v
    · have h := ih v
      simp only [blockIndex, List.length_cons]
      omega
    · simp [blockIndex]

/-- The number of complements since the block was created determines the
adjacency of distinct vertices in that block and its earlier neighbours. -/
private theorem adjacency_parity (rev : List ℕ) (u v : Vertices rev) :
    (reverseCGraph rev).Adj u v ↔
      u ≠ v ∧ (if blockIndex rev u = blockIndex rev v then
        (rev.length - max (blockIndex rev u) (blockIndex rev v)) % 2 = 1
      else (rev.length - max (blockIndex rev u) (blockIndex rev v)) % 2 = 0) := by
  induction rev with
  | nil => exact PEmpty.elim u
  | cons a rest ih =>
    rcases u with u | u <;> rcases v with v | v
    · have hu := blockIndex_bounds rest u
      have hv := blockIndex_bounds rest v
      change ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj (.inl u) (.inl v) ↔ _
      rw [SimpleGraph.compl_adj, SimpleGraph.sum_adj_inl, ih]
      have hs : ((Sum.inl u : Vertices (a :: rest)) ≠ Sum.inl v) ↔ u ≠ v := by
        change (Sum.inl u : Vertices rest ⊕ Fin a) ≠ Sum.inl v ↔ u ≠ v
        simp
      simp only [blockIndex, List.length_cons, hs]
      by_cases h : u = v
      · simp [h]
      by_cases b : blockIndex rest u = blockIndex rest v
      · simp [h, b]
        omega
      · simp only [h, ne_eq, not_false_eq_true, true_and, b, ite_false]
        have hm : max (blockIndex rest u) (blockIndex rest v) ≤ rest.length :=
          max_le hu.2 hv.2
        omega
    · have hu := blockIndex_bounds rest u
      change ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj (.inl u) (.inr v) ↔ _
      simp only [SimpleGraph.compl_adj, SimpleGraph.sum_adj, not_false_eq_true, and_true,
        blockIndex, List.length_cons, Sum.inl_ne_inr, true_and]
      have h : blockIndex rest u < rest.length + 1 := by omega
      have hs : (Sum.inl u : Vertices (a :: rest)) ≠ Sum.inr v := Sum.inl_ne_inr
      simp [h.ne, max_eq_right h.le]
    · have hv := blockIndex_bounds rest v
      change ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj (.inr u) (.inl v) ↔ _
      simp only [SimpleGraph.compl_adj, SimpleGraph.sum_adj, not_false_eq_true, and_true,
        blockIndex, List.length_cons, Sum.inr_ne_inl, true_and]
      have h : blockIndex rest v < rest.length + 1 := by omega
      have hs : (Sum.inr u : Vertices (a :: rest)) ≠ Sum.inl v := Sum.inr_ne_inl
      simp [h.ne', max_eq_left h.le]
    · change ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj (.inr u) (.inr v) ↔ _
      simp [SimpleGraph.compl_adj, SimpleGraph.sum_adj_inr, blockIndex, SimpleGraph.top_adj]

private theorem reverseCGraph_connected (a : ℕ) (rest : List ℕ)
    (ha : 0 < a) (hr : Nonempty (Vertices rest)) :
    (reverseCGraph (a :: rest)).Connected := by
  obtain ⟨w⟩ := hr
  let z : Fin a := ⟨0, ha⟩
  have cross (u : Vertices rest) (v : Fin a) :
      (reverseCGraph (a :: rest)).Adj (.inl u) (.inr v) := by
    change ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj _ _
    simp [SimpleGraph.compl_adj, SimpleGraph.sum_adj]
  have reach (u : Vertices (a :: rest)) :
      (reverseCGraph (a :: rest)).Reachable u (.inr z) := by
    rcases u with u | u
    · exact (cross u z).reachable
    · exact (cross w u).symm.reachable.trans (cross w z).reachable
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun u v => (reach u).trans (reach v).symm, ⟨Sum.inr z⟩⟩

private theorem reverseCGraph_dist (a : ℕ) (rest : List ℕ)
    (ha : 0 < a) (hr : Nonempty (Vertices rest)) (u v : Vertices (a :: rest)) :
    (reverseCGraph (a :: rest)).dist u v =
      if u = v then 0 else if (reverseCGraph (a :: rest)).Adj u v then 1 else 2 := by
  have hc := reverseCGraph_connected a rest ha hr
  obtain ⟨w⟩ := hr
  let z : Fin a := ⟨0, ha⟩
  have cross (u : Vertices rest) (v : Fin a) :
      (reverseCGraph (a :: rest)).Adj (.inl u) (.inr v) := by
    change ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj _ _
    simp [SimpleGraph.compl_adj, SimpleGraph.sum_adj]
  split_ifs with he hA
  · subst v
    exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hA
  · refine Nat.le_antisymm ?_ (hc.one_lt_dist_of_ne_of_not_adj he hA)
    rcases u with u | u <;> rcases v with v | v
    · exact SimpleGraph.dist_le (.cons (cross u z) (.cons (cross v z).symm .nil))
    · exact (hA (cross u v)).elim
    · exact (hA (cross v u).symm).elim
    · exact SimpleGraph.dist_le (.cons (cross w u).symm (.cons (cross w v) .nil))

/-- The reverse-list coordinate of a vertex, with its index within its creation block. -/
private def reverseCoordinates : (rev : List ℕ) → Vertices rev ≃ (Σ i : Fin rev.length, Fin rev[i])
  | [] =>
    { toFun := PEmpty.elim
      invFun := fun s => Fin.elim0 s.1
      left_inv := fun v => PEmpty.elim v
      right_inv := fun s => Fin.elim0 s.1 }
  | a :: rest =>
    { toFun := fun v => match v with
      | .inr x => ⟨0, x⟩
      | .inl x => let s := reverseCoordinates rest x; ⟨s.1.succ, s.2⟩
      invFun := fun s => Fin.cases
        (motive := fun i => Fin (a :: rest)[i] → (Vertices rest ⊕ Fin a))
        Sum.inr (fun i x => Sum.inl ((reverseCoordinates rest).symm ⟨i, x⟩)) s.1 s.2
      left_inv := by
        intro v
        rcases v with v | v
        · dsimp only
          rw [Fin.cases_succ]
          simp
        · rfl
      right_inv := by
        rintro ⟨i, x⟩
        revert x
        induction i using Fin.cases with
        | zero =>
          intro x
          rfl
        | succ j =>
          intro x
          dsimp only
          rw [Fin.cases_succ]
          exact congrArg (fun s : (Σ i : Fin rest.length, Fin rest[i]) =>
            (⟨s.1.succ, s.2⟩ : Σ i : Fin (a :: rest).length, Fin (a :: rest)[i]))
            ((reverseCoordinates rest).apply_symm_apply ⟨j, x⟩) }

private theorem reverseCoordinates_index (rev : List ℕ) (v : Vertices rev) :
    (reverseCoordinates rev v).1.val + blockIndex rev v = rev.length := by
  induction rev with
  | nil => exact PEmpty.elim v
  | cons a rest ih =>
    rcases v with v | v
    · have h := ih v
      simp only [reverseCoordinates, Equiv.coe_fn_mk, Fin.val_succ, blockIndex, List.length_cons]
      omega
    · simp [reverseCoordinates, blockIndex]

private instance vertexFintype (rev : List ℕ) : Fintype (Vertices rev) :=
  Fintype.ofEquiv _ (reverseCoordinates rev).symm

/-- Chronological zero-based creation-block index. -/
private def chronologicalIndex (alpha : List ℕ) : Fin alpha.reverse.length ≃ Fin alpha.length :=
  (finCongr List.length_reverse).trans Fin.revPerm

private theorem chronologicalIndex_val (alpha : List ℕ) (i : Fin alpha.reverse.length) :
    (chronologicalIndex alpha i).val = alpha.length - 1 - i.val := by
  simp [chronologicalIndex, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- Reindex native vertices by creation block and position within the block. -/
def chronologicalCoordinates (alpha : List ℕ) :
    Vertices alpha.reverse ≃ (Σ i : Fin alpha.length, Fin alpha[i]) :=
  (reverseCoordinates alpha.reverse).trans
    (Equiv.sigmaCongr (chronologicalIndex alpha) fun i =>
      finCongr (by
        change alpha.reverse[i.val] = alpha[(chronologicalIndex alpha i).val]
        rw [List.getElem_reverse]
        congr 1
        exact (chronologicalIndex_val alpha i).symm))

private theorem chronologicalCoordinates_index (alpha : List ℕ) (v : Vertices alpha.reverse) :
    (chronologicalCoordinates alpha v).1.val + 1 = blockIndex alpha.reverse v := by
  have h := reverseCoordinates_index alpha.reverse v
  have h₁ := blockIndex_bounds alpha.reverse v
  change (chronologicalIndex alpha (reverseCoordinates alpha.reverse v).1).val + 1 = _
  rw [chronologicalIndex_val]
  simp only [List.length_reverse] at h h₁
  omega

/-- Source's distances within a block and across two blocks in chronological indexing. -/
def cNat (m i : ℕ) : ℕ := if (m - 1 - i) % 2 = 0 then 2 else 1
/-- Distance between distinct blocks when the later block has index `i`. -/
def rNat (m i : ℕ) : ℕ := 3 - cNat m i

/-- The distance matrix in creation-block coordinates. -/
def blockDistance {n : ℕ} (a : Fin n → ℕ) (c r : ℕ → ℕ) :
    Matrix (Σ i : Fin n, Fin (a i)) (Σ i : Fin n, Fin (a i)) ℕ :=
  fun u v => if u = v then 0 else if u.1 = v.1 then c u.1.val
    else r (max u.1.val v.1.val)

private theorem cGraph_dist_formula (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) (u v : Vertices alpha.reverse) :
    (cGraph alpha).dist u v =
      blockDistance (fun i => alpha[i]) (cNat alpha.length) (rNat alpha.length)
        (chronologicalCoordinates alpha u) (chronologicalCoordinates alpha v) := by
  have hrlen : 2 ≤ alpha.reverse.length := by simpa
  have hpos : ∀ x ∈ alpha.reverse, 0 < x := by
    intro x hx
    exact ha x (List.mem_reverse.mp hx)
  have hd : (cGraph alpha).dist u v =
      if u = v then 0 else if (cGraph alpha).Adj u v then 1 else 2 := by
    unfold cGraph
    generalize h : alpha.reverse = rev at u v hrlen hpos ⊢
    cases rev with
    | nil => simp at hrlen
    | cons a rest =>
      exact reverseCGraph_dist a rest (hpos a (by simp))
        (vertices_nonempty rest (by intro h; simp [h] at hrlen)
          (fun x hx => hpos x (by simp [hx]))) u v
  rw [hd]
  let i := (chronologicalCoordinates alpha u).1
  let j := (chronologicalCoordinates alpha v).1
  have hi := chronologicalCoordinates_index alpha u
  have hj := chronologicalCoordinates_index alpha v
  change i.val + 1 = _ at hi
  change j.val + 1 = _ at hj
  have hmax : alpha.reverse.length - max (blockIndex alpha.reverse u) (blockIndex alpha.reverse v) =
      alpha.length - 1 - max i.val j.val := by
    rw [List.length_reverse, ← hi, ← hj]
    omega
  have hblock : blockIndex alpha.reverse u = blockIndex alpha.reverse v ↔ i = j := by
    rw [← hi, ← hj, Fin.ext_iff]
    omega
  have hadj := adjacency_parity alpha.reverse u v
  simp only [hmax, hblock] at hadj
  change (cGraph alpha).Adj u v ↔ _ at hadj
  simp only [blockDistance, (chronologicalCoordinates alpha).injective.eq_iff]
  change _ = (if u = v then 0 else if i = j then cNat alpha.length i.val
    else rNat alpha.length (max i.val j.val))
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ite_false, ne_eq, not_false_eq_true, true_and] at hadj ⊢
    simp only [hadj]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, max_self, cNat]
      split_ifs <;> omega
    · simp only [hij, ite_false, rNat, cNat]
      split_ifs <;> omega

/-- Native shortest paths as rational matrix entries. -/
noncomputable def nativeDistance (alpha : List ℕ) : Matrix (Vertices alpha.reverse) (Vertices alpha.reverse) ℚ :=
  fun u v => ((cGraph alpha).dist u v : ℚ)

private theorem nativeDistance_reindex (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) :
    Matrix.reindex (chronologicalCoordinates alpha) (chronologicalCoordinates alpha)
      (nativeDistance alpha) =
      (blockDistance (fun i => alpha[i]) (cNat alpha.length) (rNat alpha.length)).map (Nat.castRingHom ℚ) := by
  ext u v : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, nativeDistance, Matrix.map_apply]
  rw [cGraph_dist_formula alpha hm ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private theorem vertex_count (alpha : List ℕ) :
    Fintype.card (Vertices alpha.reverse) = ∑ i : Fin alpha.length, alpha[i] := by
  rw [Fintype.card_congr (chronologicalCoordinates alpha), Fintype.card_sigma]
  simp

end NativeCoordinates

section QuotientFactorization

private abbrev Tail {n : ℕ} (a : Fin n → ℕ) := Σ i : Fin n, Fin (a i - 1)

/-- Split the representative (coordinate zero) from every creation block. -/
private def splitEquiv {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    (Fin n ⊕ Tail a) ≃ Σ i : Fin n, Fin (a i) :=
  ((Equiv.sigmaUnique (Fin n) (fun _ => Fin 1)).symm.sumCongr (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib (fun _ : Fin n => Fin 1) (fun i => Fin (a i - 1))).symm.trans
      (Equiv.sigmaCongrRight fun i =>
        (finSumFinEquiv (m := 1) (n := a i - 1)).trans (finCongr (by have := ha i; omega))))

private def owner {n : ℕ} {a : Fin n → ℕ} : Fin n ⊕ Tail a → Fin n
  | .inl i => i
  | .inr t => t.1

private theorem splitEquiv_owner {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i)
    (u : Fin n ⊕ Tail a) : (splitEquiv a ha u).1 = owner u := by
  cases u <;> rfl

section Matrix
variable {n : ℕ} (a : Fin n → ℕ) (c r : ℕ → ℚ)

/-- Constant block entries, including the within-block entry before subtracting
the diagonal. -/
private def blockWeight (i j : Fin n) : ℚ :=
  if i = j then c i.val else r (max i.val j.val)

/-- Equitable ordinary-distance quotient, with the size of the column block. -/
def Q : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (a j : ℚ) * blockWeight c r i j - if i = j then c i.val else 0

private def splitDistance : Matrix (Fin n ⊕ Tail a) (Fin n ⊕ Tail a) ℚ :=
  fun u v => blockWeight c r (owner u) (owner v) - if u = v then c (owner u).val else 0

private def incidence : Matrix (Tail a) (Fin n) ℚ :=
  fun t i => if t.1 = i then 1 else 0

private def localDiagonal : Matrix (Tail a) (Tail a) ℚ :=
  Matrix.diagonal fun t => -c t.1.val

private def crossBlock : Matrix (Fin n) (Tail a) ℚ :=
  fun i t => blockWeight c r i t.1

private def representativeBlock : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => blockWeight c r i j - if i = j then c i.val else 0

private def tailRepBlock : Matrix (Tail a) (Fin n) ℚ :=
  fun t i => blockWeight c r t.1 i

private def tailBlock : Matrix (Tail a) (Tail a) ℚ :=
  fun t s => blockWeight c r t.1 s.1 - if t = s then c t.1.val else 0

private theorem splitDistance_blocks :
    splitDistance a c r =
      Matrix.fromBlocks (representativeBlock c r) (crossBlock a c r)
        (tailRepBlock a c r) (tailBlock a c r) := by
  ext (i | i) (j | j) <;>
    simp [splitDistance, owner, representativeBlock, crossBlock, tailRepBlock, tailBlock]

private theorem cross_incidence (i j : Fin n) :
    (crossBlock a c r * incidence a) i j =
      ((a j - 1 : ℕ) : ℚ) * blockWeight c r i j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp [crossBlock, incidence, mul_ite, Finset.sum_ite_eq', mul_comm]

private theorem tail_incidence (t : Tail a) (j : Fin n) :
    (tailBlock a c r * incidence a) t j =
      ((a j - 1 : ℕ) : ℚ) * blockWeight c r t.1 j -
        (if t.1 = j then c t.1.val else 0) := by
  rw [Matrix.mul_apply]
  simp only [tailBlock, incidence, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_sigma]
    simp [mul_ite, Finset.sum_ite_eq', mul_comm]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

private theorem incidence_mul (M : Matrix (Fin n) (Fin n) ℚ) (t : Tail a) (j : Fin n) :
    (incidence a * M) t j = M t.1 j := by
  simp [Matrix.mul_apply, incidence, ite_mul, Finset.sum_ite_eq]

private theorem incidence_cross (t s : Tail a) :
    (incidence a * crossBlock a c r) t s = blockWeight c r t.1 s.1 := by
  simp [Matrix.mul_apply, incidence, crossBlock, ite_mul, Finset.sum_ite_eq]

private theorem quotient_entry (i j : Fin n) :
    Q a c r i j = if i = j then ((a i : ℚ) - 1) * c i.val
      else (a j : ℚ) * r (max i.val j.val) := by
  by_cases h : i = j
  · subst j
    simp [Q, blockWeight]
    ring
  · simp [Q, blockWeight, h]

private theorem split_charpoly (ha : ∀ i, 0 < a i) :
    (splitDistance a c r).charpoly =
      (Q a c r).charpoly * ∏ i : Fin n, (X + C (c i.val)) ^ (a i - 1) := by
  let P : Matrix (Fin n ⊕ Tail a) (Fin n ⊕ Tail a) ℚ :=
    Matrix.fromBlocks 1 0 (incidence a) 1
  let B : Matrix (Fin n ⊕ Tail a) (Fin n ⊕ Tail a) ℚ :=
    Matrix.fromBlocks (Q a c r) (crossBlock a c r) 0 (localDiagonal a c)
  have hp : P.det ≠ 0 := by
    simp [P, Matrix.det_fromBlocks_zero₁₂]
  have hDP : splitDistance a c r * P = P * B := by
    rw [splitDistance_blocks]
    dsimp [P, B]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
    refine ⟨?_, trivial, ?_, ?_⟩
    · ext i j : 1
      rw [Matrix.add_apply, cross_incidence]
      simp only [representativeBlock, Q]
      rw [Nat.cast_sub (Nat.one_le_of_lt (ha j))]
      push_cast
      ring
    · ext t j : 1
      rw [Matrix.add_apply, tail_incidence, incidence_mul]
      simp only [tailRepBlock, Q]
      rw [Nat.cast_sub (Nat.one_le_of_lt (ha j))]
      push_cast
      ring
    · ext t s : 1
      rw [Matrix.add_apply, incidence_cross]
      simp only [tailBlock, localDiagonal, Matrix.diagonal_apply]
      split_ifs <;> ring
  rw [Matrix.charpoly_eq_of_mul_eq_mul hp hDP]
  dsimp [B]
  rw [Matrix.charpoly_fromBlocks_zero₂₁]
  congr 1
  rw [localDiagonal, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  simp [sub_eq_add_neg]

end Matrix

private theorem blockDistance_split {n : ℕ} (a : Fin n → ℕ) (c r : ℕ → ℕ)
    (ha : ∀ i, 0 < a i) :
    Matrix.reindex (splitEquiv a ha).symm (splitEquiv a ha).symm
      ((blockDistance a c r).map (Nat.castRingHom ℚ)) =
        splitDistance a (fun i => c i) (fun i => r i) := by
  ext u v : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.map_apply,
    blockDistance, splitEquiv_owner, (splitEquiv a ha).injective.eq_iff]
  by_cases huv : u = v
  · subst v
    simp [splitDistance, blockWeight]
  · by_cases hij : owner u = owner v
    · simp [splitDistance, blockWeight, huv, hij]
    · simp [splitDistance, blockWeight, huv, hij]

private theorem native_charpoly_factor (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) :
    (nativeDistance alpha).charpoly =
      (Q (fun i : Fin alpha.length => alpha[i]) (fun i => cNat alpha.length i) (fun i => rNat alpha.length i)).charpoly *
        ∏ i : Fin alpha.length, (X + C (cNat alpha.length i.val : ℚ)) ^ (alpha[i] - 1) := by
  let a : Fin alpha.length → ℕ := fun i => alpha[i]
  have hpos : ∀ i, 0 < a i := fun i => ha _ (List.getElem_mem _)
  rw [← Matrix.charpoly_reindex (chronologicalCoordinates alpha), nativeDistance_reindex alpha hm ha]
  rw [← Matrix.charpoly_reindex (splitEquiv a hpos).symm, blockDistance_split a _ _ hpos]
  simpa only [a] using split_charpoly a (fun i => (cNat alpha.length i : ℚ))
    (fun i => (rNat alpha.length i : ℚ)) hpos

private noncomputable def bOrd {n : ℕ} (a : Fin n → ℕ) (c : ℕ → ℚ) (i : ℕ) : ℚ[X] :=
  (X + C (c i)) * C ((blockSizes a i : ℚ)⁻¹) - C (c i)

private noncomputable def P {n : ℕ} (a : Fin n → ℕ) (c r : ℕ → ℚ) : ℚ[X] :=
  (∏ i : Fin n, C (a i : ℚ)) *
    continuant (diagonalWeight n (bOrd a c) (fun i => C (r i)))
      (edgeWeight (bOrd a c) (fun i => C (r i))) n

private theorem quotient_charmatrix {n : ℕ} (a : Fin n → ℕ) (c r : ℕ → ℚ)
    (ha : ∀ i, 0 < a i) :
    (Q a c r).charmatrix =
      dense n (bOrd a c) (fun i => C (r i)) *
        Matrix.diagonal (fun j : Fin n => C (a j : ℚ)) := by
  ext i j : 1
  rw [Matrix.mul_diagonal, Matrix.charmatrix_apply, quotient_entry]
  by_cases h : i = j
  · subst j
    have hn : (a i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (ha i))
    have hi : C ((a i : ℚ)⁻¹) * C (a i : ℚ) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hn, C_1]
    simp only [Matrix.diagonal_apply_eq, dense, ite_true, bOrd, blockSizes, i.isLt, dite_true, C_mul, C_sub, C_1]
    simp only [sub_mul, mul_assoc, hi, mul_one]
    ring
  · simp [dense, h, C_mul, mul_comm]

private theorem quotient_continuant {n : ℕ} (a : Fin n → ℕ) (c r : ℕ → ℚ)
    (ha : ∀ i, 0 < a i) :
    (Q a c r).charpoly = P a c r := by
  rw [Matrix.charpoly, quotient_charmatrix a c r ha, Matrix.det_mul, Matrix.det_diagonal,
    dense_det_eq_tridiagonal, tridiagonal_det_eq_matchingSum, matchingSum_eq_continuant, mul_comm]
  rfl

private theorem native_continuant_factor (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) :
    (nativeDistance alpha).charpoly =
      P (fun i : Fin alpha.length => alpha[i])
        (fun i => cNat alpha.length i) (fun i => rNat alpha.length i) *
        ∏ i : Fin alpha.length, (X + C (cNat alpha.length i.val : ℚ)) ^ (alpha[i] - 1) := by
  rw [native_charpoly_factor alpha hm ha, quotient_continuant]
  intro i
  exact ha _ (List.getElem_mem _)

end QuotientFactorization

section Integrality

/-- Native shortest paths as real matrix entries. -/
noncomputable def realDistance (alpha : List ℕ) :
    Matrix (Vertices alpha.reverse) (Vertices alpha.reverse) ℝ :=
  fun u v => ((cGraph alpha).dist u v : ℝ)

private theorem realDistance_eq_map (alpha : List ℕ) :
    realDistance alpha = (nativeDistance alpha).map (Rat.castHom ℝ) := by
  ext u v : 1
  simp [realDistance, nativeDistance, Matrix.map_apply]

private theorem realDistance_hermitian (alpha : List ℕ) :
    (realDistance alpha).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext u v : 1
  exact congrArg Nat.cast (SimpleGraph.dist_comm (G := cGraph alpha) (u := v) (v := u))

private theorem realDistance_charpoly (alpha : List ℕ) :
    (realDistance alpha).charpoly = (nativeDistance alpha).charpoly.map (Rat.castHom ℝ) := by
  rw [realDistance_eq_map, Matrix.charpoly_map]

private theorem native_eigenvalue_iff (alpha : List ℕ) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (realDistance alpha)) μ ↔
      (realDistance alpha).charpoly.IsRoot μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

/-- The absolute eigenvalue bound from at most two per off-diagonal entry. -/
def orderBound (alpha : List ℕ) : ℕ := 2 * ((∑ i : Fin alpha.length, alpha[i]) - 1)

private theorem native_dist_le_two (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) (u v : Vertices alpha.reverse) :
    (cGraph alpha).dist u v ≤ 2 := by
  rw [cGraph_dist_formula alpha hm ha]
  unfold blockDistance
  split_ifs with h₁ h₂
  · omega
  · simp only [cNat]
    split_ifs <;> omega
  · simp only [rNat, cNat]
    split_ifs <;> omega

private theorem native_root_bound (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) (μ : ℝ) (hμ : (realDistance alpha).charpoly.IsRoot μ) :
    |μ| ≤ (orderBound alpha : ℝ) := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball ((native_eigenvalue_iff alpha μ).mpr hμ)
  rw [mem_closedBall_iff_norm', show realDistance alpha i i = 0 by
    simp [realDistance, SimpleGraph.dist_self], zero_sub, norm_neg, Real.norm_eq_abs] at hi
  apply hi.trans
  calc
    ∑ j ∈ Finset.univ.erase i, ‖realDistance alpha i j‖ ≤
        ∑ _j ∈ Finset.univ.erase i, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [realDistance, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast native_dist_le_two alpha hm ha i j
    _ = (orderBound alpha : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, orderBound, vertex_count, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- Lattice polynomial over the exact closed integer interval. -/
noncomputable def lattice (B : ℕ) (m : ℕ) : ℚ[X] :=
  ∏ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (X - C (k : ℚ)) ^ m

private noncomputable def realLattice (B : ℕ) (m : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (X - C (k : ℝ)) ^ m

private theorem lattice_map (B m : ℕ) :
    (lattice B m).map (Rat.castHom ℝ) = realLattice B m := by
  simp [lattice, realLattice, Polynomial.map_prod]

private theorem lattice_real_ne_zero (B m : ℕ) : realLattice B m ≠ 0 := by
  classical
  unfold realLattice
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

private theorem lattice_real_root (B m : ℕ) {x : ℝ} (hx : (realLattice B m).IsRoot x) :
    ∃ k : ℤ, k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) ∧ x = (k : ℝ) := by
  simp only [Polynomial.IsRoot.def, realLattice, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff] at hx
  obtain ⟨k, hk, h⟩ := hx
  exact ⟨k, hk, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)⟩

/-- Root multiplicities of a split monic polynomial of degree m fit the
lattice product precisely when every root is an integer in the interval. -/
private theorem bounded_lattice_iff (p : ℚ[X]) (B m : ℕ) (hp : p.Monic)
    (hs : (p.map (Rat.castHom ℝ)).Splits)
    (hd : p.natDegree ≤ m)
    (hb : ∀ x : ℝ, (p.map (Rat.castHom ℝ)).IsRoot x → |x| ≤ (B : ℝ)) :
    (∀ x : ℝ, (p.map (Rat.castHom ℝ)).IsRoot x → ∃ k : ℤ, x = (k : ℝ)) ↔
      p ∣ lattice B m := by
  let f := Rat.castHom ℝ
  have hf : (p.map f).Monic := hp.map f
  have hq : realLattice B m ≠ 0 := lattice_real_ne_zero B m
  rw [← Polynomial.map_dvd_map f f.injective hp, lattice_map]
  constructor
  · intro H
    apply hs.dvd_of_roots_le_roots hf.ne_zero
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ (p.map f).roots
    · have hr : (p.map f).IsRoot x := Polynomial.isRoot_of_mem_roots hx
      obtain ⟨k, hk⟩ := H x hr
      have hbound := hb x hr
      have hkI : k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
        rw [hk, abs_le] at hbound
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2⟩
      have hdvd : (X - C x) ^ m ∣ realLattice B m := by
        rw [hk]
        exact Finset.dvd_prod_of_mem _ hkI
      have hmul : m ≤ rootMultiplicity x (realLattice B m) :=
        (Polynomial.le_rootMultiplicity_iff hq).mpr hdvd
      have hcount : (p.map f).roots.count x ≤ m := by
        calc
          _ ≤ (p.map f).roots.card := Multiset.count_le_card _ _
          _ ≤ (p.map f).natDegree := Polynomial.card_roots' _
          _ = p.natDegree := Polynomial.natDegree_map_eq_of_injective f.injective _
          _ ≤ m := hd
      exact hcount.trans (by rwa [Polynomial.count_roots])
    · change (p.map f).roots.count x ≤ _
      rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _
  · intro h x hx
    have hr : (realLattice B m).IsRoot x := by
      obtain ⟨q, hq⟩ := h
      rw [hq, Polynomial.IsRoot.def, Polynomial.eval_mul, hx.eq_zero, zero_mul]
    obtain ⟨k, _, hk⟩ := lattice_real_root B m hr
    exact ⟨k, hk⟩

/-- Block sizes times the column-normalized ordinary-distance continuant. -/
noncomputable def quotientP (alpha : List ℕ) : ℚ[X] :=
  P (fun i : Fin alpha.length => alpha[i])
    (fun i => cNat alpha.length i) (fun i => rNat alpha.length i)

/-- The product of the block-local characteristic factors. -/
noncomputable def localP (alpha : List ℕ) : ℚ[X] :=
  ∏ i : Fin alpha.length, (X + C (cNat alpha.length i.val : ℚ)) ^ (alpha[i] - 1)

private theorem real_factor (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) :
    (realDistance alpha).charpoly =
      (quotientP alpha).map (Rat.castHom ℝ) * (localP alpha).map (Rat.castHom ℝ) := by
  rw [realDistance_charpoly, native_continuant_factor alpha hm ha]
  simp [quotientP, localP]

private theorem localP_integral (alpha : List ℕ) (x : ℝ)
    (hx : ((localP alpha).map (Rat.castHom ℝ)).IsRoot x) :
    ∃ k : ℤ, x = (k : ℝ) := by
  simp only [localP, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, map_natCast, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff] at hx
  obtain ⟨i, _, hi⟩ := hx
  refine ⟨-(cNat alpha.length i.val : ℤ), ?_⟩
  have h := eq_zero_of_pow_eq_zero hi
  simp at h
  push_cast
  linarith

private theorem integral_lattice (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) :
    (∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (realDistance alpha)) x →
      ∃ k : ℤ, x = (k : ℝ)) ↔
      quotientP alpha ∣ lattice (orderBound alpha) alpha.length := by
  have hP : quotientP alpha =
      (Q (fun i : Fin alpha.length => alpha[i])
        (fun i => cNat alpha.length i) (fun i => rNat alpha.length i)).charpoly := by
    symm
    exact quotient_continuant _ _ _ (fun i => ha _ (List.getElem_mem _))
  have hp : (quotientP alpha).Monic := hP ▸ Matrix.charpoly_monic _
  have hd : (quotientP alpha).natDegree ≤ alpha.length := by
    rw [hP, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hD := real_factor alpha hm ha
  have hroot (x : ℝ) (hx : ((quotientP alpha).map (Rat.castHom ℝ)).IsRoot x) :
      (realDistance alpha).charpoly.IsRoot x := by
    rw [hD, Polynomial.IsRoot.def, Polynomial.eval_mul, hx.eq_zero, zero_mul]
  have hs : ((quotientP alpha).map (Rat.castHom ℝ)).Splits := by
    apply (realDistance_hermitian alpha).splits_charpoly.of_dvd
      (Matrix.charpoly_monic _).ne_zero
    rw [hD]
    exact dvd_mul_right _ _
  rw [← bounded_lattice_iff _ _ _ hp hs hd
    (fun x hx => native_root_bound alpha hm ha x (hroot x hx))]
  constructor
  · intro h x hx
    exact h x ((native_eigenvalue_iff alpha x).mpr (hroot x hx))
  · intro h x hx
    have hr := (native_eigenvalue_iff alpha x).mp hx
    rw [hD, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at hr
    rcases hr with hq | hl
    · exact h x hq
    · exact localP_integral alpha x hl

end Integrality

private theorem cGraph_connected (alpha : List ℕ) (hm : 2 ≤ alpha.length)
    (ha : ∀ x ∈ alpha, 0 < x) : (cGraph alpha).Connected := by
  have hrlen : 2 ≤ alpha.reverse.length := by simpa
  have hpos : ∀ x ∈ alpha.reverse, 0 < x := fun x hx => ha x (List.mem_reverse.mp hx)
  unfold cGraph
  generalize h : alpha.reverse = rev at hrlen hpos ⊢
  cases rev with
  | nil => simp at hrlen
  | cons a rest =>
    exact reverseCGraph_connected a rest (hpos a (by simp))
      (vertices_nonempty rest (by intro h; simp [h] at hrlen)
        (fun x hx => hpos x (by simp [hx])))

/-- The one-block stage is edgeless, including the connected one-vertex case. -/
private theorem singleBlock_bot (a : ℕ) : cGraph [a] = ⊥ := by
  ext u v
  change ((reverseCGraph []).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj u v ↔ False
  rcases u with u | u
  · exact PEmpty.elim u
  rcases v with v | v
  · exact PEmpty.elim v
  simp [SimpleGraph.compl_adj, SimpleGraph.sum_adj, SimpleGraph.top_adj]

private theorem singleBlock_connected_iff (a : ℕ) : (cGraph [a]).Connected ↔ a = 1 := by
  have hc : Fintype.card (Vertices [a].reverse) = a := by
    rw [vertex_count]
    simp
  rw [singleBlock_bot, SimpleGraph.connected_bot_iff]
  rw [← Fintype.card_le_one_iff_subsingleton, ← Fintype.card_pos_iff, hc]
  omega

private theorem singleton_charpoly (a : ℕ) (hc : (cGraph [a]).Connected) :
    (nativeDistance [a]).charpoly = X := by
  obtain rfl := (singleBlock_connected_iff a).mp hc
  have hz : nativeDistance [1] = 0 := by
    ext u v : 1
    simp [nativeDistance, singleBlock_bot, SimpleGraph.dist_bot]
  rw [hz, Matrix.charpoly_zero, vertex_count]
  simp

private theorem singleton_integral (a : ℕ) (hc : (cGraph [a]).Connected) :
    ∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (realDistance [a])) x →
      ∃ k : ℤ, x = (k : ℝ) := by
  intro x hx
  have hr := (native_eigenvalue_iff [a] x).mp hx
  rw [realDistance_charpoly, singleton_charpoly a hc, Polynomial.map_X,
    Polynomial.IsRoot.def, Polynomial.eval_X] at hr
  exact ⟨0, by simpa using hr⟩

/-- The ordinary distance polynomial and integrality criterion for positive
creation sizes, together with the spectrum of a connected one-block graph. -/
theorem registered_result :
    (∀ (alpha : List ℕ), 2 ≤ alpha.length → (∀ x ∈ alpha, 0 < x) →
      let a : Fin alpha.length → ℕ := fun i => alpha[i]
      let c : ℕ → ℚ := fun i => cNat alpha.length i
      let r : ℕ → ℚ := fun i => rNat alpha.length i
      (cGraph alpha).Connected ∧
      (∀ u v : Vertices alpha.reverse,
        (cGraph alpha).dist u v = blockDistance a (cNat alpha.length) (rNat alpha.length)
          (chronologicalCoordinates alpha u) (chronologicalCoordinates alpha v)) ∧
      (∀ i j : Fin alpha.length, Q a c r i j =
        if i = j then ((a i : ℚ) - 1) * c i.val else (a j : ℚ) * r (max i.val j.val)) ∧
      (Q a c r).charpoly = quotientP alpha ∧
      (nativeDistance alpha).charpoly = quotientP alpha * localP alpha ∧
      ((∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (realDistance alpha)) x →
        ∃ k : ℤ, x = (k : ℝ)) ↔ quotientP alpha ∣ lattice (orderBound alpha) alpha.length)) ∧
    (∀ (a : ℕ), (cGraph [a]).Connected →
      (nativeDistance [a]).charpoly = X ∧
      (∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (realDistance [a])) x →
        ∃ k : ℤ, x = (k : ℝ))) := by
  refine ⟨?_, fun a hc => ⟨singleton_charpoly a hc, singleton_integral a hc⟩⟩
  intro alpha hm ha
  dsimp only
  exact ⟨cGraph_connected alpha hm ha, cGraph_dist_formula alpha hm ha,
    quotient_entry _ _ _, quotient_continuant _ _ _ (fun i => ha _ (List.getElem_mem _)),
    native_continuant_factor alpha hm ha, integral_lattice alpha hm ha⟩

end D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance
