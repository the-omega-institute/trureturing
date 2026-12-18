/- GID: D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Regular padding decomposes an integer matrix into matchings of a prescribed size. -/

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-! A rectangular multiplicity matrix with line capacities decomposes into equal-size matchings. -/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Matrix

variable {n : Type*} [Fintype n]

/-- A positive common line sum gives a permutation in the positive support. -/
private theorem exists_perm_of_pos_line_sums (M : Matrix n n ℤ) {d : ℤ}
    (hd : 0 < d) (hnonneg : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = d) (hcol : ∀ j, ∑ i, M i j = d) :
    ∃ σ : Equiv.Perm n, ∀ i, 0 < M i (σ i) := by
  classical
  let support (i : n) := univ.filter fun j => 0 < M i j
  have hall (rows : Finset n) : rows.card ≤ (rows.biUnion support).card := by
    let cols := rows.biUnion support
    have restrict_row (i : n) (hi : i ∈ rows) : ∑ j ∈ cols, M i j = d := by
      rw [← hrow i]
      refine sum_subset (subset_univ cols) fun j _ hj => ?_
      refine le_antisymm (le_of_not_gt fun h => hj ?_) (hnonneg i j)
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, h⟩⟩
    have weight_bound : (rows.card : ℤ) * d ≤ (cols.card : ℤ) * d := calc
      (rows.card : ℤ) * d = ∑ i ∈ rows, ∑ j ∈ cols, M i j := by
        simp [sum_congr rfl restrict_row]
      _ = ∑ j ∈ cols, ∑ i ∈ rows, M i j := sum_comm
      _ ≤ ∑ j ∈ cols, ∑ i, M i j := by
        exact sum_le_sum fun j _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ rows) fun i _ _ => hnonneg i j
      _ = (cols.card : ℤ) * d := by simp [hcol]
    exact_mod_cast le_of_mul_le_mul_right weight_bound hd
  obtain ⟨f, hf, hfpos⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' support).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
    fun i => (mem_filter.mp (hfpos i)).2⟩

variable [DecidableEq n]

omit [Fintype n] in
private lemma int_permMatrix_apply (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix ℤ i j = if σ i = j then 1 else 0 := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

/-- Peel off a supported permutation matrix, leaving a nonnegative residual
with each line sum reduced by one. -/
private theorem exists_permMatrix_sub_of_pos_line_sums (M : Matrix n n ℤ) {d : ℤ}
    (hd : 0 < d) (hnonneg : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = d) (hcol : ∀ j, ∑ i, M i j = d) :
    ∃ σ : Equiv.Perm n,
      (∀ i j, σ.permMatrix ℤ i j ≤ M i j) ∧
      (∀ i, ∑ j, (M - σ.permMatrix ℤ) i j = d - 1) ∧
      (∀ j, ∑ i, (M - σ.permMatrix ℤ) i j = d - 1) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_pos_line_sums M hd hnonneg hrow hcol
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i j
    rw [int_permMatrix_apply]
    split_ifs with hij
    · exact Int.add_one_le_iff.mpr (hij ▸ hσ i)
    · exact hnonneg i j
  · intro i
    simp [Matrix.sub_apply, sum_sub_distrib, hrow]
  · intro j
    simp [Matrix.sub_apply, sum_sub_distrib, hcol, ← σ.eq_symm_apply]

/-- A nonnegative integer square matrix with common row and column sum `d`
is the sum of `d` permutation matrices. Each summand vanishes on every
zero cell of the original matrix. -/
private theorem exists_sum_permMatrix_of_nonneg_of_line_sums (d : ℕ) (M : Matrix n n ℤ)
    (hnonneg : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = (d : ℤ)) (hcol : ∀ j, ∑ i, M i j = (d : ℤ)) :
    ∃ σ : Fin d → Equiv.Perm n,
      (∑ a, (σ a).permMatrix ℤ) = M ∧
        ∀ a i j, M i j = 0 → (σ a).permMatrix ℤ i j = 0 := by
  induction d generalizing M with
  | zero =>
      have hM : M = 0 := by
        ext i j
        change M i j = 0
        have hle : M i j ≤ ∑ j', M i j' :=
          single_le_sum (fun j' _ => hnonneg i j') (mem_univ j)
        rw [hrow i, Nat.cast_zero] at hle
        exact le_antisymm hle (hnonneg i j)
      exact ⟨Fin.elim0, by simp [hM], fun a => Fin.elim0 a⟩
  | succ d ih =>
      have hd : 0 < ((d + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos d
      obtain ⟨σ, hσ, hrow', hcol'⟩ :=
        exists_permMatrix_sub_of_pos_line_sums M hd hnonneg hrow hcol
      let N := M - σ.permMatrix ℤ
      have hN (i j : n) : 0 ≤ N i j := sub_nonneg.mpr (hσ i j)
      have hrowN (i : n) : ∑ j, N i j = (d : ℤ) := by
        simpa [N, Nat.cast_succ] using hrow' i
      have hcolN (j : n) : ∑ i, N i j = (d : ℤ) := by
        simpa [N, Nat.cast_succ] using hcol' j
      obtain ⟨τ, hsum, hzero⟩ := ih N hN hrowN hcolN
      refine ⟨Fin.cons σ τ, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hsum, N]
        abel
      · intro a i j hij
        have hσzero : σ.permMatrix ℤ i j = 0 := by
          apply le_antisymm
          · simpa only [hij] using hσ i j
          · rw [int_permMatrix_apply]
            split <;> decide
        have hNzero : N i j = 0 := by
          change M i j - σ.permMatrix ℤ i j = 0
          rw [hij, hσzero, sub_self]
        refine Fin.cases ?_ (fun k => ?_) a
        · simpa only [Fin.cons_zero] using hσzero
        · simpa only [Fin.cons_succ] using hzero k i j hNzero

omit [Fintype n] in
/-- The multiplicity in a cell is the number of permutations that select it. -/
private theorem int_apply_eq_card_filter_of_sum_permMatrix {ι : Type*} [Fintype ι]
    (σ : ι → Equiv.Perm n) {M : Matrix n n ℤ} (hsum : (∑ a, (σ a).permMatrix ℤ) = M)
    (i j : n) : M i j = ((univ.filter fun a => σ a i = j).card : ℤ) := by
  rw [← hsum, Matrix.sum_apply]
  simp only [int_permMatrix_apply, sum_boole]

end Matrix

open Finset
open scoped BigOperators

namespace Matrix
namespace RegularPadding

variable {R C : Type*} [Fintype R] [Fintype C]

section Slots

variable {α : Type*} [Fintype α] {deficit : α → ℕ} {p d : ℕ}

/-- Every dummy vertex has one slot for each of its `d` incident copies. -/
private noncomputable def slotEquiv
    (h : ∑ i, deficit i = p * d) : (Σ i, Fin (deficit i)) ≃ Fin p × Fin d :=
  Fintype.equivOfCardEq (by simpa [Fintype.card_sigma, Fintype.card_prod] using h)

open Classical in
/-- Count the slots at a dummy vertex assigned to copies of a given original vertex. -/
private noncomputable def slotBlock
    (e : (Σ i, Fin (deficit i)) ≃ Fin p × Fin d) (i : α) (j : Fin p) : ℤ :=
  ∑ b : Fin d, if (e.symm (j, b)).1 = i then 1 else 0

omit [Fintype α] in
private lemma slotBlock_nonneg (e : (Σ i, Fin (deficit i)) ≃ Fin p × Fin d)
    (i : α) (j : Fin p) : 0 ≤ slotBlock e i j := by
  classical
  unfold slotBlock
  exact sum_nonneg fun b _ => by split <;> decide

private lemma sum_slotBlock_right (e : (Σ i, Fin (deficit i)) ≃ Fin p × Fin d)
    (i : α) : ∑ j, slotBlock e i j = (deficit i : ℤ) := by
  classical
  let f : (Σ i, Fin (deficit i)) → ℤ := fun a => if a.1 = i then 1 else 0
  calc
    ∑ j, slotBlock e i j = ∑ b : Fin p × Fin d, f (e.symm b) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ a, f a := Fintype.sum_equiv e.symm _ _ fun _ => rfl
    _ = (deficit i : ℤ) := by
      rw [Fintype.sum_sigma]
      calc
        ∑ x, ∑ b : Fin (deficit x), f ⟨x, b⟩ =
            ∑ x, if x = i then (deficit x : ℤ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          by_cases h : x = i <;> simp [f, h]
        _ = _ := by simp

private lemma sum_slotBlock_left (e : (Σ i, Fin (deficit i)) ≃ Fin p × Fin d)
    (j : Fin p) : ∑ i, slotBlock e i j = (d : ℤ) := by
  classical
  unfold slotBlock
  rw [sum_comm]
  simp

private lemma sum_deficits (s : α → ℤ) {k d : ℕ}
    (hk : k ≤ Fintype.card α) (hbound : ∀ i, s i ≤ (d : ℤ))
    (htotal : ∑ i, s i = (d : ℤ) * k) :
    ∑ i, ((d : ℤ) - s i).toNat = (Fintype.card α - k) * d := by
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hk]
  simp_rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hbound _))]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, htotal]
  ring

end Slots

/-- Pad a rectangular multiplicity matrix of total weight `d * k` to line
sum `d`. Each original line has capacity `d` and each side has at least
`k` original vertices. The two off-diagonal blocks assign the deficit
copies bijectively to the dummy slots. -/
private theorem exists_padded_matrix (M : Matrix R C ℤ) (d k : ℕ)
    (hkR : k ≤ Fintype.card R) (hkC : k ≤ Fintype.card C)
    (hnonneg : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j ≤ (d : ℤ))
    (hcol : ∀ j, ∑ i, M i j ≤ (d : ℤ))
    (htotal : ∑ i, ∑ j, M i j = (d : ℤ) * k) :
    ∃ P : Matrix (R ⊕ Fin (Fintype.card C - k)) (C ⊕ Fin (Fintype.card R - k)) ℤ,
      (∀ i j, P (Sum.inl i) (Sum.inl j) = M i j) ∧
      (∀ i j, P (Sum.inr i) (Sum.inr j) = 0) ∧
      (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = (d : ℤ)) ∧
      (∀ j, ∑ i, P i j = (d : ℤ)) := by
  classical
  let rowSlots := slotEquiv (sum_deficits (fun i => ∑ j, M i j) hkR hrow htotal)
  have htotal' : ∑ j, ∑ i, M i j = (d : ℤ) * k := sum_comm.trans htotal
  let colSlots := slotEquiv (sum_deficits (fun j => ∑ i, M i j) hkC hcol htotal')
  let P : Matrix (R ⊕ Fin (Fintype.card C - k)) (C ⊕ Fin (Fintype.card R - k)) ℤ
    | .inl i, .inl j => M i j
    | .inl i, .inr j => slotBlock rowSlots i j
    | .inr i, .inl j => slotBlock colSlots j i
    | .inr _, .inr _ => 0
  refine ⟨P, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j
    · exact hnonneg _ _
    · exact slotBlock_nonneg rowSlots _ _
    · exact slotBlock_nonneg colSlots _ _
    · exact le_rfl
  · intro i
    rw [Fintype.sum_sum_type]
    cases i with
    | inl i =>
        change (∑ j, M i j) + ∑ j, slotBlock rowSlots i j = (d : ℤ)
        rw [sum_slotBlock_right, Int.toNat_of_nonneg (sub_nonneg.mpr (hrow i))]
        exact add_sub_cancel _ _
    | inr i =>
        change (∑ j, slotBlock colSlots j i) + (∑ _ : Fin (Fintype.card R - k), (0 : ℤ)) = _
        simp [sum_slotBlock_left]
  · intro j
    rw [Fintype.sum_sum_type]
    cases j with
    | inl j =>
        change (∑ i, M i j) + ∑ i, slotBlock colSlots j i = (d : ℤ)
        rw [sum_slotBlock_right, Int.toNat_of_nonneg (sub_nonneg.mpr (hcol j))]
        exact add_sub_cancel _ _
    | inr j =>
        change (∑ i, slotBlock rowSlots i j) + (∑ _ : Fin (Fintype.card C - k), (0 : ℤ)) = _
        simp [sum_slotBlock_left]

section Projection

variable {R' C' : Type*}

open Classical in
/-- The edges of a perfect matching with both endpoints original. -/
noncomputable def projectedEdges (σ : R ⊕ R' ≃ C ⊕ C') : Finset (R × C) :=
  univ.filter fun ij => σ (Sum.inl ij.1) = Sum.inl ij.2

@[simp]
private theorem mem_projectedEdges (σ : R ⊕ R' ≃ C ⊕ C') (i : R) (j : C) :
    (i, j) ∈ projectedEdges σ ↔ σ (Sum.inl i) = Sum.inl j := by
  simp [projectedEdges]

/-- Each dummy column consumes exactly one original row when dummy pairs
are forbidden. All remaining original rows give one projected edge. -/
private theorem card_projectedEdges_add_card_dummyCols [Fintype R'] [Fintype C']
    (σ : R ⊕ R' ≃ C ⊕ C')
    (havoid : ∀ i j, σ (Sum.inr i) ≠ Sum.inr j) :
    (projectedEdges σ).card + Fintype.card C' = Fintype.card R := by
  classical
  let dummy : C ⊕ C' → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hmiss : ∑ i : R, dummy (σ (Sum.inl i)) = Fintype.card C' := calc
    _ = ∑ i : R ⊕ R', dummy (σ i) := by
      rw [Fintype.sum_sum_type]
      have hz (i : R') : dummy (σ (Sum.inr i)) = 0 := by
        cases h : σ (Sum.inr i) with
        | inl j => rfl
        | inr j => exact (havoid i j h).elim
      simp [hz]
    _ = ∑ j, dummy j := Fintype.sum_equiv σ _ _ fun _ => rfl
    _ = _ := by simp [Fintype.sum_sum_type, dummy]
  rw [← hmiss, show (projectedEdges σ).card =
      ∑ ij : R × C, if σ (Sum.inl ij.1) = Sum.inl ij.2 then (1 : ℕ) else 0 by
        simp [projectedEdges], Fintype.sum_prod_type, ← sum_add_distrib]
  calc
    _ = ∑ _ : R, (1 : ℕ) := by
      refine sum_congr rfl fun i _ => ?_
      cases h : σ (Sum.inl i) <;> simp [h, dummy]
    _ = _ := by simp

/-- With exactly `card R - k` dummy columns, every perfect matching
avoiding dummy pairs projects to exactly `k` original edges. -/
private theorem card_projectedEdges_eq (k : ℕ) [Fintype R']
    (hk : k ≤ Fintype.card R)
    (σ : R ⊕ R' ≃ C ⊕ Fin (Fintype.card R - k))
    (havoid : ∀ i j, σ (Sum.inr i) ≠ Sum.inr j) :
    (projectedEdges σ).card = k := by
  have h := card_projectedEdges_add_card_dummyCols σ havoid
  rw [Fintype.card_fin] at h
  omega

/-- Any perfect matching supported on a padded matrix with a zero
dummy–dummy block projects to exactly `k` original edges. -/
private theorem card_projectedEdges_of_zero_dummy_block (k : ℕ) [Fintype R']
    (hk : k ≤ Fintype.card R)
    (P : Matrix (R ⊕ R') (C ⊕ Fin (Fintype.card R - k)) ℤ)
    (hzero : ∀ i j, P (Sum.inr i) (Sum.inr j) = 0)
    (σ : R ⊕ R' ≃ C ⊕ Fin (Fintype.card R - k))
    (hsupport : ∀ i, P i (σ i) ≠ 0) :
    (projectedEdges σ).card = k := by
  apply card_projectedEdges_eq k hk σ
  intro i j h
  exact hsupport (Sum.inr i) (h ▸ hzero i j)

end Projection

/-- Both padded sides have size `card R + card C - k`. -/
private theorem card_padded_sides (k : ℕ)
    (hkR : k ≤ Fintype.card R) (hkC : k ≤ Fintype.card C) :
    Fintype.card (R ⊕ Fin (Fintype.card C - k)) =
        Fintype.card R + Fintype.card C - k ∧
    Fintype.card (C ⊕ Fin (Fintype.card R - k)) =
        Fintype.card R + Fintype.card C - k := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Each original row and each original column appears at most once in the
projection of a perfect matching. -/
private theorem injOn_projectedEdges {R' C' : Type*} (σ : R ⊕ R' ≃ C ⊕ C') :
    Set.InjOn Prod.fst (↑(projectedEdges σ) : Set (R × C)) ∧
    Set.InjOn Prod.snd (↑(projectedEdges σ) : Set (R × C)) := by
  constructor
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' (rfl : i = i')
    rw [Finset.mem_coe, mem_projectedEdges] at hij hij'
    cases Sum.inl.inj (hij.symm.trans hij')
    rfl
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' (rfl : j = j')
    rw [Finset.mem_coe, mem_projectedEdges] at hij hij'
    cases Sum.inl.inj (σ.injective (hij.trans hij'.symm))
    rfl

private theorem card_ge_of_line_cap {α : Type*} [Fintype α] {d k : ℕ}
    (hd : 0 < (d : ℤ)) (s : α → ℤ) (hcap : ∀ x, s x ≤ (d : ℤ))
    (htotal : ∑ x, s x = (d : ℤ) * k) : k ≤ Fintype.card α := by
  have hle : (d : ℤ) * k ≤ (d : ℤ) * Fintype.card α := calc
    _ = ∑ x, s x := htotal.symm
    _ ≤ ∑ _ : α, (d : ℤ) := sum_le_sum fun x _ => hcap x
    _ = _ := by simp [mul_comm]
  exact_mod_cast le_of_mul_le_mul_left hle hd

/-- Decompose the padded matrix and project its perfect matchings. The
resulting size-`k` matchings recover every original cell multiplicity.
Every original row or column of weight `d` appears in every projected matching. -/
theorem exists_projected_matchings [DecidableEq R] [DecidableEq C] (M : Matrix R C ℤ) (d k : ℕ)
    (hnonneg : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j ≤ (d : ℤ))
    (hcol : ∀ j, ∑ i, M i j ≤ (d : ℤ))
    (htotal : ∑ i, ∑ j, M i j = (d : ℤ) * k) :
    ∃ E : Fin d → Finset (R × C),
      (∀ a, (E a).card = k) ∧
      (∀ a, Set.InjOn Prod.fst (↑(E a) : Set (R × C)) ∧
        Set.InjOn Prod.snd (↑(E a) : Set (R × C))) ∧
      (∀ i j, M i j = ((univ.filter fun a => (i, j) ∈ E a).card : ℤ)) ∧
      (∀ i, (∑ j, M i j) = (d : ℤ) → ∀ a, ∃ j, (i, j) ∈ E a) ∧
      (∀ j, (∑ i, M i j) = (d : ℤ) → ∀ a, ∃ i, (i, j) ∈ E a) := by
  classical
  by_cases hd : d = 0
  · subst d
    simp only [Nat.cast_zero, zero_mul] at htotal
    have hzero (i : R) (j : C) : M i j = 0 := by
      have hz : ∑ j', M i j' = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun i' _ => sum_nonneg fun j' _ => hnonneg i' j')).mp
          htotal i (mem_univ i)
      exact (sum_eq_zero_iff_of_nonneg (fun j' _ => hnonneg i j')).mp hz j (mem_univ j)
    refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_,
      fun _ _ a => Fin.elim0 a, fun _ _ a => Fin.elim0 a⟩
    intro i j
    simp [hzero]
  have hdpos : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hkR := card_ge_of_line_cap hdpos (fun i => ∑ j, M i j) hrow htotal
  have hkC := card_ge_of_line_cap hdpos (fun j => ∑ i, M i j) hcol (sum_comm.trans htotal)
  obtain ⟨P, hreal, hdummy, hPnonneg, hProw, hPcol⟩ :=
    exists_padded_matrix M d k hkR hkC hnonneg hrow hcol htotal
  obtain ⟨hcardR, hcardC⟩ := card_padded_sides k hkR hkC
  let e : (R ⊕ Fin (Fintype.card C - k)) ≃ (C ⊕ Fin (Fintype.card R - k)) :=
    Fintype.equivOfCardEq (hcardR.trans hcardC.symm)
  let Q : Matrix (R ⊕ Fin (Fintype.card C - k)) (R ⊕ Fin (Fintype.card C - k)) ℤ :=
    fun i j => P i (e j)
  have hQrow (i) : ∑ j, Q i j = (d : ℤ) :=
    (Fintype.sum_equiv e (Q i) (P i) fun _ => rfl).trans (hProw i)
  obtain ⟨π, hsum, hzero⟩ := exists_sum_permMatrix_of_nonneg_of_line_sums d Q
    (fun i j => hPnonneg i (e j)) hQrow (fun j => hPcol (e j))
  let σ (a : Fin d) := (π a).trans e
  have hsupport (a : Fin d) (i : R ⊕ Fin (Fintype.card C - k)) : P i (σ a i) ≠ 0 := by
    intro hz
    have hentry := hzero a i (π a i) (show Q i (π a i) = 0 from hz)
    simp [Equiv.toPEquiv_apply] at hentry
  refine ⟨fun a => projectedEdges (σ a),
    fun a => card_projectedEdges_of_zero_dummy_block k hkR P hdummy (σ a) (hsupport a),
    fun a => injOn_projectedEdges (σ a), ?_, ?_, ?_⟩
  · intro i j
    have hcell := int_apply_eq_card_filter_of_sum_permMatrix π hsum
      (Sum.inl i) (e.symm (Sum.inl j))
    rw [show Q (Sum.inl i) (e.symm (Sum.inl j)) = M i j by
      simpa [Q] using hreal i j] at hcell
    rw [hcell]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
    rw [mem_projectedEdges]
    exact e.eq_symm_apply
  · intro i hi a
    have hsumDummy : ∑ j : Fin (Fintype.card R - k), P (Sum.inl i) (Sum.inr j) = 0 := by
      have hp := hProw (Sum.inl i)
      rw [Fintype.sum_sum_type] at hp
      simp only [hreal, hi] at hp
      omega
    cases h : σ a (Sum.inl i) with
    | inl j => exact ⟨j, (mem_projectedEdges _ _ _).mpr h⟩
    | inr j =>
      have hz := (sum_eq_zero_iff_of_nonneg (fun j' _ => hPnonneg (Sum.inl i) (Sum.inr j'))).mp
        hsumDummy j (mem_univ j)
      exact (hsupport a (Sum.inl i) (h ▸ hz)).elim
  · intro j hj a
    have hsumDummy : ∑ i : Fin (Fintype.card C - k), P (Sum.inr i) (Sum.inl j) = 0 := by
      have hp := hPcol (Sum.inl j)
      rw [Fintype.sum_sum_type] at hp
      simp only [hreal, hj] at hp
      omega
    have hpre := (σ a).apply_symm_apply (Sum.inl j)
    cases h : (σ a).symm (Sum.inl j) with
    | inl i => exact ⟨i, (mem_projectedEdges _ _ _).mpr (h ▸ hpre)⟩
    | inr i =>
      have hz := (sum_eq_zero_iff_of_nonneg (fun i' _ => hPnonneg (Sum.inr i') (Sum.inl j))).mp
        hsumDummy i (mem_univ i)
      exact (hsupport a (Sum.inr i) ((h ▸ hpre).symm ▸ hz)).elim

end RegularPadding
end Matrix
