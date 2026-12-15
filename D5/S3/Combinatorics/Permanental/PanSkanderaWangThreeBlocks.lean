/- GID: D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Fin, mathlib/module/Mathlib.GroupTheory.Perm.ViaEmbedding]
   utility: none
   digest: Three overlapping principal intervals dominate the three residue classes for naturally labeled unit interval orders. -/

import D5.S3.Combinatorics.Permanental.PanSkanderaWangAllSplitsChain

/-!
# The three-block permanental inequality

Conjecture 10.1 of Pan, Skandera, and Wang (arXiv:2610.04809v2, p. 62).
Nested row prefixes give a product formula for each principal permanent.
A comparison of threshold counts gives the disjoint-block inequality, and
fixing the added endpoints extends it to the two shared cuts in the source.
-/

open scoped BigOperators

namespace PSW.PanSkanderaWangThreeBlocks

section NestedRows

open Finset Matrix Equiv

/-- The 0/1 matrix of the allowed columns in each row. -/
private def allowedMatrix {n : ℕ} (R : Type*) [Zero R] [One R]
    (allowed : Fin n → Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j ∈ allowed i then 1 else 0

/-- Delete row zero and column `c`, indexing the remaining columns by `succAbove`. -/
private def eraseFirstRow {n : ℕ} (allowed : Fin (n + 1) → Finset (Fin (n + 1)))
    (c : Fin (n + 1)) : Fin n → Finset (Fin n) :=
  fun i => Finset.univ.filter (fun j => c.succAbove j ∈ allowed i.succ)

private theorem mem_eraseFirstRow {n : ℕ}
    (allowed : Fin (n + 1) → Finset (Fin (n + 1))) (c : Fin (n + 1)) (i j : Fin n) :
    j ∈ eraseFirstRow allowed c i ↔ c.succAbove j ∈ allowed i.succ := by
  simp [eraseFirstRow]

private theorem card_eraseFirstRow {n : ℕ}
    (allowed : Fin (n + 1) → Finset (Fin (n + 1))) (c : Fin (n + 1)) (i : Fin n)
    (hc : c ∈ allowed i.succ) :
    (eraseFirstRow allowed c i).card = (allowed i.succ).card - 1 := by
  have hmap : (eraseFirstRow allowed c i).map c.succAboveEmb = (allowed i.succ).erase c := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, (mem_eraseFirstRow _ _ _ _).mp hk⟩
    · intro hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      exact Finset.mem_map.mpr ⟨k, (mem_eraseFirstRow _ _ _ _).mpr hj, rfl⟩
  calc
    _ = ((eraseFirstRow allowed c i).map c.succAboveEmb).card := (Finset.card_map _).symm
    _ = _ := by rw [hmap, Finset.card_erase_of_mem hc]

private theorem permanent_row_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) : A.permanent = ∑ σ : Perm ι, ∏ i, A i (σ i) := by
  simpa only [Matrix.permanent, Matrix.transpose_apply] using (Matrix.permanent_transpose A).symm

private theorem permanent_allowed_succ_succ {R : Type*} [CommSemiring R] {n : ℕ}
    (allowed : Fin (n + 2) → Finset (Fin (n + 2))) :
    (allowedMatrix R allowed).permanent =
      ∑ c ∈ allowed 0, (allowedMatrix R (eraseFirstRow allowed c)).permanent := by
  calc
    _ = ∑ c : Fin (n + 2),
        (allowedMatrix R allowed) 0 c *
          (allowedMatrix R (eraseFirstRow allowed c)).permanent := by
      rw [permanent_row_sum, ← Perm.decomposeFin'.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [permanent_row_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Perm.decomposeFin'_symm, Perm.decomposeFin'Symm_zero,
        Perm.decomposeFin'Symm_succ, allowedMatrix, mem_eraseFirstRow]
      rfl
    _ = ∑ c ∈ allowed 0,
        (allowedMatrix R allowed) 0 c *
          (allowedMatrix R (eraseFirstRow allowed c)).permanent := by
      symm
      apply Finset.sum_subset (Finset.subset_univ (allowed 0))
      intro c _ hc
      simp [allowedMatrix, hc]
    _ = _ := Finset.sum_congr rfl fun c hc => by simp [allowedMatrix, hc]

/-- For nested allowed sets, each earlier row consumes one column from the current row.
The differences are taken in `ℕ`, so the formula includes families with no allowed permutation. -/
private theorem permanent_allowedMatrix {R : Type*} [CommSemiring R] {n : ℕ}
    (allowed : Fin n → Finset (Fin n)) (hallowed : Monotone allowed) :
    (allowedMatrix R allowed).permanent = ∏ i : Fin n, (((allowed i).card - i.val : ℕ) : R) := by
  induction n with
  | zero =>
      rw [Matrix.permanent_isEmpty, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      cases n with
      | zero =>
          change (allowedMatrix R allowed).permanent =
            ∏ i : Fin 1, (((allowed i).card - i.val : ℕ) : R)
          have hfilter : (Finset.univ : Finset (Fin 1)).filter (fun j => j ∈ allowed 0) =
              allowed 0 := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcard : (if (0 : Fin 1) ∈ allowed 0 then (1 : R) else 0) =
              ((allowed 0).card : R) := by
            simpa only [Fin.sum_univ_one, hfilter] using
              (Finset.sum_boole (R := R) (fun j : Fin 1 => j ∈ allowed 0) Finset.univ)
          rw [Matrix.permanent_eq_elem_of_subsingleton (n := Fin 1) _ 0, Fin.prod_univ_one]
          simpa only [Fin.val_zero, Nat.sub_zero, allowedMatrix] using hcard
      | succ n =>
          rw [permanent_allowed_succ_succ, Fin.prod_univ_succ]
          calc
            _ = ∑ _c ∈ allowed 0, ∏ i : Fin (n + 1),
                (((allowed i.succ).card - i.succ.val : ℕ) : R) := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have htail : Monotone (eraseFirstRow allowed c) := by
                intro i j hij k hk
                exact (mem_eraseFirstRow _ _ _ _).mpr
                  (hallowed (Fin.succ_le_succ_iff.mpr hij) ((mem_eraseFirstRow _ _ _ _).mp hk))
              rw [ih _ htail]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [card_eraseFirstRow allowed c i (hallowed (Fin.zero_le i.succ) hc),
                Nat.sub_sub, Fin.val_succ, Nat.add_comm 1 i.val]
            _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem permanent_submatrix_equiv {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommSemiring R] (e : α ≃ β) (A : Matrix β β R) :
    (A.submatrix e e).permanent = A.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp

private theorem card_filter_orderIsoOfFin {n : ℕ} (s : Finset (Fin n))
    (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin s.card => p ((s.orderIsoOfFin rfl i).val))).card =
      (s.filter p).card := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  refine Finset.card_bij (fun i _ => (e i).val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(e i).property, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact e.injective (Subtype.ext hij)
  · intro j hj
    obtain ⟨hjs, hjp⟩ := Finset.mem_filter.mp hj
    let j' : s := ⟨j, hjs⟩
    have h : (e (e.symm j')).val = j := congrArg Subtype.val (e.apply_symm_apply j')
    refine ⟨e.symm j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h⟩
    change p (e (e.symm j')).val
    rw [h]
    exact hjp

/-- A principal permanent with nested row prefixes is the product of the allowed principal
columns in each row, less the number of earlier principal rows. Bounds are exclusive. -/
private theorem principalPermanent_prefix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (bound : Fin n → ℕ) (hbound : Monotone bound)
    (hA : ∀ i j, A i j = if j.val < bound i then 1 else 0) :
    principalPermanent A s =
      ∏ i ∈ s, ((((s.filter fun j => j.val < bound i).card -
        (s.filter fun j => j < i).card) : ℕ) : ℝ) := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let allowed : Fin s.card → Finset (Fin s.card) :=
    fun i => Finset.univ.filter fun j => (e j).val.val < bound (e i).val
  have hnested : Monotone allowed := by
    intro i j hij k hk
    have hij' : (e i).val ≤ (e j).val := e.monotone hij
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_lt_of_le hk (hbound hij')
  have hsub :
      (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).submatrix
        e.toEquiv e.toEquiv = allowedMatrix ℝ allowed := by
    apply Matrix.ext
    intro i j
    change A (e i).val (e j).val = (allowedMatrix ℝ allowed) i j
    rw [hA]
    simp [allowedMatrix, allowed]
  unfold principalPermanent
  rw [← permanent_submatrix_equiv e.toEquiv, hsub, permanent_allowedMatrix allowed hnested,
    ← Finset.prod_coe_sort s]
  apply Fintype.prod_equiv e.toEquiv
  intro i
  have hcard : (allowed i).card = (s.filter fun j => j.val < bound (e i).val).card :=
    card_filter_orderIsoOfFin s (fun j => j.val < bound (e i).val)
  have hrank : (s.filter fun j => j < (e i).val).card = i.val := by
    rw [← card_filter_orderIsoOfFin s (fun j => j < (e i).val)]
    have hfilter : Finset.univ.filter (fun j : Fin s.card => (e j).val < (e i).val) =
        Finset.Iio i := by
      ext j
      simp
    change (Finset.univ.filter (fun j : Fin s.card => (e j).val < (e i).val)).card = i.val
    rw [hfilter, Fin.card_Iio]
  change (((allowed i).card - i.val : ℕ) : ℝ) =
    ((((s.filter fun j => j.val < bound (e i).val).card -
      (s.filter fun j => j < (e i).val).card) : ℕ) : ℝ)
  rw [hcard, hrank]

/-- If the diagonal is all ones, a local factor counts principal columns at or to the right of
the current row and strictly below its row bound. -/
private theorem principalPermanent_prefix_of_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (bound : Fin n → ℕ) (hbound : Monotone bound)
    (hA : ∀ i j, A i j = if j.val < bound i then 1 else 0)
    (hdiag : ∀ i, A i i = 1) :
    principalPermanent A s =
      ∏ i ∈ s, ((s.filter fun j => i ≤ j ∧ j.val < bound i).card : ℝ) := by
  rw [principalPermanent_prefix A s bound hbound hA]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hii : i.val < bound i := by
    by_contra hi
    have hz := hA i i
    rw [hdiag i, ite_eq_right hi] at hz
    exact one_ne_zero hz
  let row := s.filter fun j => j.val < bound i
  have hleft : row.filter (fun j => j < i) = s.filter (fun j => j < i) := by
    ext j
    simp only [row, Finset.mem_filter]
    exact ⟨fun ⟨⟨hjs, _⟩, hji⟩ => ⟨hjs, hji⟩, fun ⟨hjs, hji⟩ =>
      ⟨⟨hjs, lt_trans (show j.val < i.val from hji) hii⟩, hji⟩⟩
  have hright : row.filter (fun j => ¬ j < i) =
      s.filter (fun j => i ≤ j ∧ j.val < bound i) := by
    ext j
    simp only [row, Finset.mem_filter, not_lt]
    exact ⟨fun ⟨⟨hjs, hjb⟩, hij⟩ => ⟨hjs, hij, hjb⟩,
      fun ⟨hjs, hij, hjb⟩ => ⟨⟨hjs, hjb⟩, hij⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := row) (fun j => j < i)
  rw [hleft, hright] at hsum
  change ((row.card - (s.filter fun j => j < i).card : ℕ) : ℝ) = _
  have hcount : row.card - (s.filter fun j => j < i).card =
      (s.filter fun j => i ≤ j ∧ j.val < bound i).card := by omega
  rw [hcount]

end NestedRows

private theorem prod_le_of_descending_threshold_counts {xs ys : List ℕ}
    (hxs : xs.Pairwise (· ≥ ·)) (hys : ys.Pairwise (· ≥ ·))
    (hlen : xs.length = ys.length)
    (hcount : ∀ k : ℕ, xs.countP (fun x => decide (k ≤ x)) ≤
      ys.countP (fun y => decide (k ≤ y))) : xs.prod ≤ ys.prod := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    exact Nat.le_refl _
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      obtain ⟨ha, hxs⟩ := List.pairwise_cons.mp hxs
      obtain ⟨hb, hys⟩ := List.pairwise_cons.mp hys
      -- The threshold at the left maximum forces a right entry at least as large.
      have hpos : 0 < (a :: xs).countP (fun x => decide (a ≤ x)) :=
        List.countP_pos_iff.mpr ⟨a, by simp, by simp⟩
      obtain ⟨y, hy, hay⟩ := List.countP_pos_iff.mp (hpos.trans_le (hcount a))
      have hay' : a ≤ y := of_decide_eq_true hay
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hay'
        · exact hay'.trans (hb y hy)
      have htail : ∀ k : ℕ, xs.countP (fun x => decide (k ≤ x)) ≤
          ys.countP (fun y => decide (k ≤ y)) := by
        intro k
        by_cases hka : k ≤ a
        · have hkb : k ≤ b := hka.trans hab
          simpa only [List.countP_cons, decide_eq_true_eq, hka, hkb, ite_true,
            Nat.add_le_add_iff_right] using hcount k
        · have hzero : xs.countP (fun x => decide (k ≤ x)) = 0 := by
            apply List.countP_eq_zero.mpr
            intro x hx hkx
            exact hka ((of_decide_eq_true hkx).trans (ha x hx))
          rw [hzero]
          exact Nat.zero_le _
      simpa only [List.prod_cons] using
        Nat.mul_le_mul hab (ih hxs hys (Nat.succ.inj hlen) htail)

/-- Ordered counts at every threshold bound the products of equal-length lists. -/
private theorem list_prod_le_of_threshold_counts {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hcount : ∀ k : ℕ, xs.countP (fun x => decide (k ≤ x)) ≤
      ys.countP (fun y => decide (k ≤ y))) : xs.prod ≤ ys.prod := by
  have hx := List.mergeSort_perm xs (· ≥ ·)
  have hy := List.mergeSort_perm ys (· ≥ ·)
  rw [← hx.prod_eq, ← hy.prod_eq]
  exact prod_le_of_descending_threshold_counts
    (List.sortedGE_mergeSort (l := xs)).pairwise (List.sortedGE_mergeSort (l := ys)).pairwise
    ((hx.length_eq.trans hlen).trans hy.length_eq.symm)
    (fun k => by
      rw [hx.countP_eq _, hy.countP_eq _]
      exact hcount k)

private theorem countP_map_toList {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (s.toList.map f).countP (fun x => decide (k ≤ x)) = (s.filter (fun i => k ≤ f i)).card := by
  classical
  rw [List.countP_map]
  change s.toList.countP (fun i => decide (k ≤ f i)) = _
  simpa only [Finset.toList_toFinset] using
    (s.nodup_toList.card_eq_countP (P := fun i => k ≤ f i)).symm

/-- The threshold comparison for functions on finite index sets of equal cardinality. -/
private theorem finset_prod_le_of_threshold_counts {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    {f : ι → ℕ} {g : κ → ℕ} (hcard : s.card = t.card)
    (hcount : ∀ k : ℕ, (s.filter (fun i => k ≤ f i)).card ≤
      (t.filter (fun j => k ≤ g j)).card) : (∏ i ∈ s, f i) ≤ ∏ j ∈ t, g j := by
  rw [← s.prod_map_toList f, ← t.prod_map_toList g]
  apply list_prod_le_of_threshold_counts
  · simpa only [List.length_map, Finset.length_toList] using hcard
  · intro k
    rw [countP_map_toList, countP_map_toList]
    exact hcount k

/-- An allowed permutation extends by fixing each added index whose diagonal entry is one. -/
private noncomputable def principalAllowedPermEmbedding {ι R : Type*} [One R] (A : Matrix ι ι R)
    {s t : Finset ι} (hst : s ⊆ t) (hdiag : ∀ i ∈ t, i ∉ s → A i i = 1) :
    {σ : Equiv.Perm ↥s // ∀ i : ↥s, A i.val (σ i).val = 1} ↪
      {τ : Equiv.Perm ↥t // ∀ i : ↥t, A i.val (τ i).val = 1} := by
  let inclusion : ↥s ↪ ↥t :=
    ⟨fun i => ⟨i.val, hst i.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun i : ↥t => i.val) h)⟩
  refine ⟨fun σ => ⟨σ.val.viaEmbedding inclusion, ?_⟩, ?_⟩
  · intro i
    classical
    by_cases hi : i.val ∈ s
    · let j : ↥s := ⟨i.val, hi⟩
      have hj : inclusion j = i := Subtype.ext rfl
      rw [← hj, Equiv.Perm.viaEmbedding_apply]
      exact σ.property j
    · have hout : i ∉ Set.range inclusion := by
        rintro ⟨j, hj⟩
        have hji : j.val = i.val := congrArg Subtype.val hj
        exact hi (hji ▸ j.property)
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hout]
      exact hdiag i.val i.property hi
  · intro σ τ h
    apply Subtype.ext
    apply Equiv.Perm.viaEmbeddingHom_injective inclusion
    change σ.val.viaEmbedding inclusion = τ.val.viaEmbedding inclusion
    exact congrArg Subtype.val h

/-- Rows whose prefix includes the column at distance `w`. -/
private def qualifyingRows {n : ℕ} (b : Fin n → Fin n) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val + w ≤ (b i).val

/-- The exclusive right end of the block containing `i`.
For `a ≤ c ≤ n` the blocks are `[0,a)`, `[a,c)`, and `[c,n)`. -/
private def blockEnd (n a c i : ℕ) : ℕ :=
  if i < a then a else if i < c then c else n

/-- Qualifying rows whose column at distance `w` stays in the same block. -/
private def liveRows {n : ℕ} (b : Fin n → Fin n) (a c w : ℕ) : Finset (Fin n) :=
  (qualifyingRows b w).filter fun i => i.val + w < blockEnd n a c i.val

private theorem qualifyingRows_card_add_two_mul_le {n w : ℕ} {b : Fin n → Fin n}
    (hb : Monotone b) (hne : (qualifyingRows b (3 * w)).Nonempty) :
    (qualifyingRows b (3 * w)).card + 2 * w ≤ (qualifyingRows b w).card := by
  let first := qualifyingRows b (3 * w)
  let j := first.max' hne
  have hj : j.val + 3 * w ≤ (b j).val :=
    (Finset.mem_filter.mp (first.max'_mem hne)).2
  let extra := Finset.Ioc j.val (j.val + 2 * w)
  have hdisjoint : Disjoint (first.map Fin.valEmbedding) extra := by
    apply Finset.disjoint_left.mpr
    intro k hk he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    exact (Nat.not_lt_of_ge (first.le_max' i hi)) (Finset.mem_Ioc.mp he).1
  have hsubset :
      first.map Fin.valEmbedding ∪ extra ⊆ (qualifyingRows b w).map Fin.valEmbedding := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      have hi' : i.val + 3 * w ≤ (b i).val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    · have hk' : j.val < k ∧ k ≤ j.val + 2 * w := Finset.mem_Ioc.mp hk
      have hbjn := (b j).isLt
      have hkn : k < n := by omega
      let i : Fin n := ⟨k, hkn⟩
      have hji : j ≤ i := Nat.le_of_lt hk'.1
      have hbi : (b j).val ≤ (b i).val := hb hji
      have hiw : i.val + w ≤ (b i).val := by
        change k + w ≤ (b i).val
        omega
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiw⟩, rfl⟩
  have hExtraCard : extra.card = 2 * w := by
    dsimp [extra]
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
  have hCard := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisjoint, Finset.card_map, Finset.card_map,
    hExtraCard] at hCard
  exact hCard

private theorem qualifyingRows_card_le_liveRows_card_add_two_mul {n : ℕ}
    (b : Fin n → Fin n) (a c w : ℕ) :
    (qualifyingRows b w).card ≤ (liveRows b a c w).card + 2 * w := by
  let qualified := qualifyingRows b w
  let live := liveRows b a c w
  let lost := qualified \ live
  let beforeA := Finset.Ico (a - w) a
  let beforeC := Finset.Ico (c - w) c
  have hsubset : lost.map Fin.valEmbedding ⊆ beforeA ∪ beforeC := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hiw, hilive⟩ := Finset.mem_sdiff.mp hi
    have hEnd : ¬ i.val + w < blockEnd n a c i.val :=
      fun h => hilive (Finset.mem_filter.mpr ⟨hiw, h⟩)
    apply Finset.mem_union.mpr
    by_cases hia : i.val < a
    · left
      simp only [blockEnd, ite_eq_left hia] at hEnd
      have hLower : a - w ≤ i.val := by omega
      exact Finset.mem_Ico.mpr ⟨hLower, hia⟩
    · by_cases hic : i.val < c
      · right
        simp only [blockEnd, ite_eq_right hia, ite_eq_left hic] at hEnd
        have hLower : c - w ≤ i.val := by omega
        exact Finset.mem_Ico.mpr ⟨hLower, hic⟩
      · have hib : i.val + w ≤ (b i).val := (Finset.mem_filter.mp hiw).2
        exact (hEnd (by simpa only [blockEnd, ite_eq_right hia, ite_eq_right hic] using
          lt_of_le_of_lt hib (b i).isLt)).elim
  have hLost : lost.card ≤ 2 * w := by
    calc
      lost.card = (lost.map Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ (beforeA ∪ beforeC).card := Finset.card_le_card hsubset
      _ ≤ beforeA.card + beforeC.card := Finset.card_union_le _ _
      _ ≤ 2 * w := by
        simp only [beforeA, beforeC, Nat.card_Ico]
        omega
  have hLiveSubset : live ⊆ qualified := Finset.filter_subset _ _
  have hCard : lost.card + live.card = qualified.card :=
    Finset.card_sdiff_add_card_eq_card hLiveSubset
  change qualified.card ≤ live.card + 2 * w
  omega

/-- At every distance `w`, the rows qualifying at distance `3 * w`
are at most as numerous as the rows qualifying at distance `w`
whose step stays in their block. -/
private theorem three_threshold_card_le {n : ℕ} {b : Fin n → Fin n} (hb : Monotone b)
    (a c w : ℕ) :
    (qualifyingRows b (3 * w)).card ≤ (liveRows b a c w).card := by
  by_cases hne : (qualifyingRows b (3 * w)).Nonempty
  · have hGap := qualifyingRows_card_add_two_mul_le hb hne
    have hLoss := qualifyingRows_card_le_liveRows_card_add_two_mul b a c w
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- The count factor for row `i` and a set of columns `S`. -/
private def countFactor {n : ℕ} (b : Fin n → Fin n) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (S.filter fun j => i.val ≤ j.val ∧ j.val ≤ (b i).val).card

/-- The label of the block containing a row, using zero-based cuts. -/
private def blockLabel (a c i : ℕ) : Fin 3 :=
  ⟨if i < a then 0 else if i < c then 1 else 2, by
    split
    · decide
    · split <;> decide⟩

/-- A block consists of the indices with the same block label. -/
private def blockSet {n : ℕ} (a c : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => blockLabel a c j.val = blockLabel a c i.val

private theorem blockLabel_eq_iff_lt_blockEnd {n a c : ℕ} {i j : Fin n}
    (hij : i.val ≤ j.val) :
    blockLabel a c j.val = blockLabel a c i.val ↔ j.val < blockEnd n a c i.val := by
  rw [← Fin.val_inj]
  change
    (if j.val < a then 0 else if j.val < c then 1 else 2) =
      (if i.val < a then 0 else if i.val < c then 1 else 2) ↔
    j.val < blockEnd n a c i.val
  by_cases hia : i.val < a
  · by_cases hja : j.val < a
    · simp [blockEnd, hia, hja]
    · by_cases hjc : j.val < c <;> simp [blockEnd, hia, hja, hjc]
  · have hja : ¬ j.val < a := by omega
    by_cases hic : i.val < c
    · by_cases hjc : j.val < c <;> simp [blockEnd, hia, hja, hic, hjc]
    · have hjc : ¬ j.val < c := by omega
      simp [blockEnd, hia, hja, hic, hjc, j.isLt]

private theorem block_countFactor_eq {n : ℕ} (b : Fin n → Fin n) (a c : ℕ) (i : Fin n) :
    countFactor b (blockSet a c i) i =
      min ((b i).val + 1) (blockEnd n a c i.val) - i.val := by
  let cols := (blockSet a c i).filter fun j => i.val ≤ j.val ∧ j.val ≤ (b i).val
  have hcols :
      cols.map Fin.valEmbedding =
        Finset.Ico i.val (min ((b i).val + 1) (blockEnd n a c i.val)) := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨hjBlock, hij, hjb⟩ := Finset.mem_filter.mp hj
      have hEnd := (blockLabel_eq_iff_lt_blockEnd hij).mp (Finset.mem_filter.mp hjBlock).2
      exact Finset.mem_Ico.mpr ⟨hij, lt_min (Nat.lt_succ_of_le hjb) hEnd⟩
    · intro hk
      obtain ⟨hik, hkUpper⟩ := Finset.mem_Ico.mp hk
      obtain ⟨hkb, hkEnd⟩ := lt_min_iff.mp hkUpper
      let j : Fin n := ⟨k, lt_of_lt_of_le hkb (b i).isLt⟩
      have hij : i.val ≤ j.val := hik
      have hjb : j.val ≤ (b i).val := Nat.le_of_lt_succ hkb
      have hjBlock : j ∈ blockSet a c i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blockLabel_eq_iff_lt_blockEnd hij).mpr hkEnd⟩
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨hjBlock, hij, hjb⟩, rfl⟩
  change cols.card = _
  rw [← Finset.card_map Fin.valEmbedding, hcols, Nat.card_Ico]

/-- The block count reaches `w + 1` exactly when the column at distance `w` is present. -/
private theorem le_block_countFactor_iff {n : ℕ} (b : Fin n → Fin n) (a c : ℕ) (i : Fin n) (w : ℕ) :
    w + 1 ≤ countFactor b (blockSet a c i) i ↔
      i.val + w ≤ (b i).val ∧ i.val + w < blockEnd n a c i.val := by
  rw [block_countFactor_eq]
  let upper := min ((b i).val + 1) (blockEnd n a c i.val)
  change w + 1 ≤ upper - i.val ↔ _
  have hStep : w + 1 ≤ upper - i.val ↔ i.val + w < upper := by omega
  rw [hStep]
  change i.val + w < min ((b i).val + 1) (blockEnd n a c i.val) ↔ _
  rw [lt_min_iff, Nat.lt_succ_iff]

/-- The residue of an index modulo three. -/
private def residueLabel (i : ℕ) : Fin 3 :=
  ⟨i % 3, Nat.mod_lt _ (by decide)⟩

/-- The indices in the residue class of row `i`. -/
private def residueSet {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => residueLabel j.val = residueLabel i.val

private def residueColumn (i : ℕ) : ℕ ↪ ℕ where
  toFun k := i + 3 * k
  inj' := by
    intro k l h
    change i + 3 * k = i + 3 * l at h
    omega

private theorem residue_countFactor_eq {n : ℕ} (b : Fin n → Fin n) (i : Fin n) :
    countFactor b (residueSet i) i =
      if i.val ≤ (b i).val then ((b i).val - i.val) / 3 + 1 else 0 := by
  let cols := (residueSet i).filter fun j => i.val ≤ j.val ∧ j.val ≤ (b i).val
  change cols.card = _
  by_cases hbi : i.val ≤ (b i).val
  · rw [ite_eq_left hbi]
    let offsets := Finset.range (((b i).val - i.val) / 3 + 1)
    have hcols : cols.map Fin.valEmbedding = offsets.map (residueColumn i.val) := by
      ext j
      constructor
      · intro hjMap
        obtain ⟨j, hjCol, rfl⟩ := Finset.mem_map.mp hjMap
        obtain ⟨hjResidue, hij, hjb⟩ := Finset.mem_filter.mp hjCol
        have hmod : j.val % 3 = i.val % 3 :=
          congrArg Fin.val (Finset.mem_filter.mp hjResidue).2
        let k := j.val / 3 - i.val / 3
        have hquot : i.val / 3 ≤ j.val / 3 := by omega
        have hk : i.val + 3 * k = j.val := by
          dsimp [k]
          omega
        have hBound : k ≤ ((b i).val - i.val) / 3 := by
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
          omega
        exact Finset.mem_map.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hBound), hk⟩
      · intro hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
        have hBound : k ≤ ((b i).val - i.val) / 3 :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hMul := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).1 hBound
        have hjb : i.val + 3 * k ≤ (b i).val := by omega
        let j : Fin n := ⟨i.val + 3 * k, lt_of_le_of_lt hjb (b i).isLt⟩
        have hij : i.val ≤ j.val := by
          change i.val ≤ i.val + 3 * k
          omega
        have hjResidue : j ∈ residueSet i := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, Fin.val_inj.mp ?_⟩
          change (i.val + 3 * k) % 3 = i.val % 3
          rw [Nat.add_mul_mod_self_left]
        exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨hjResidue, hij, hjb⟩, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hcols, Finset.card_map]
    exact Finset.card_range _
  · rw [ite_eq_right hbi]
    have hcols : cols = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨_, hij, hjb⟩ := Finset.mem_filter.mp hj
      exact hbi (le_trans hij hjb)
    rw [hcols, Finset.card_empty]

/-- The residue count reaches `w + 1` exactly when the column at distance `3 * w` is present. -/
private theorem le_residue_countFactor_iff {n : ℕ} (b : Fin n → Fin n) (i : Fin n) (w : ℕ) :
    w + 1 ≤ countFactor b (residueSet i) i ↔ i.val + 3 * w ≤ (b i).val := by
  rw [residue_countFactor_eq]
  by_cases hbi : i.val ≤ (b i).val
  · rw [ite_eq_left hbi, Nat.add_le_add_iff_right,
      Nat.le_div_iff_mul_le (by decide : 0 < 3)]
    omega
  · rw [ite_eq_right hbi]
    omega

private theorem block_threshold_rows_eq_liveRows {n : ℕ} (b : Fin n → Fin n) (a c w : ℕ) :
    (Finset.univ.filter fun i => w + 1 ≤ countFactor b (blockSet a c i) i) =
      liveRows b a c w := by
  ext i
  simp [liveRows, qualifyingRows]
  simpa only [Nat.succ_le_iff] using (le_block_countFactor_iff b a c i w)

private theorem residue_threshold_rows_eq_qualifyingRows {n : ℕ} (b : Fin n → Fin n) (w : ℕ) :
    (Finset.univ.filter fun i => w + 1 ≤ countFactor b (residueSet i) i) =
      qualifyingRows b (3 * w) := by
  ext i
  simp [qualifyingRows]
  simpa only [Nat.succ_le_iff] using (le_residue_countFactor_iff b i w)

private theorem residue_threshold_card_le_block_threshold_card {n : ℕ} {b : Fin n → Fin n}
    (hb : Monotone b) (a c w : ℕ) :
    (Finset.univ.filter fun i => w + 1 ≤ countFactor b (residueSet i) i).card ≤
      (Finset.univ.filter fun i => w + 1 ≤ countFactor b (blockSet a c i) i).card := by
  rw [residue_threshold_rows_eq_qualifyingRows, block_threshold_rows_eq_liveRows]
  exact three_threshold_card_le hb a c w

/-- The product of the count factors for the rows in one part. -/
private def partProduct {n : ℕ} (b : Fin n → Fin n) (S : Finset (Fin n)) : ℕ :=
  ∏ i ∈ S, countFactor b S i

private theorem prod_countFactor_by_label {n : ℕ} (b : Fin n → Fin n) (label : Fin n → Fin 3) :
    (∏ i, countFactor b (Finset.univ.filter fun j => label j = label i) i) =
      ∏ r : Fin 3, partProduct b (Finset.univ.filter fun j => label j = r) := by
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin n)) label]
  apply Finset.prod_congr rfl
  intro r _
  unfold partProduct
  apply Finset.prod_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- The global block product factors into the three consecutive blocks. -/
private theorem block_product_eq {n : ℕ} (b : Fin n → Fin n) (a c : ℕ) :
    (∏ i, countFactor b (blockSet a c i) i) =
      partProduct b (Finset.univ.filter fun i => blockLabel a c i.val = 0) *
      partProduct b (Finset.univ.filter fun i => blockLabel a c i.val = 1) *
      partProduct b (Finset.univ.filter fun i => blockLabel a c i.val = 2) := by
  unfold blockSet
  rw [prod_countFactor_by_label b (fun i => blockLabel a c i.val), Fin.prod_univ_three]

/-- The global residue product factors into the three residue classes. -/
private theorem residue_product_eq {n : ℕ} (b : Fin n → Fin n) :
    (∏ i, countFactor b (residueSet i) i) =
      partProduct b (Finset.univ.filter fun i => residueLabel i.val = 0) *
      partProduct b (Finset.univ.filter fun i => residueLabel i.val = 1) *
      partProduct b (Finset.univ.filter fun i => residueLabel i.val = 2) := by
  unfold residueSet
  rw [prod_countFactor_by_label b (fun i => residueLabel i.val), Fin.prod_univ_three]

private theorem prefix_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → Fin n} (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) :
    ∀ i, A i i = 1 := by
  intro i
  rw [hA i i, ite_eq_left (hdiag i)]

/-- The permanent of any principal set is the product of its forward allowed-column counts. -/
theorem principalPermanent_eq_rowFactor_prod {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → Fin n}
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) (s : Finset (Fin n)) :
    principalPermanent A s = ∏ i ∈ s, ((s.filter fun j => i ≤ j ∧ j ≤ b i).card : ℝ) := by
  have hbound : Monotone (fun i => (b i).val + 1) := by
    intro i j hij
    exact Nat.succ_le_succ (show (b i).val ≤ (b j).val from hb hij)
  have hprefix : ∀ i j, A i j = if j.val < (b i).val + 1 then 1 else 0 := by
    intro i j
    simpa only [Nat.lt_succ_iff, Fin.le_def] using hA i j
  simpa only [Nat.lt_succ_iff, Fin.le_def] using
    principalPermanent_prefix_of_diag A s _ hbound hprefix (prefix_diagonal hdiag hA)

private theorem principalPermanent_eq_partProduct {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → Fin n}
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) (s : Finset (Fin n)) :
    principalPermanent A s = (partProduct b s : ℝ) := by
  simp only [principalPermanent_eq_rowFactor_prod hb hdiag hA, partProduct, Nat.cast_prod,
    countFactor, Fin.le_def]

private theorem residue_factor_product_le_block_factor_product {n : ℕ}
    {b : Fin n → Fin n} (hb : Monotone b) (a c : ℕ) :
    (∏ i : Fin n, countFactor b (residueSet i) i) ≤
      ∏ i : Fin n, countFactor b (blockSet a c i) i := by
  apply finset_prod_le_of_threshold_counts rfl
  intro k
  cases k with
  | zero => simp
  | succ w => exact residue_threshold_card_le_block_threshold_card hb a c w

/-- The three disjoint row blocks dominate the three residue classes. -/
private theorem residue_permanent_product_le_disjoint {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → Fin n}
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) (a c : ℕ) :
    principalPermanent A (Finset.univ.filter fun i => residueLabel i.val = 0) *
      principalPermanent A (Finset.univ.filter fun i => residueLabel i.val = 1) *
      principalPermanent A (Finset.univ.filter fun i => residueLabel i.val = 2) ≤
    principalPermanent A (Finset.univ.filter fun i => blockLabel a c i.val = 0) *
      principalPermanent A (Finset.univ.filter fun i => blockLabel a c i.val = 1) *
      principalPermanent A (Finset.univ.filter fun i => blockLabel a c i.val = 2) := by
  have h := residue_factor_product_le_block_factor_product hb a c
  rw [residue_product_eq, block_product_eq] at h
  simp only [principalPermanent_eq_partProduct hb hdiag hA]
  exact_mod_cast h

open scoped Classical in
private theorem principalPermanent_eq_allowed_card {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n))
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    principalPermanent A s =
      (Fintype.card {σ : Equiv.Perm ↥s // ∀ i : ↥s, A i.val (σ i).val = 1} : ℝ) := by
  classical
  let allowed (σ : Equiv.Perm ↥s) : Prop := ∀ i : ↥s, A i.val (σ i).val = 1
  change principalPermanent A s = (Fintype.card {σ // allowed σ} : ℝ)
  unfold principalPermanent
  rw [← Matrix.permanent_transpose, Matrix.permanent, Fintype.card_subtype allowed,
    ← Finset.sum_boole (R := ℝ) allowed Finset.univ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∏ i : ↥s, A i.val (σ i).val) = if allowed σ then 1 else 0
  by_cases hσ : allowed σ
  · rw [ite_eq_left hσ]
    exact Finset.prod_eq_one fun i _ => hσ i
  · rw [ite_eq_right hσ]
    have hfail : ¬ ∀ i : ↥s, A i.val (σ i).val = 1 := hσ
    obtain ⟨i, hi⟩ := not_forall.mp hfail
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((h01 i.val (σ i).val).resolve_right hi)

private theorem principalPermanent_mono_of_zero_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hdiag : ∀ i, A i i = 1)
    {s t : Finset (Fin n)} (hst : s ⊆ t) :
    principalPermanent A s ≤ principalPermanent A t := by
  classical
  rw [principalPermanent_eq_allowed_card A s h01, principalPermanent_eq_allowed_card A t h01]
  exact Nat.cast_le.mpr (Fintype.card_le_of_embedding
    (principalAllowedPermEmbedding A hst (fun i _ _ => hdiag i)))

/-- The principal indices in the paper's one-based closed interval. -/
private def closedIndices (n lo hi : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => lo ≤ i.val + 1 ∧ i.val + 1 ≤ hi

/-- A residue class of the paper's one-based indices. -/
private def residueIndices (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i.val + 1) % 3 = r

private theorem disjoint_permanent_product_le_closed {n h₁ h₂ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → Fin n}
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) :
    principalPermanent A (Finset.univ.filter fun i => blockLabel h₁ h₂ i.val = 0) *
      principalPermanent A (Finset.univ.filter fun i => blockLabel h₁ h₂ i.val = 1) *
      principalPermanent A (Finset.univ.filter fun i => blockLabel h₁ h₂ i.val = 2) ≤
    principalPermanent A (closedIndices n 1 h₁) *
      principalPermanent A (closedIndices n h₁ h₂) *
      principalPermanent A (closedIndices n h₂ n) := by
  have h01 (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
    rw [hA i j]
    by_cases hj : j ≤ b i <;> simp [hj]
  have hnonneg (s : Finset (Fin n)) : 0 ≤ principalPermanent A s := by
    rw [principalPermanent_eq_partProduct hb hdiag hA]
    exact Nat.cast_nonneg _
  have hfirst :
      (Finset.univ.filter fun i : Fin n => blockLabel h₁ h₂ i.val = 0) ⊆
        closedIndices n 1 h₁ := by
    intro i hi
    have h := congrArg Fin.val (Finset.mem_filter.mp hi).2
    change (if i.val < h₁ then 0 else if i.val < h₂ then 1 else 2) = 0 at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs at h
    omega
  have hmiddle :
      (Finset.univ.filter fun i : Fin n => blockLabel h₁ h₂ i.val = 1) ⊆
        closedIndices n h₁ h₂ := by
    intro i hi
    have h := congrArg Fin.val (Finset.mem_filter.mp hi).2
    change (if i.val < h₁ then 0 else if i.val < h₂ then 1 else 2) = 1 at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs at h <;> omega
  have hlast :
      (Finset.univ.filter fun i : Fin n => blockLabel h₁ h₂ i.val = 2) ⊆
        closedIndices n h₂ n := by
    intro i hi
    have h := congrArg Fin.val (Finset.mem_filter.mp hi).2
    change (if i.val < h₁ then 0 else if i.val < h₂ then 1 else 2) = 2 at h
    have hiLt := i.isLt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs at h <;> omega
  have hmono {s t : Finset (Fin n)} (hst : s ⊆ t) :
      principalPermanent A s ≤ principalPermanent A t :=
    principalPermanent_mono_of_zero_one h01 (prefix_diagonal hdiag hA) hst
  exact mul_le_mul
    (mul_le_mul (hmono hfirst) (hmono hmiddle) (hnonneg _) (hnonneg _))
    (hmono hlast) (hnonneg _) (mul_nonneg (hnonneg _) (hnonneg _))

private theorem residueIndices_succ (n : ℕ) (r : Fin 3) :
    residueIndices n ((r.val + 1) % 3) =
      Finset.univ.filter (fun i => residueLabel i.val = r) := by
  ext i
  simp only [residueIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Fin.val_inj]
  change (i.val + 1) % 3 = (r.val + 1) % 3 ↔ i.val % 3 = r.val
  rw [Nat.add_mod i.val 1 3]
  have hr := r.isLt
  omega

/-- Pan–Skandera–Wang Conjecture 10.1 in the natural row-prefix presentation.
The products use the paper's one-based residue classes and closed intervals. -/
theorem conjecture_10_1 {n h₁ h₂ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → Fin n}
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0)
    (_hh₁ : 1 ≤ h₁) (_hcuts : h₁ < h₂) (_hh₂ : h₂ ≤ n) :
    principalPermanent A (Finset.univ.filter fun i => (i.val + 1) % 3 = 0) *
      principalPermanent A (Finset.univ.filter fun i => (i.val + 1) % 3 = 1) *
      principalPermanent A (Finset.univ.filter fun i => (i.val + 1) % 3 = 2) ≤
    principalPermanent A (Finset.univ.filter fun i => 1 ≤ i.val + 1 ∧ i.val + 1 ≤ h₁) *
      principalPermanent A (Finset.univ.filter fun i => h₁ ≤ i.val + 1 ∧ i.val + 1 ≤ h₂) *
      principalPermanent A (Finset.univ.filter fun i => h₂ ≤ i.val + 1 ∧ i.val + 1 ≤ n) := by
  change principalPermanent A (residueIndices n 0) *
      principalPermanent A (residueIndices n 1) *
      principalPermanent A (residueIndices n 2) ≤
    principalPermanent A (closedIndices n 1 h₁) *
      principalPermanent A (closedIndices n h₁ h₂) *
      principalPermanent A (closedIndices n h₂ n)
  have hdisjoint := residue_permanent_product_le_disjoint hb hdiag hA h₁ h₂
  have h0 : residueIndices n 0 = Finset.univ.filter (fun i => residueLabel i.val = 2) :=
    residueIndices_succ n 2
  have h1 : residueIndices n 1 = Finset.univ.filter (fun i => residueLabel i.val = 0) :=
    residueIndices_succ n 0
  have h2 : residueIndices n 2 = Finset.univ.filter (fun i => residueLabel i.val = 1) :=
    residueIndices_succ n 1
  rw [← h0, ← h1, ← h2] at hdisjoint
  calc
    _ = principalPermanent A (residueIndices n 1) *
        principalPermanent A (residueIndices n 2) *
        principalPermanent A (residueIndices n 0) := by ac_rfl
    _ ≤ _ := hdisjoint.trans (disjoint_permanent_product_le_closed hb hdiag hA)

end PSW.PanSkanderaWangThreeBlocks
