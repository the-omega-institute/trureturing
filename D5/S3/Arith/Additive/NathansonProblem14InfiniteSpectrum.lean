/- GID: D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Every positive spectrum containing one is realized over the naturals. -/

import Mathlib

open scoped BigOperators

namespace D5.S3.Arith.Additive.NathansonProblem14InfiniteSpectrum

/-- Sums of exactly `h` natural numbers from `A`, with repetition allowed. -/
private def fold (h : ℕ) (A : Set ℕ) : Set ℕ :=
  {x | ∃ f : Fin h → ℕ, (∀ j, f j ∈ A) ∧ (∑ j, f j) = x}

/-- The fold intersection equality at a fixed length. -/
private def Good (h : ℕ) (B E : Set ℕ) : Prop :=
  fold h (B ∩ E) = fold h B ∩ fold h E

/-- A particular value witnessing failure of the fold intersection equality. -/
private def FailureWitness (h w : ℕ) (B E : Set ℕ) : Prop :=
  w ∈ fold h B ∩ fold h E ∧ w ∉ fold h (B ∩ E)

private theorem FailureWitness.not_good {h w : ℕ} {B E : Set ℕ}
    (hw : FailureWitness h w B E) : ¬ Good h B E := by
  intro hg
  exact hw.2 (hg.symm ▸ hw.1)

private theorem fold_mono {h : ℕ} {S T : Set ℕ} (hST : S ⊆ T) :
    fold h S ⊆ fold h T := by
  rintro x ⟨f, hf, hsum⟩
  exact ⟨f, fun j => hST (hf j), hsum⟩

/-- Two increasing sequences have common elements at a common stage. -/
private theorem inter_iUnion {B E : ℕ → Set ℕ} (hB : Monotone B) (hE : Monotone E) :
    (⋃ i, B i) ∩ (⋃ i, E i) = ⋃ i, B i ∩ E i :=
  (Set.iUnion_inter_of_monotone hB hE).symm

/-- All entries of a finite tuple in an increasing union already occur together
at some stage. The empty tuple may be assigned stage zero. -/
private theorem exists_stage_of_tuple {S : ℕ → Set ℕ} (hS : Monotone S) {h : ℕ}
    (f : Fin h → ℕ) (hf : ∀ j, f j ∈ ⋃ i, S i) :
    ∃ i, ∀ j, f j ∈ S i := by
  classical
  have hstage : ∀ j, ∃ i, f j ∈ S i := fun j => Set.mem_iUnion.mp (hf j)
  choose n hn using hstage
  refine ⟨Finset.univ.sup n, fun j => ?_⟩
  exact hS (Finset.le_sup (f := n) (Finset.mem_univ j)) (hn j)

/-- Taking an exact finite fold commutes with an increasing union. -/
private theorem fold_iUnion (h : ℕ) {S : ℕ → Set ℕ} (hS : Monotone S) :
    fold h (⋃ i, S i) = ⋃ i, fold h (S i) := by
  ext x
  constructor
  · rintro ⟨f, hf, hsum⟩
    obtain ⟨i, hi⟩ := exists_stage_of_tuple hS f hf
    exact Set.mem_iUnion.mpr ⟨i, ⟨f, hi, hsum⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact fold_mono (Set.subset_iUnion S i) hi

/-- An equality valid at every stage at length `h` is valid for the unions. -/
private theorem good_iUnion {h : ℕ} {B E : ℕ → Set ℕ}
    (hB : Monotone B) (hE : Monotone E) (hg : ∀ i, Good h (B i) (E i)) :
    Good h (⋃ i, B i) (⋃ i, E i) := by
  have hA : Monotone (fun i => B i ∩ E i) :=
    fun _ _ hij _ hx => ⟨hB hij hx.1, hE hij hx.2⟩
  have hfoldB : Monotone (fun i => fold h (B i)) := fun _ _ hij => fold_mono (hB hij)
  have hfoldE : Monotone (fun i => fold h (E i)) := fun _ _ hij => fold_mono (hE hij)
  unfold Good
  calc
    fold h ((⋃ i, B i) ∩ (⋃ i, E i)) = ⋃ i, fold h (B i ∩ E i) := by
      rw [inter_iUnion hB hE, fold_iUnion h hA]
    _ = ⋃ i, fold h (B i) ∩ fold h (E i) := by
      exact congrArg Set.iUnion (funext hg)
    _ = (⋃ i, fold h (B i)) ∩ ⋃ i, fold h (E i) :=
      Set.iUnion_inter_of_monotone hfoldB hfoldE
    _ = fold h (⋃ i, B i) ∩ fold h (⋃ i, E i) := by
      rw [fold_iUnion h hB, fold_iUnion h hE]

/-- An absent sum stays absent if all elements added after stage `k` exceed
that sum, since each natural-number summand is bounded by the total. -/
private theorem not_mem_fold_iUnion {S : ℕ → Set ℕ} {h k w : ℕ}
    (hS : Monotone S) (hw : w ∉ fold h (S k))
    (hnew : ∀ i, k ≤ i → ∀ x ∈ S i, x ∉ S k → w < x) :
    w ∉ fold h (⋃ i, S i) := by
  rw [fold_iUnion h hS]
  intro hmem
  obtain ⟨i, f, hf, hsum⟩ := Set.mem_iUnion.mp hmem
  apply hw
  refine ⟨f, ?_, hsum⟩
  intro j
  by_contra hj
  have hlt : w < f j :=
    hnew (max k i) (le_max_left k i) (f j) (hS (le_max_right k i) (hf j)) hj
  have hle : f j ≤ ∑ l, f l :=
    Finset.single_le_sum (f := f) (fun l _ => Nat.zero_le (f l)) (Finset.mem_univ j)
  rw [hsum] at hle
  exact (not_lt_of_ge hle) hlt

/-- A stage's failure witness survives in the limit if every subsequently
added common element exceeds the witness. -/
private theorem failureWitness_iUnion {h k w : ℕ} {B E : ℕ → Set ℕ}
    (hB : Monotone B) (hE : Monotone E) (hw : FailureWitness h w (B k) (E k))
    (hnew : ∀ i, k ≤ i → ∀ x ∈ B i ∩ E i, x ∉ B k ∩ E k → w < x) :
    FailureWitness h w (⋃ i, B i) (⋃ i, E i) := by
  have hA : Monotone (fun i => B i ∩ E i) :=
    fun _ _ hij _ hx => ⟨hB hij hx.1, hE hij hx.2⟩
  refine ⟨⟨fold_mono (Set.subset_iUnion B k) hw.1.1,
    fold_mono (Set.subset_iUnion E k) hw.1.2⟩, ?_⟩
  rw [inter_iUnion hB hE]
  exact not_mem_fold_iUnion hA hw.2 hnew

private theorem fold_zero (A : Set ℕ) : fold 0 A = {0} := by
  ext x
  constructor
  · rintro ⟨f, _, hsum⟩
    have hx : x = 0 := by simpa using hsum.symm
    exact Set.mem_singleton_iff.mpr hx
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨fun _ => 0, fun i => Fin.elim0 i, by simp⟩

private theorem mem_fold_succ {h x : ℕ} {A : Set ℕ} :
    x ∈ fold (h + 1) A ↔ ∃ a ∈ A, ∃ y ∈ fold h A, a + y = x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0, hf 0, ∑ i : Fin h, f i.succ, ⟨fun i => f i.succ, ?_, rfl⟩, ?_⟩
    · intro i
      exact hf i.succ
    · exact (Fin.sum_univ_succ f).symm
  · rintro ⟨a, ha, y, ⟨f, hf, hsum⟩, rfl⟩
    refine ⟨Fin.cons a f, ?_, ?_⟩
    · intro i
      exact Fin.cases ha (fun j => hf j) i
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]

/-- A summand in `[0, M]` can be absorbed into the reserve by leaving `0` or `M`. -/
private theorem absorb_add {c M x e : ℕ} (hx : x ∈ Set.Icc c (c + M))
    (he : e ∈ Set.Icc 0 M) :
    ∃ x' ∈ Set.Icc c (c + M), ∃ a ∈ ({0, M} : Set ℕ), x + e = x' + a := by
  obtain ⟨hxLower, hxUpper⟩ := Set.mem_Icc.mp hx
  have heUpper := (Set.mem_Icc.mp he).2
  by_cases hsum : x + e ≤ c + M
  · exact ⟨x + e, Set.mem_Icc.mpr ⟨by omega, hsum⟩, 0, by simp, (Nat.add_zero _).symm⟩
  · exact ⟨x + e - M, Set.mem_Icc.mpr ⟨by omega, by omega⟩, M, by simp, by omega⟩

/-- Absorb a fold into the reserve one summand at a time, keeping common summands. -/
private theorem absorb_fold {A E : Set ℕ} {c M h x y : ℕ}
    (hzero : 0 ∈ A) (hM : M ∈ A) (hE : E ⊆ Set.Icc 0 M)
    (hx : x ∈ Set.Icc c (c + M)) (hy : y ∈ fold h (E ∪ Set.Icc c (c + M))) :
    ∃ x' ∈ Set.Icc c (c + M), ∃ z ∈ fold h (A ∪ Set.Icc c (c + M)), x + y = x' + z := by
  classical
  induction h generalizing x y with
  | zero =>
      rw [fold_zero, Set.mem_singleton_iff] at hy
      subst y
      exact ⟨x, hx, 0, by simp [fold_zero], rfl⟩
  | succ h ih =>
      obtain ⟨e, he, rest, hrest, rfl⟩ := mem_fold_succ.mp hy
      by_cases heCommon : e ∈ A ∪ Set.Icc c (c + M)
      · obtain ⟨x', hx', z, hz, hsum⟩ := ih hx hrest
        refine ⟨x', hx', e + z, mem_fold_succ.mpr ⟨e, heCommon, z, hz, rfl⟩, ?_⟩
        omega
      · change e ∈ E ∨ e ∈ Set.Icc c (c + M) at he
        have heE : e ∈ E := he.resolve_right (fun heI => heCommon (Or.inr heI))
        obtain ⟨reserve, hreserve, a, ha, hstep⟩ := absorb_add hx (hE heE)
        have haA : a ∈ A := by
          rcases Set.mem_insert_iff.mp ha with rfl | haM
          · exact hzero
          · rw [Set.mem_singleton_iff.mp haM]
            exact hM
        obtain ⟨x', hx', z, hz, hsum⟩ := ih hreserve hrest
        refine ⟨x', hx', a + z, mem_fold_succ.mpr ⟨a, Or.inl haA, z, hz, rfl⟩, ?_⟩
        omega

/-- An interval summand lets the whole tuple be replaced at the same length and sum. -/
private theorem absorb_tuple {A E : Set ℕ} {c M h : ℕ} (hzero : 0 ∈ A) (hM : M ∈ A)
    (hE : E ⊆ Set.Icc 0 M) {f : Fin h → ℕ}
    (hf : ∀ i, f i ∈ E ∪ Set.Icc c (c + M)) (hpivot : ∃ i, f i ∈ Set.Icc c (c + M)) :
    ∃ g : Fin h → ℕ, (∀ i, g i ∈ A ∪ Set.Icc c (c + M)) ∧ (∑ i, g i) = ∑ i, f i := by
  obtain ⟨pivot, hpivot⟩ := hpivot
  cases h with
  | zero => exact Fin.elim0 pivot
  | succ h =>
      have hrest : (∑ i : Fin h, f (pivot.succAbove i)) ∈ fold h (E ∪ Set.Icc c (c + M)) :=
        ⟨fun i => f (pivot.succAbove i), fun i => hf (pivot.succAbove i), rfl⟩
      obtain ⟨x, hx, z, hz, hsum⟩ := absorb_fold hzero hM hE hpivot hrest
      change (∑ i, f i) ∈ fold (h + 1) (A ∪ Set.Icc c (c + M))
      exact mem_fold_succ.mpr ⟨x, Or.inr hx, z, hz,
        hsum.symm.trans (Fin.sum_univ_succAbove f pivot).symm⟩

private theorem fold_bound {h n M : ℕ} {S : Set ℕ}
    (hS : ∀ x ∈ S, x ≤ M) (hn : n ∈ fold h S) : n ≤ h * M := by
  obtain ⟨f, hf, rfl⟩ := hn
  calc
    (∑ i, f i) ≤ ∑ _i : Fin h, M := Finset.sum_le_sum fun i _ => hS _ (hf i)
    _ = h * M := by simp

private theorem fold_restrict {h n : ℕ} {S T : Set ℕ}
    (hST : ∀ x ∈ T, x ≤ n → x ∈ S) (hn : n ∈ fold h T) : n ∈ fold h S := by
  obtain ⟨f, hf, hsum⟩ := hn
  refine ⟨f, fun i => hST _ (hf i) ?_, hsum⟩
  rw [← hsum]
  exact Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)

private theorem fold_pad {S : Set ℕ} (hzero : 0 ∈ S) {h k n : ℕ}
    (hk : h ≤ k) (hn : n ∈ fold h S) : n ∈ fold k S := by
  induction k, hk using Nat.le_induction with
  | base => exact hn
  | succ _ _ ih =>
      exact mem_fold_succ.mpr ⟨0, hzero, n, ih, by simp⟩

private theorem fold_const {S : Set ℕ} {a : ℕ} (ha : a ∈ S) (h : ℕ) :
    h * a ∈ fold h S := by
  exact ⟨fun _ => a, fun _ => ha, by simp⟩

private theorem fold_one {S : Set ℕ} {a : ℕ} (ha : a ∈ S) : a ∈ fold 1 S := by
  simpa using fold_const ha 1

/-- The overlapping intervals of sums of the common top block cover every
integer from its lower endpoint up to the maximal sum. -/
private theorem fold_top_interval {S : Set ℕ} {t : ℕ} (ht : 0 < t)
    (hzero : 0 ∈ S) (hJ : Set.Icc t (2 * t) ⊆ S)
    {h n : ℕ} (hn : t ≤ n) (hupper : n ≤ h * (2 * t)) : n ∈ fold h S := by
  induction h generalizing n with
  | zero => simp at hupper; omega
  | succ h ih =>
      by_cases hsmall : n ≤ 2 * t
      · exact fold_pad hzero (by omega) (fold_one (hJ ⟨hn, hsmall⟩))
      · have hh : 1 ≤ h := by
          by_contra hh
          have : h = 0 := by omega
          subst h
          simp at hupper
          omega
        rw [Nat.succ_mul] at hupper
        by_cases hlarge : 3 * t ≤ n
        · have hrest : n - 2 * t ∈ fold h S := ih (by omega) (by omega)
          exact mem_fold_succ.mpr ⟨2 * t, hJ ⟨by omega, le_rfl⟩,
            n - 2 * t, hrest, by omega⟩
        · have hrest : t ∈ fold h S :=
            fold_pad hzero hh (fold_one (hJ ⟨le_rfl, by omega⟩))
          exact mem_fold_succ.mpr ⟨n - t, hJ ⟨by omega, by omega⟩,
            t, hrest, by omega⟩

/-- A finite pair with common set `B ∩ E`, common maximum `M`, and
a threshold after which all sums from `E` can be made from the common set. -/
private structure Stage where
  B : Set ℕ
  E : Set ℕ
  M : ℕ
  K : ℕ
  zero_mem : 0 ∈ B ∩ E
  max_mem : M ∈ B ∩ E
  boundB : B ⊆ Set.Icc 0 M
  boundE : E ⊆ Set.Icc 0 M
  stable : ∀ h, K ≤ h → fold h E = fold h (B ∩ E)

private def Stage.common (s : Stage) : Set ℕ := s.B ∩ s.E

private theorem Stage.witness_lt_threshold (s : Stage) {h w : ℕ}
    (hw : FailureWitness h w s.B s.E) : h < s.K := by
  by_contra hc
  have he := hw.1.2
  rw [s.stable h (by omega)] at he
  exact hw.2 he

private theorem Stage.witness_bound (s : Stage) {h w : ℕ}
    (hw : FailureWitness h w s.B s.E) : w ≤ s.K * s.M :=
  (fold_bound (fun _a hx => (s.boundE hx).2) hw.1.2).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (s.witness_lt_threshold hw)))

/-- The exact arithmetic extension. All old failures survive, and the only
new failure value at any positive order is `w = d * (d+1) * L` at order `d`.
The bounds ensure that the next stage can protect all earlier witnesses. -/
private theorem arithmetic_extension (s : Stage) {d L : ℕ} (hd : 2 ≤ d)
    (hL : (s.K + d) * s.M < L) :
    ∃ t : Stage,
      t.M = 2 * (d * ((d + 1) * L) + 1) ∧ t.K = max s.K (d + 1) ∧
      s.B ⊆ t.B ∧ s.E ⊆ t.E ∧
      (∀ x ∈ t.common, x ∉ s.common → s.K * s.M < x) ∧
      ∀ h n,
        (FailureWitness h n t.B t.E ↔
          FailureWitness h n s.B s.E ∨ (h = d ∧ n = d * ((d + 1) * L))) := by
  let A := s.common
  let c := d * L
  let b := (d + 1) * L
  let w := d * b
  let u := w + 1
  let I := Set.Icc c (c + s.M)
  let J := Set.Icc u (2 * u)
  let A' := A ∪ I ∪ J
  let B' := s.B ∪ I ∪ J ∪ {b}
  let E' := s.E ∪ I ∪ J ∪ {w}
  have hKM : s.K * s.M < L :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hL
  have hdM : d * s.M < L :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hL
  have hML : s.M < L :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < d)) hdM
  have hLc : L ≤ c := Nat.le_mul_of_pos_left _ (by omega : 0 < d)
  have hcb : c + s.M < b := by dsimp [b, c]; rw [Nat.add_mul]; omega
  have hbw : b < w := by
    have hbpos : 0 < b := by omega
    have : 2 * b ≤ w := Nat.mul_le_mul_right b hd
    omega
  have hcw : c + s.M < w := hcb.trans hbw
  have hMbound : s.M ≤ 2 * u := by omega
  have hBsub : s.B ⊆ B' := fun _ hx => Or.inl (Or.inl (Or.inl hx))
  have hEsub : s.E ⊆ E' := fun _ hx => Or.inl (Or.inl (Or.inl hx))
  have hAold : A ⊆ A' := fun _ hx => Or.inl (Or.inl hx)
  have hI : I ⊆ A' := fun _ hx => Or.inl (Or.inr hx)
  have hJ : J ⊆ A' := fun _ hx => Or.inr hx
  have hAB : A' ⊆ B' := by
    rintro x ((hx | hx) | hx)
    · exact hBsub hx.1
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
  have hAE : A' ⊆ E' := by
    rintro x ((hx | hx) | hx)
    · exact hEsub hx.2
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
  have hInt : B' ∩ E' = A' := by
    apply Set.Subset.antisymm
    · rintro x ⟨((hxB | hxI) | hxJ) | hxb, ((hxE | hyI) | hyJ) | hxw⟩
      all_goals first
        | exact hI hxI
        | exact hI hyI
        | exact hJ hxJ
        | exact hJ hyJ
        | exact hAold ⟨hxB, hxE⟩
        | (have hb := Set.mem_singleton_iff.mp hxb
           have hw := Set.mem_singleton_iff.mp hxw
           omega)
        | (have hb := Set.mem_singleton_iff.mp hxb
           have he := (s.boundE hxE).2
           omega)
        | (have hw := Set.mem_singleton_iff.mp hxw
           have hb := (s.boundB hxB).2
           omega)
    · exact fun _ hx => ⟨hAB hx, hAE hx⟩
  have h0 : 0 ∈ A' := hAold s.zero_mem
  have hmax : 2 * u ∈ A' := hJ ⟨by omega, le_rfl⟩
  have hBbound : B' ⊆ Set.Icc 0 (2 * u) := by
    rintro x (((hx | hx) | hx) | hx)
    · exact ⟨Nat.zero_le _, ((s.boundB hx).2).trans hMbound⟩
    · exact ⟨Nat.zero_le _, hx.2.trans (by omega)⟩
    · exact ⟨Nat.zero_le _, hx.2⟩
    · have hx' := Set.mem_singleton_iff.mp hx
      exact ⟨Nat.zero_le _, by omega⟩
  have hEbound : E' ⊆ Set.Icc 0 (2 * u) := by
    rintro x (((hx | hx) | hx) | hx)
    · exact ⟨Nat.zero_le _, ((s.boundE hx).2).trans hMbound⟩
    · exact ⟨Nat.zero_le _, hx.2.trans (by omega)⟩
    · exact ⟨Nat.zero_le _, hx.2⟩
    · have hx' := Set.mem_singleton_iff.mp hx
      exact ⟨Nat.zero_le _, by omega⟩
  have belowB : ∀ x ∈ B', x < L → x ∈ s.B := by
    rintro x (((hx | hx) | hx) | hx) hlt
    · exact hx
    · have := hx.1
      omega
    · have := hx.1
      omega
    · have := Set.mem_singleton_iff.mp hx
      omega
  have belowE : ∀ x ∈ E', x < L → x ∈ s.E := by
    rintro x (((hx | hx) | hx) | hx) hlt
    · exact hx
    · have := hx.1
      omega
    · have := hx.1
      omega
    · have := Set.mem_singleton_iff.mp hx
      omega
  have belowA : ∀ x ∈ A', x < L → x ∈ A :=
    fun x hx hlt => ⟨belowB x (hAB hx) hlt, belowE x (hAE hx) hlt⟩
  have old_small : ∀ h, h < s.K → ∀ n ∈ fold h s.E, n < L := by
    intro h hh n hn
    exact lt_of_le_of_lt ((fold_bound (fun x hx => (s.boundE hx).2) hn).trans
      (Nat.mul_le_mul_right _ (by omega))) hKM
  have below_w : ∀ h n, n < w → n ∈ fold h E' →
      n ∈ fold h A' ∨ (n ∈ fold h s.E ∧ n < L) := by
    intro h n hn hE
    have hmem : n ∈ fold h (s.E ∪ I) := by
      apply fold_restrict _ hE
      rintro x (((hx | hx) | hx) | hx) hxle
      · exact Or.inl hx
      · exact Or.inr hx
      · have := hx.1
        omega
      · have := Set.mem_singleton_iff.mp hx
        omega
    obtain ⟨f, hf, hsum⟩ := hmem
    by_cases hpivot : ∃ i, f i ∈ I
    · obtain ⟨g, hg, hgsum⟩ :=
        absorb_tuple s.zero_mem s.max_mem s.boundE hf hpivot
      exact Or.inl (fold_mono (fun _ hx => Or.inl hx)
        ⟨g, hg, hgsum.trans hsum⟩)
    · have hold : n ∈ fold h s.E := by
        refine ⟨f, fun i => (hf i).resolve_right ?_, hsum⟩
        exact fun hi => hpivot ⟨i, hi⟩
      by_cases hk : s.K ≤ h
      · exact Or.inl (fold_mono hAold (s.stable h hk ▸ hold))
      · exact Or.inr ⟨hold, old_small h (by omega) n hold⟩
  have at_wA_large : ∀ h, d + 1 ≤ h → w ∈ fold h A' := by
    intro h hh
    have hc : c ∈ A' := hI ⟨le_rfl, by omega⟩
    have hprod : (d+1) * c = w := by dsimp [c, w, b]; ring
    rw [← hprod]
    exact fold_pad h0 hh (fold_const hc (d+1))
  have at_wA_small : ∀ h, h ≤ d → w ∉ fold h A' := by
    intro h hh hn
    have hn' : w ∈ fold h (A ∪ I) := by
      apply fold_restrict _ hn
      rintro x (hx | hx) hxle
      · exact hx
      · have := hx.1
        omega
    have hbound : w ≤ h * (c + s.M) := fold_bound (fun x hx => by
      rcases hx with hx | hx
      · exact ((s.boundB hx.1).2).trans (by omega)
      · exact hx.2) hn'
    have hprod : d * (c + s.M) < w := by
      have heq : w = d * c + d * L := by dsimp [w, b, c]; ring
      have hLle : L ≤ d * L := hLc
      rw [Nat.mul_add, heq]
      omega
    exact (not_lt_of_ge (hbound.trans (Nat.mul_le_mul_right _ hh))) hprod
  have at_wB_small : ∀ h, h < d → w ∉ fold h B' := by
    intro h hh hn
    have hn' : w ∈ fold h (s.B ∪ I ∪ {b}) := by
      apply fold_restrict _ hn
      rintro x (((hx | hx) | hx) | hx) hxle
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · have := hx.1
        omega
      · exact Or.inr hx
    have hbound : w ≤ h * b := fold_bound (fun x hx => by
      rcases hx with (hx | hx) | hx
      · exact ((s.boundB hx).2).trans (by omega)
      · exact hx.2.trans (by omega)
      · exact le_of_eq (Set.mem_singleton_iff.mp hx)) hn'
    have hlt : h * b < w := Nat.mul_lt_mul_of_pos_right hh (by omega)
    omega
  have at_w_failure : w ∈ fold d B' ∩ fold d E' ∧ w ∉ fold d A' := by
    refine ⟨⟨fold_const (Or.inr (Set.mem_singleton b)) d, ?_⟩, at_wA_small d le_rfl⟩
    exact fold_pad (hAE h0) (by omega) (fold_one (Or.inr (Set.mem_singleton w)))
  have above_w : ∀ h n, w < n → n ∈ fold h E' → n ∈ fold h A' := by
    intro h n hn hE
    have hupper := fold_bound (fun x hx => (hEbound hx).2) hE
    exact fold_top_interval (by omega : 0 < u) h0 hJ (by omega : u ≤ n) hupper
  have hstable : ∀ h, max s.K (d + 1) ≤ h → fold h E' = fold h A' := by
    intro h hh
    apply Set.Subset.antisymm _ (fold_mono hAE)
    intro n hn
    rcases lt_trichotomy n w with hlt | rfl | hgt
    · rcases below_w h n hlt hn with ha | ⟨he, _⟩
      · exact ha
      · exact fold_mono hAold (s.stable h ((le_max_left _ _).trans hh) ▸ he)
    · exact at_wA_large h ((le_max_right _ _).trans hh)
    · exact above_w h n hgt hn
  let t : Stage := {
    B := B'
    E := E'
    M := 2*u
    K := max s.K (d+1)
    zero_mem := hInt.symm ▸ h0
    max_mem := hInt.symm ▸ hmax
    boundB := hBbound
    boundE := hEbound
    stable := fun h hh => hInt.symm ▸ hstable h hh }
  refine ⟨t, rfl, rfl, hBsub, hEsub, ?_, ?_⟩
  · intro x hx hnot
    have hx' : x ∈ A' := hInt ▸ hx
    by_contra hc
    exact hnot (belowA x hx' (by omega))
  · intro h n
    change (n ∈ fold h B' ∩ fold h E' ∧ n ∉ fold h (B' ∩ E')) ↔ _
    rw [hInt]
    constructor
    · rintro ⟨⟨hb, he⟩, hnot⟩
      rcases lt_trichotomy n w with hlt | rfl | hgt
      · rcases below_w h n hlt he with ha | ⟨heold, hnL⟩
        · exact False.elim (hnot ha)
        · have hbold := fold_restrict (fun x hx hle => belowB x hx (by omega)) hb
          exact Or.inl ⟨⟨hbold, heold⟩, fun ha => hnot (fold_mono hAold ha)⟩
      · right
        refine ⟨?_, rfl⟩
        have hge : d ≤ h := by
          by_contra hc
          exact at_wB_small h (by omega) hb
        have hle : h ≤ d := by
          by_contra hc
          exact hnot (at_wA_large h (by omega))
        omega
      · exact False.elim (hnot (above_w h n hgt he))
    · rintro (hw | ⟨rfl, rfl⟩)
      · have hnL := old_small h (s.witness_lt_threshold hw) n hw.1.2
        refine ⟨⟨fold_mono hBsub hw.1.1, fold_mono hEsub hw.1.2⟩, ?_⟩
        exact fun ha => hw.2 (fold_restrict (fun x hx hle => belowA x hx (by omega)) ha)
      · exact at_w_failure

private theorem good_iff_no_failure {h : ℕ} {B E : Set ℕ} :
    Good h B E ↔ ∀ w, ¬ FailureWitness h w B E := by
  constructor
  · intro hg w hw
    exact hw.not_good hg
  · intro hnone
    apply Set.Subset.antisymm
    · intro n hn
      exact ⟨fold_mono Set.inter_subset_left hn, fold_mono Set.inter_subset_right hn⟩
    · intro n hn
      by_contra hc
      exact hnone n ⟨hn, hc⟩

private def initialStage : Stage where
  B := {0}
  E := {0}
  M := 0
  K := 0
  zero_mem := by simp
  max_mem := by simp
  boundB := by simp
  boundE := by simp
  stable := by simp

private def newWitness (s : Stage) (d : ℕ) : ℕ :=
  d * ((d + 1) * ((s.K + d) * s.M + 1))

/-- A stage processes one candidate order. If that order is wanted in the
spectrum the stage can stay fixed. Otherwise it introduces one failure. -/
private structure Step (X : Set ℕ) (d : ℕ) (s t : Stage) : Prop where
  monoB : s.B ⊆ t.B
  monoE : s.E ⊆ t.E
  new_large : ∀ x ∈ t.common, x ∉ s.common → s.K * s.M < x
  failures : ∀ h n, (FailureWitness h n t.B t.E ↔
    FailureWitness h n s.B s.E ∨ (d ∉ X ∧ h = d ∧ n = newWitness s d))

private theorem exists_step (X : Set ℕ) (s : Stage) (d : ℕ) (hd : 2 ≤ d) :
    ∃ t : Stage, Step X d s t := by
  classical
  by_cases hX : d ∈ X
  · refine ⟨s, ⟨Set.Subset.rfl, Set.Subset.rfl, ?_, ?_⟩⟩
    · intro _ hx hn
      exact (hn hx).elim
    · intro h n
      simp [hX]
  · obtain ⟨t, _, _, hb, he, hnew, hfail⟩ :=
      arithmetic_extension s hd (L := (s.K + d) * s.M + 1) (by omega)
    refine ⟨t, ⟨hb, he, hnew, ?_⟩⟩
    intro h n
    simpa [newWitness, hX] using hfail h n

/-- Enumerate omitted orders by testing successive integers starting at two.
This also works when there are no omitted orders or only finitely many. -/
private noncomputable def stages (X : Set ℕ) : ℕ → Stage
  | 0 => initialStage
  | i + 1 => Classical.choose (exists_step X (stages X i) (i + 2) (by omega))

private theorem stages_step (X : Set ℕ) (i : ℕ) :
    Step X (i + 2) (stages X i) (stages X (i + 1)) :=
  Classical.choose_spec (exists_step X (stages X i) (i + 2) (by omega))

private theorem stages_good (X : Set ℕ) {h : ℕ} (hX : h ∈ X) :
    ∀ i, Good h (stages X i).B (stages X i).E := by
  intro i
  induction i with
  | zero => simp [stages, initialStage, Good]
  | succ i ih =>
      apply good_iff_no_failure.mpr
      intro n hn
      rcases (stages_step X i).failures h n |>.mp hn with hw | ⟨hx, heq, _⟩
      · exact hw.not_good ih
      · exact hx (heq ▸ hX)

private theorem stages_failure_persistent (X : Set ℕ) {h w k : ℕ}
    (hw : FailureWitness h w (stages X k).B (stages X k).E) :
    ∀ i, k ≤ i → FailureWitness h w (stages X i).B (stages X i).E := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hw
  | succ i _ ih =>
      exact ((stages_step X i).failures h w).mpr (Or.inl ih)

private theorem stages_new_above_witness (X : Set ℕ) {h w k : ℕ}
    (hw : FailureWitness h w (stages X k).B (stages X k).E) :
    ∀ i, k ≤ i → ∀ x ∈ (stages X i).common, x ∉ (stages X k).common → w < x := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
      intro _ hx hn
      exact (hn hx).elim
  | succ i hi ih =>
      intro x hx hn
      by_cases hxold : x ∈ (stages X i).common
      · exact ih x hxold hn
      · have hwi := stages_failure_persistent X hw i hi
        exact ((stages X i).witness_bound hwi).trans_lt
          ((stages_step X i).new_large x hx hxold)

/-- The increasing union of the finite pairs realizes every prescribed
positive spectrum containing one for the two-set intersection identity. -/
private theorem exists_pair (X : Set ℕ) (h1 : 1 ∈ X) :
    ∃ B E : Set ℕ, ∀ h, 0 < h → (Good h B E ↔ h ∈ X) := by
  let B := fun i => (stages X i).B
  let E := fun i => (stages X i).E
  have hB : Monotone B := monotone_nat_of_le_succ fun i => (stages_step X i).monoB
  have hE : Monotone E := monotone_nat_of_le_succ fun i => (stages_step X i).monoE
  refine ⟨⋃ i, B i, ⋃ i, E i, ?_⟩
  intro h hh
  constructor
  · intro hg
    by_contra hx
    have hd : 2 ≤ h := by
      by_contra hc
      have heq : h = 1 := by omega
      exact hx (heq ▸ h1)
    let i := h - 2
    have heq : i + 2 = h := by omega
    let w := newWitness (stages X i) (i + 2)
    have hw : FailureWitness h w (B (i + 1)) (E (i + 1)) := by
      apply ((stages_step X i).failures h w).mpr
      exact Or.inr ⟨heq.symm ▸ hx, heq.symm, rfl⟩
    have hwlim := failureWitness_iUnion hB hE hw
      (stages_new_above_witness X hw)
    exact hwlim.not_good hg
  · intro hx
    exact good_iUnion hB hE (stages_good X hx)

/-- Doubling the underlying sets preserves all exact folds and leaves every
odd number available to distinguish additional members of the family. -/
private def double (S : Set ℕ) : Set ℕ := (fun n => 2 * n) '' S

private theorem double_injective : Function.Injective (fun n : ℕ => 2 * n) := by
  intro a b hab
  change 2 * a = 2 * b at hab
  omega

private theorem fold_double (h : ℕ) (S : Set ℕ) : fold h (double S) = double (fold h S) := by
  classical
  ext n
  constructor
  · rintro ⟨f, hf, hs⟩
    change ∀ i, ∃ x ∈ S, 2 * x = f i at hf
    choose g hg hfg using hf
    refine ⟨∑ i, g i, ⟨g, hg, rfl⟩, ?_⟩
    change 2 * (∑ i, g i) = n
    rw [Finset.mul_sum, ← hs]
    exact Finset.sum_congr rfl (fun i _ => hfg i)
  · rintro ⟨n, ⟨f, hf, hs⟩, rfl⟩
    refine ⟨fun i => 2 * f i, fun i => ⟨f i, hf i, rfl⟩, ?_⟩
    rw [← Finset.mul_sum, hs]

private theorem good_double (h : ℕ) (B E : Set ℕ) :
    Good h (double B) (double E) ↔ Good h B E := by
  have hinter (S T : Set ℕ) : double (S ∩ T) = double S ∩ double T :=
    Set.image_inter double_injective
  unfold Good
  rw [← hinter B E, fold_double, fold_double, fold_double, ← hinter]
  exact Set.image_eq_image double_injective

private theorem odd_not_double (S : Set ℕ) (n : ℕ) : 2 * n + 1 ∉ double S := by
  rintro ⟨m, _, hm⟩
  change 2 * m = 2 * n + 1 at hm
  omega

/-- Adjoin distinct odd elements to copies of the first doubled set.
The two original doubled sets occur at indices zero and one. -/
private def family (B E : Set ℕ) : ℕ → Set ℕ
  | 0 => double B
  | 1 => double E
  | n + 2 => double B ∪ {2 * n + 1}

private theorem family_inter (B E : Set ℕ) :
    (⋂ i, family B E i) = double B ∩ double E := by
  ext x
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro hx
    exact ⟨hx 0, hx 1⟩
  · rintro ⟨hb, he⟩ i
    match i with
    | 0 => exact hb
    | 1 => exact he
    | n + 2 => exact Or.inl hb

private theorem family_fold_inter (h : ℕ) (B E : Set ℕ) :
    (⋂ i, fold h (family B E i)) = fold h (double B) ∩ fold h (double E) := by
  ext x
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro hx
    exact ⟨hx 0, hx 1⟩
  · rintro ⟨hb, he⟩ i
    match i with
    | 0 => exact hb
    | 1 => exact he
    | n + 2 => exact fold_mono Set.subset_union_left hb

private theorem family_infinite_range (B E : Set ℕ) : (Set.range (family B E)).Infinite := by
  have hinj : Function.Injective (fun n => family B E (n + 2)) := by
    intro n m heq
    change family B E (n + 2) = family B E (m + 2) at heq
    have hn : 2 * n + 1 ∈ family B E (n + 2) := Or.inr (Set.mem_singleton _)
    rw [heq] at hn
    change 2 * n + 1 ∈ double B ∨ 2 * n + 1 ∈ ({2 * m + 1} : Set ℕ) at hn
    have hx := Set.mem_singleton_iff.mp (hn.resolve_left (odd_not_double B n))
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 2, rfl⟩

private theorem iInter_surjective {Q : Type*} {f : Q → ℕ}
    (hf : Function.Surjective f) (S : ℕ → Set ℕ) :
    (⋂ q, S (f q)) = ⋂ n, S n := by
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro hx n
    obtain ⟨q, rfl⟩ := hf n
    exact hx q
  · exact fun hx q => hx (f q)

/-- Every set of positive integers containing one is the exact spectrum of an
infinite-range family of subsets of the nonnegative integers. -/
theorem result (X : Set ℕ) (hzero : 0 ∉ X) (hone : 1 ∈ X) (Q : Type*) [Infinite Q] :
    ∃ A : Q → Set ℕ, (Set.range A).Infinite ∧
      X = {h | 0 < h ∧ fold h (⋂ q, A q) = ⋂ q, fold h (A q)} := by
  classical
  obtain ⟨B, E, hpair⟩ := exists_pair X hone
  let e := Infinite.natEmbedding Q
  let f : Q → ℕ := Function.invFun e
  have hf : Function.Surjective f := Function.invFun_surjective e.injective
  let A : Q → Set ℕ := fun q => family B E (f q)
  refine ⟨A, ?_, ?_⟩
  · apply (family_infinite_range B E).mono
    rintro _ ⟨n, rfl⟩
    obtain ⟨q, hq⟩ := hf n
    exact ⟨q, by simp [A, hq]⟩
  · symm
    ext h
    change (0 < h ∧ fold h (⋂ q, family B E (f q)) =
      ⋂ q, fold h (family B E (f q))) ↔ h ∈ X
    rw [iInter_surjective hf (family B E),
      iInter_surjective hf (fun n => fold h (family B E n)),
      family_inter, family_fold_inter]
    change (0 < h ∧ Good h (double B) (double E)) ↔ h ∈ X
    rw [good_double]
    constructor
    · exact fun ⟨hh, hg⟩ => (hpair h hh).mp hg
    · intro hx
      have hh : 0 < h := by
        by_contra hc
        have heq : h = 0 := by omega
        exact hzero (heq ▸ hx)
      exact ⟨hh, (hpair h hh).mpr hx⟩

end D5.S3.Arith.Additive.NathansonProblem14InfiniteSpectrum
