/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The proportion of chronological native address words in each observed row cylinder is its three-state Markov probability. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw

namespace D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw

open HurwitzGateRelation (Gate)

noncomputable section

/-- The observation made at position k of a finite chronological address word. -/
def wordRow {n : ℕ} (prior : Equiv.Perm Row) (gates : Fin n → Gate) (k : Fin n) : Row :=
  prior ((productPerm (List.ofFn fun i : Fin (k.val+1) => gates ⟨i.val, by omega⟩)).symm 0)

/-- A finite word and every extension have the same observed prefix. -/
theorem wordRow_restrict (prior : Equiv.Perm Row) (gates : ℕ → Gate) {n : ℕ} (k : Fin n) :
    wordRow prior (fun i : Fin n => gates i.val) k =
      prior ((productPerm (List.ofFn (fun i : Fin (k.val + 1) => gates i.val))).symm 0) := rfl

private theorem headRow (prior : Equiv.Perm Row) {n : ℕ} (g : Gate) (tail : Fin n → Gate) :
    wordRow prior (Fin.cons g tail) 0 = prior ((beatPerm g).symm 0) := by
  simp [wordRow, List.ofFn_succ, productPerm, Fin.cons_zero]

private theorem tailRow (prior : Equiv.Perm Row) {n : ℕ} (g : Gate) (tail : Fin n → Gate)
    (k : Fin n) :
    wordRow prior (Fin.cons g tail) k.succ =
      wordRow ((beatPerm g).symm.trans prior) tail k := by
  simp only [wordRow, Fin.val_succ, List.ofFn_succ, productPerm]
  rfl

private def realizesRows {n : ℕ} (prior : Equiv.Perm Row) (word : ℕ → Row)
    (gates : Fin n → Gate) : Prop := ∀ k, wordRow prior gates k = word k.val

private theorem matches_cons (prior : Equiv.Perm Row) (word : ℕ → Row) {n : ℕ}
    (g : Gate) (tail : Fin n → Gate) :
    realizesRows prior word (Fin.cons g tail) ↔
      prior ((beatPerm g).symm 0) = word 0 ∧
        realizesRows ((beatPerm g).symm.trans prior) (fun k => word (k+1)) tail := by
  simp only [realizesRows, Fin.forall_fin_succ, headRow, tailRow, Fin.val_zero, Fin.val_succ]

open Classical in
/-- Exact number of native address words whose induced frames give the prescribed rows. -/
def nativeWordCount (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Gate)).filter (realizesRows prior word)).card

open Classical in
private theorem count_eq_sum (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) :
    (nativeWordCount prior word n : ℝ) =
      ∑ gates : Fin n → Gate, if realizesRows prior word gates then 1 else 0 := by
  classical
  exact (Finset.sum_boole (R := ℝ) (realizesRows prior word) (Finset.univ : Finset (Fin n → Gate))).symm

private theorem count_succ (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) :
    (nativeWordCount prior word (n+1) : ℝ) =
      ∑ g ∈ Finset.univ.filter (fun g : Gate => prior ((beatPerm g).symm 0) = word 0),
        (nativeWordCount ((beatPerm g).symm.trans prior) (fun k => word (k+1)) n : ℝ) := by
  classical
  rw [count_eq_sum, ← (Fin.consEquiv (fun _ : Fin (n+1) => Gate)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ tail : Fin n → Gate, if realizesRows prior word (Fin.cons g tail) then (1:ℝ) else 0) = _
  by_cases h : prior ((beatPerm g).symm 0) = word 0
  · simp only [matches_cons, h, true_and, ite_true, count_eq_sum]
  · simp only [matches_cons, h, false_and, ite_false, Finset.sum_const_zero]

/-- Divide the count of actual words by the size of the native address space. -/
theorem nativeWordCount_eq_rowLaw (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) :
    (nativeWordCount prior word n : ℝ) / (64 : ℝ)^n =
      (rowLaw (prior 0)).real {rows | ∀ k : Fin n, rows k = word k} := by
  rw [← prefixMass_eq_rowLaw]
  induction n generalizing prior word with
  | zero =>
    have empty (gs : Fin 0 → Gate) : realizesRows prior word gs := fun k => Fin.elim0 k
    simp [nativeWordCount, empty, prefixMass]
  | succ n ih =>
    rw [count_succ, pow_succ, ← div_div, Finset.sum_div, prefixMass]
    simp_rw [ih]

/-- A stay permits 32 address choices and a change permits 16 at each observed step. -/
theorem nativeWordCount_eq_product (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) :
    nativeWordCount prior word n =
      ∏ k ∈ Finset.range n, if rowBefore (prior 0) word k = word k then 32 else 16 := by
  have h := nativeWordCount_eq_rowLaw prior word n
  rw [rowLaw_prefix, div_eq_iff (by positivity : (64 : ℝ)^n ≠ 0)] at h
  have hprod : (∏ k ∈ Finset.range n, rowWeight (rowBefore (prior 0) word k) (word k)) *
      (64 : ℝ)^n =
      ∏ k ∈ Finset.range n, ((if rowBefore (prior 0) word k = word k then 32 else 16 : ℕ) : ℝ) := by
    rw [show (64 : ℝ)^n = ∏ _k ∈ Finset.range n, (64 : ℝ) by simp,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : rowBefore (prior 0) word k = word k <;> norm_num [rowWeight, hk]
  rw [hprod] at h
  exact_mod_cast h

end

end D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
