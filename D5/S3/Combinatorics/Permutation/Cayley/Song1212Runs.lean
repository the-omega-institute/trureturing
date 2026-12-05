/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1212Runs
   mirror-E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Positive runs give the derivative product and binomial transform for 1212-avoiders. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1212Recurrence

public import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin


/-!
# Run contraction for 1212 avoidance

Mark the cuts at which the letter changes. The letter of each resulting positive
run is a primitive word, and every choice of run starts has an inverse expansion.
Removing the first position gives the derivative form of equation (25).
-/

public section

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1212

open scoped BigOperators

/-- General avoiders at fixed exact support. -/
abbrev General (n k : ℕ) :=
  {w : {f : Fin n → Fin k // Function.Surjective f} // Avoids w.val}

instance {n k : ℕ} : Finite (General n k) := inferInstanceAs (Finite {w :
  {f : Fin n → Fin k // Function.Surjective f} // Avoids w.val})

/-- The index of the run containing a position is the number of marked cuts
weakly before that position. The marked cut `i` is between `i.castSucc`
and `i.succ`. -/
def runIndex {n : ℕ} (S : Finset (Fin n)) (i : Fin (n + 1)) : Fin (S.card + 1) :=
  ⟨(S.filter fun j => j.val < i.val).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

private theorem run_mono {n : ℕ} (S : Finset (Fin n)) : Monotone (runIndex S) := by
  intro i j hij
  exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, Nat.lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hij⟩

private theorem run_zero {n : ℕ} (S : Finset (Fin n)) : (runIndex S 0).val = 0 := by
  simp [runIndex]

private theorem run_last {n : ℕ} (S : Finset (Fin n)) :
    (runIndex S (Fin.last n)).val = S.card := by
  simp [runIndex, Finset.filter_true_of_mem]

private theorem run_step {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (runIndex S i.succ).val = (runIndex S i.castSucc).val + if i ∈ S then 1 else 0 := by
  change (S.filter (fun j => j.val < i.val + 1)).card =
    (S.filter (fun j => j.val < i.val)).card + _
  by_cases hi : i ∈ S
  · have he : S.filter (fun j => j.val < i.val + 1) =
        insert i (S.filter (fun j => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      constructor
      · intro h
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h.2) with hj | hj
        · exact Or.inr ⟨h.1, hj⟩
        · exact Or.inl hj
      · rintro (h | h)
        · have hj : j = i := Fin.ext h
          subst j
          exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    rw [he, Finset.card_insert_of_notMem (by simp), ite_eq_left hi, Nat.add_comm]
  · have he : S.filter (fun j => j.val < i.val + 1) =
        S.filter (fun j => j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        by_contra! hn
        have hji : j = i := Fin.ext (by omega)
        exact hi (hji ▸ h.1)
      · exact fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    rw [he, ite_eq_right hi, Nat.add_zero]

private theorem run_reaches {n : ℕ} (S : Finset (Fin n)) (i : Fin (n + 1)) (r : ℕ)
    (hr : r ≤ (runIndex S i).val) :
    (r = 0) ∨ ∃ b : Fin n, b ∈ S ∧ (runIndex S b.succ).val = r := by
  induction i using Fin.induction with
  | zero =>
    rw [run_zero] at hr
    exact Or.inl (Nat.eq_zero_of_le_zero hr)
  | succ b ih =>
    have hstep := run_step S b
    by_cases h : r ≤ (runIndex S b.castSucc).val
    · exact ih h
    · have hmem : b ∈ S := by
        by_contra! hn
        rw [ite_eq_right hn] at hstep
        omega
      right
      rw [ite_eq_left hmem] at hstep
      exact ⟨b, hmem, by omega⟩

theorem runIndex_surj {n : ℕ} (S : Finset (Fin n)) : Function.Surjective (runIndex S) := by
  intro x
  have hx : x.val ≤ (runIndex S (Fin.last n)).val := by
    rw [run_last]
    exact Nat.le_of_lt_succ x.isLt
  rcases run_reaches S (Fin.last n) x.val hx with h | ⟨b, _, h⟩
  · exact ⟨0, Fin.ext ((run_zero S).trans h.symm)⟩
  · exact ⟨b.succ, Fin.ext h⟩

/-- The complement of these marked cuts consists exactly of the equal adjacencies. -/
def runStarts {n k : ℕ} (w : Fin (n + 1) → Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w i.castSucc ≠ w i.succ)

private theorem run_letter {n k : ℕ} (w : Fin (n + 1) → Fin k) :
    ∀ j i, i ≤ j → runIndex (runStarts w) i = runIndex (runStarts w) j → w i = w j := by
  intro j
  induction j using Fin.induction with
  | zero => exact fun i hi _ => congrArg w (Fin.le_zero_iff.mp hi)
  | succ b ih =>
    intro i hij he
    by_cases hi : i = b.succ
    · rw [hi]
    · have hv : i ≤ b.castSucc := by
        have hlt := lt_of_le_of_ne hij hi
        change i.val < b.val + 1 at hlt
        exact Nat.le_of_lt_succ hlt
      have hmid := run_mono (runStarts w) hv
      have hstep := run_step (runStarts w) b
      have he' := congrArg Fin.val he
      change (runIndex (runStarts w) i).val ≤ (runIndex (runStarts w) b.castSucc).val at hmid
      have hn : b ∉ runStarts w := by
        intro hm
        rw [ite_eq_left hm] at hstep
        omega
      have hf : runIndex (runStarts w) i = runIndex (runStarts w) b.castSucc := by
        rw [ite_eq_right hn] at hstep
        exact Fin.ext (by omega)
      exact (ih i hv hf).trans (by simpa [runStarts] using hn)

private noncomputable def contracted {n k : ℕ} (w : Fin (n + 1) → Fin k) :
    Fin ((runStarts w).card + 1) → Fin k :=
  fun a => w ((runIndex_surj (runStarts w) a).choose)

private theorem contracted_expand {n k : ℕ} (w : Fin (n + 1) → Fin k) :
    contracted w ∘ runIndex (runStarts w) = w := by
  funext i
  let f := runIndex (runStarts w)
  let j := (runIndex_surj (runStarts w) (f i)).choose
  have hj : f j = f i := (runIndex_surj (runStarts w) (f i)).choose_spec
  change w j = w i
  rcases le_total j i with h | h
  · exact run_letter w i j h hj
  · exact (run_letter w j i h hj.symm).symm

private theorem contracted_primitive {n k : ℕ} (w : Fin (n + 1) → Fin k) :
    NoFlats (contracted w) := by
  intro a b hab he
  have hsucc := (Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).1 hab
  have hb : b.val ≤ (runIndex (runStarts w) (Fin.last n)).val := by
    rw [run_last]
    exact Nat.le_of_lt_succ b.isLt
  rcases run_reaches (runStarts w) (Fin.last n) b.val hb with hz | ⟨i, hi, hv⟩
  · omega
  · have hstep := run_step (runStarts w) i
    rw [ite_eq_left hi] at hstep
    have hb' : runIndex (runStarts w) i.succ = b := Fin.ext hv
    have ha' : runIndex (runStarts w) i.castSucc = a := Fin.ext (by omega)
    have hneq := (Finset.mem_filter.mp hi).2
    apply hneq
    calc
      w i.castSucc = contracted w (runIndex (runStarts w) i.castSucc) :=
        (congrFun (contracted_expand w) _).symm
      _ = contracted w (runIndex (runStarts w) i.succ) := by rw [ha', hb', he]
      _ = w i.succ := congrFun (contracted_expand w) _

private theorem runStarts_expand {n k : ℕ} (S : Finset (Fin n))
    (v : Fin (S.card + 1) → Fin k) (hv : NoFlats v) :
    runStarts (v ∘ runIndex S) = S := by
  ext i
  simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  have hstep := run_step S i
  by_cases h : i ∈ S
  · rw [ite_eq_left h] at hstep
    exact iff_of_true (hv ((Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).2 hstep.symm)) h
  · simp only [ite_eq_right h, Nat.add_zero] at hstep
    exact iff_of_false (fun hn => hn (congrArg v (Fin.ext hstep.symm))) h

/-- On the derivative chain the ordinary positions chosen as run starts
carry the primitive derivative. The complement has the unique set structure.
The initial position belongs to the first run and is never a marked cut. -/
@[expose] def RunData (n k : ℕ) :=
  Σ S : Finset (Fin n), Augmented (S.card + 1) k

/-- Positive run expansion and contraction are inverse, including exact rank
support in both directions. -/
noncomputable def runsEquiv (n k : ℕ) : General (n + 1) k ≃ RunData n k where
  toFun w :=
    let v := contracted w.val.val
    let e := contracted_expand w.val.val
    ⟨runStarts w.val.val, ⟨⟨v, fun a => by
      obtain ⟨i, hi⟩ := w.val.prop a
      exact ⟨runIndex (runStarts w.val.val) i, (congrFun e i).trans hi⟩⟩,
      (avoids_comp_iff v _ (run_mono _) (runIndex_surj _)).1 (e.symm ▸ w.prop),
      contracted_primitive w.val.val⟩⟩
  invFun x := ⟨⟨x.2.val.val ∘ runIndex x.1, x.2.val.prop.comp (runIndex_surj x.1)⟩,
    (avoids_comp_iff _ _ (run_mono _) (runIndex_surj _)).2 x.2.prop.1⟩
  left_inv w := Subtype.ext (Subtype.ext (contracted_expand w.val.val))
  right_inv := by
    rintro ⟨S, v⟩
    let w := v.val.val ∘ runIndex S
    have hm : runStarts w = S := runStarts_expand S v.val.val v.prop.2
    apply Sigma.ext hm
    have h (T : Finset (Fin n)) (hT : T = S) (u : Augmented (T.card + 1) k)
        (he : u.val.val ∘ runIndex T = w) : HEq u v := by
      subst T
      apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      funext a
      obtain ⟨i, rfl⟩ := runIndex_surj S a
      exact congrFun he i
    exact h _ hm _ (contracted_expand w)

/-- In degree `n + 1`, choosing the `j` ordinary run starts gives the binomial
factor `choose n j` for the primitive word of degree `j + 1`. -/
theorem runs_count (n k : ℕ) :
    Nat.card (General (n + 1) k) =
      ∑ j : Fin (n + 1), n.choose j.val * Nat.card (Augmented (j.val + 1) k) := by
  classical
  let f (S : Finset (Fin n)) : Fin (n + 1) :=
    ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
  let e : RunData n k ≃
      Σ j : Fin (n + 1), Set.powersetCard (Fin n) j.val × Augmented (j.val + 1) k := {
    toFun := fun ⟨S, w⟩ => ⟨f S, ⟨S, rfl⟩, w⟩
    invFun := fun ⟨j, S, w⟩ =>
      ⟨S.val, cast (congrArg (fun t => Augmented (t + 1) k) S.prop.symm) w⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨j, ⟨S, hS⟩, w⟩
      have he : f S = j := Fin.ext hS
      subst j
      rfl }
  rw [Nat.card_congr ((runsEquiv n k).trans e), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.card_prod, Set.powersetCard.card, Nat.card_fin]


/-- The general count includes the unique empty word. -/
noncomputable def generalCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.card (General n k)

theorem general_count_zero : generalCount 0 = 1 := by
  classical
  have : Unique (General 0 0) := {
    default := ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun h => Fin.elim0 h.choose⟩
    uniq := by
      intro w
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Fin.elim0 i }
  simp [generalCount, Nat.card_eq_fintype_card]

private theorem no_large_support {m k : ℕ} (h : m < k) :
    Nat.card (Augmented m k) = 0 := by
  have : IsEmpty (Augmented m k) := ⟨fun w => by
    have hb := Fintype.card_le_of_surjective _ w.val.prop
    simp only [Fintype.card_fin] at hb
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem primitive_count_with_cap (m n : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    (∑ k ∈ Finset.range (n + 1), Nat.card (Augmented m k)) = primitiveCount m := by
  rw [primitiveCount, ite_eq_right (Nat.ne_of_gt hm)]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
  exact no_large_support (by simpa using hk)

/-- The exact binomial transform for all Cayley words. Its indexing begins
with the derivative degree, so the coefficient of degree zero uses length one. -/
theorem binomial_transform (n : ℕ) :
    generalCount (n + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * primitiveCount (j + 1) := by
  unfold generalCount
  simp_rw [runs_count n]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range (n + 1 + 1),
    n.choose j * Nat.card (Augmented (j + 1) k))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum, primitive_count_with_cap (j + 1) (n + 1) (by omega)]
  have hj' := Finset.mem_range.mp hj
  omega

end D5.S3.Combinatorics.Permutation.Cayley.Song1212
