/- GID: D5/S1/Words/Complexity/SturmianFactorLanguage
   generality: G
   mirror-B: D5/B/S1/Words/Complexity/SturmianFactorLanguage
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Sturmian factor complexity and frequency determine the characteristic language. -/

import D5.S1.Words.Complexity.SturmianBalance
import D5.S1.Words.Mechanical.MechanicalDensity
import D5.S1.Words.Mechanical.MechanicalFactorComplexity
import OmegaBuild.Commands

/-!
# Characteristic factor language from Sturmian complexity

Ambrož and Pelantová, arXiv:1808.08879v1, Section 2, use factor complexity
and true-letter frequency to describe the language at a fixed slope.
Here the two words' joint collection of factors is balanced, because every
window count is at distance strictly less than one from its length times
the common slope. Two distinct right-special factors of the same length
would produce an unbalanced pair around their longest common suffix.
-/

compile_only_with_mathlib

namespace D5.S1.Words.Complexity

open Filter D5.S1.Words.Mechanical
open scoped BigOperators

private theorem factor_discrepancy {u : ℕ → Bool} {α : ℝ}
    (hα : Irrational α)
    (hf : Tendsto (fun n : ℕ => (factorTrueCount u 0 n : ℝ) / (n : ℝ)) atTop (nhds α))
    (hbal : ∀ i j n, |factorTrueCount u i n - factorTrueCount u j n| ≤ 1)
    (i n : ℕ) :
    |(factorTrueCount u i n : ℝ) - n * α| < 1 := by
  cases n with
  | zero => simp [factorTrueCount]
  | succ n =>
    let N := n + 1
    let c := factorTrueCount u i N
    have hblock (m : ℕ) : (m : ℤ) * (c - 1) ≤ factorTrueCount u 0 (m * N) ∧
        factorTrueCount u 0 (m * N) ≤ (m : ℤ) * (c + 1) := by
      induction m with
      | zero => simp [factorTrueCount]
      | succ m ih =>
        have h := abs_le.mp (hbal (m * N) i N)
        have hsplit : factorTrueCount u 0 (m * N + N) =
            factorTrueCount u 0 (m * N) + factorTrueCount u (m * N) N := by
          simp only [factorTrueCount, Finset.sum_range_add, Nat.zero_add]
        rw [Nat.succ_mul, hsplit, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
        change -1 ≤ factorTrueCount u (m * N) N - c ∧
          factorTrueCount u (m * N) N - c ≤ 1 at h
        omega
    have hN : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    have hmn : Tendsto (fun m : ℕ => m * N) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop b] with m hm
      exact hm.trans (Nat.le_mul_of_pos_right m (Nat.succ_pos n))
    have ht : Tendsto
        (fun m : ℕ => (factorTrueCount u 0 (m * N) : ℝ) / (((m * N : ℕ) : ℝ))) atTop (nhds α) :=
      hf.comp hmn
    have hlow : ((c : ℝ) - 1) / (N : ℝ) ≤ α := by
      apply ge_of_tendsto ht
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h := (hblock m).1
      have hr : (m : ℝ) * ((c : ℝ)-1) ≤ factorTrueCount u 0 (m*N) := by exact_mod_cast h
      rw [Nat.cast_mul]
      apply (le_div_iff₀ (mul_pos hm' hN)).2
      calc
        ((c : ℝ)-1) / (N : ℝ) * ((m : ℝ) * (N : ℝ)) = (m : ℝ) * ((c : ℝ)-1) := by
          field_simp
        _ ≤ _ := hr
    have hhigh : α ≤ ((c : ℝ)+1) / (N : ℝ) := by
      apply le_of_tendsto ht
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h := (hblock m).2
      have hr : (factorTrueCount u 0 (m*N) : ℝ) ≤ (m : ℝ) * ((c : ℝ)+1) := by exact_mod_cast h
      rw [Nat.cast_mul]
      apply (div_le_iff₀ (mul_pos hm' hN)).2
      calc
        (factorTrueCount u 0 (m*N) : ℝ) ≤ (m : ℝ) * ((c : ℝ)+1) := hr
        _ = ((c : ℝ)+1) / (N : ℝ) * ((m : ℝ) * (N : ℝ)) := by field_simp
    have hl := (div_le_iff₀ hN).1 hlow
    have hh := (le_div_iff₀ hN).1 hhigh
    have hirr : Irrational ((N : ℝ) * α) := hα.natCast_mul (by dsimp [N]; omega)
    have hn₁ : (N : ℝ) * α ≠ ((c-1 : ℤ) : ℝ) := hirr.ne_int _
    have hn₂ : (N : ℝ) * α ≠ ((c+1 : ℤ) : ℝ) := hirr.ne_int _
    rw [mul_comm] at hl hh
    push_cast at hn₁ hn₂
    change |(c : ℝ) - (N : ℝ) * α| < 1
    exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hh hn₂],
      by linarith [lt_of_le_of_ne hl hn₁.symm]⟩

private theorem joint_right_special {u u' v v' : ℕ → Bool} {α : ℝ}
    (hu : ∀ i n, |(factorTrueCount u i n : ℝ) - n * α| < 1)
    (hu' : ∀ i n, |(factorTrueCount u' i n : ℝ) - n * α| < 1)
    (hv : ∀ i n, |(factorTrueCount v i n : ℝ) - n * α| < 1)
    (hv' : ∀ i n, |(factorTrueCount v' i n : ℝ) - n * α| < 1)
    {n i j p q : ℕ} (hij : wordFactor u n i = wordFactor u' n j)
    (hpq : wordFactor v n p = wordFactor v' n q)
    (hne₁ : u (i + n) ≠ u' (j + n)) (hne₂ : v (p + n) ≠ v' (q + n)) :
    wordFactor u n i = wordFactor v n p := by
  classical
  by_contra hne
  let diffs := Finset.univ.filter fun k : Fin n => wordFactor u n i k ≠ wordFactor v n p k
  have he : diffs.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k := diffs.max' he
  have hk : u (i + k.val) ≠ v (p + k.val) := (Finset.mem_filter.mp (diffs.max'_mem he)).2
  have hafter (t : Fin n) (ht : k < t) : wordFactor u n i t = wordFactor v n p t := by
    by_contra hn
    exact (not_lt_of_ge (diffs.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))) ht
  have choose_end (w w' : ℕ → Bool) (a b : ℕ)
      (hw : ∀ i n, |(factorTrueCount w i n : ℝ) - n * α| < 1)
      (hw' : ∀ i n, |(factorTrueCount w' i n : ℝ) - n * α| < 1)
      (heq : wordFactor w n a = wordFactor w' n b) (hne : w (a + n) ≠ w' (b + n)) :
      ∃ f s, (∀ i n, |(factorTrueCount f i n : ℝ) - n * α| < 1) ∧
        wordFactor f n s = wordFactor w n a ∧ f (s + n) = w (a + k.val) := by
    by_cases hl : w (a + n) = w (a + k.val)
    · exact ⟨w, a, hw, rfl, hl⟩
    · refine ⟨w', b, hw', heq.symm, ?_⟩
      revert hl hne
      cases w (a + n) <;> cases w' (b + n) <;> cases w (a + k.val) <;> simp
  obtain ⟨f, a, hf, ha, hal⟩ := choose_end u u' i j hu hu' hij hne₁
  obtain ⟨g, b, hg, hb, hbl⟩ := choose_end v v' p q hv hv' hpq hne₂
  let r := n - 1 - k.val
  have hidx : k.val + 1 + r = n := by dsimp [r]; have := k.isLt; omega
  have hmid : factorTrueCount f (a + k.val + 1) r =
      factorTrueCount g (b + k.val + 1) r := by
    unfold factorTrueCount
    apply Finset.sum_congr rfl
    intro l hl
    have hn : k.val + 1 + l < n := by have := Finset.mem_range.mp hl; omega
    let t : Fin n := ⟨k.val + 1 + l, hn⟩
    have he := ((congrFun ha t).trans (hafter t (by change k.val < k.val + 1 + l; omega))).trans
      (congrFun hb t).symm
    change f (a + (k.val + 1 + l)) = g (b + (k.val + 1 + l)) at he
    simp only [Nat.add_assoc] at he ⊢
    rw [he]
  have count_ends (w : ℕ → Bool) (a : ℕ) :
      factorTrueCount w (a + k.val) (1 + r + 1) =
        (if w (a + k.val) then 1 else 0) + factorTrueCount w (a + k.val + 1) r +
        (if w (a + n) then 1 else 0) := by
    unfold factorTrueCount
    rw [Finset.sum_range_succ, Finset.sum_range_add]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, zero_add, ← Nat.add_assoc]
    rw [show a + k.val + 1 + r = a + n by omega]
  have hua := count_ends f a
  have hvb := count_ends g b
  have ha₀ : f (a + k.val) = u (i + k.val) := congrFun ha k
  have hb₀ : g (b + k.val) = v (p + k.val) := congrFun hb k
  rw [ha₀, hal] at hua
  rw [hb₀, hbl, ← hmid] at hvb
  have h₁ := abs_lt.mp (hf (a + k.val) (1 + r + 1))
  have h₂ := abs_lt.mp (hg (b + k.val) (1 + r + 1))
  have hreal₁ : (factorTrueCount f (a + k.val) (1 + r + 1) : ℝ) =
      (if u (i + k.val) then 1 else 0) + (factorTrueCount f (a + k.val + 1) r : ℝ) +
        (if u (i + k.val) then 1 else 0) := by
    exact_mod_cast hua
  have hreal₂ : (factorTrueCount g (b + k.val) (1 + r + 1) : ℝ) =
      (if v (p + k.val) then 1 else 0) + (factorTrueCount f (a + k.val + 1) r : ℝ) +
        (if v (p + k.val) then 1 else 0) := by
    exact_mod_cast hvb
  rw [hreal₁] at h₁
  rw [hreal₂] at h₂
  rcases h₁ with ⟨h₁, h₁'⟩
  rcases h₂ with ⟨h₂, h₂'⟩
  cases hu₀ : u (i + k.val) <;> cases hv₀ : v (p + k.val) <;>
    simp [hu₀, hv₀] at hk h₁ h₁' h₂ h₂' <;> linarith

private theorem has_right_special {v : ℕ → Bool} (n : ℕ)
    (hcard : (wordFactorSet v n).card < (wordFactorSet v (n + 1)).card) :
    ∃ p q, wordFactor v n p = wordFactor v n q ∧ v (p + n) ≠ v (q + n) := by
  classical
  let trim (w : Fin (n + 1) → Bool) (k : Fin n) := w k.castSucc
  have hsub : (wordFactorSet v (n + 1)).image trim ⊆ wordFactorSet v n := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p, rfl⟩ := mem_wordFactorSet.mp hs
    exact mem_wordFactorSet.mpr ⟨p, rfl⟩
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_image_lt
    ((Finset.card_le_card hsub).trans_lt hcard)
  obtain ⟨p, rfl⟩ := mem_wordFactorSet.mp hx
  obtain ⟨q, rfl⟩ := mem_wordFactorSet.mp hy
  refine ⟨p, q, he, fun hl => hne ?_⟩
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · exact hl
  · exact congrFun he l

private theorem wordFactorSet_eq_of_discrepancy {u v : ℕ → Bool} {α : ℝ}
    (hu : ∀ i n, |(factorTrueCount u i n : ℝ) - n * α| < 1)
    (hv : ∀ i n, |(factorTrueCount v i n : ℝ) - n * α| < 1)
    (hcu : ∀ n, (wordFactorSet u n).card = n + 1)
    (hcv : ∀ n, (wordFactorSet v n).card = n + 1) (n : ℕ) :
    wordFactorSet u n = wordFactorSet v n := by
  classical
  induction n with
  | zero =>
    ext w
    rw [mem_wordFactorSet, mem_wordFactorSet]
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    apply Finset.eq_of_subset_of_card_le _ ((hcv (n + 1)).le.trans (hcu (n + 1)).ge)
    intro w hw
    obtain ⟨i, rfl⟩ := mem_wordFactorSet.mp hw
    have hm : wordFactor u n i ∈ wordFactorSet v n := by
      rw [← ih]
      exact mem_wordFactorSet.mpr ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := mem_wordFactorSet.mp hm
    have assemble (s : ℕ) (hs : wordFactor u n i = wordFactor v n s)
        (hl : u (i + n) = v (s + n)) :
        wordFactor u (n + 1) i ∈ wordFactorSet v (n + 1) := by
      refine mem_wordFactorSet.mpr ⟨s, ?_⟩
      funext k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · exact hl
      · exact congrFun hs l
    by_cases hjl : u (i + n) = v (j + n)
    · exact assemble j hj hjl
    by_contra hmissing
    obtain ⟨p, q, hpq, hneq⟩ := has_right_special n (by rw [hcv, hcv]; omega)
    have hnep : wordFactor u n i ≠ wordFactor v n p := by
      intro he
      by_cases hl : u (i + n) = v (p + n)
      · exact hmissing (assemble p he hl)
      · have hl' : u (i + n) = v (q + n) := by
          revert hl hneq
          cases u (i + n) <;> cases v (p + n) <;> cases v (q + n) <;> simp
        exact hmissing (assemble q (he.trans hpq) hl')
    -- A split in the joint language has its two occurrences in different words.
    exact False.elim (hnep (joint_right_special hu hv hv hv hj hpq hjl hneq))

/-- The characteristic lower mechanical word has the full factor language of any
one-sided binary word with Sturmian factor complexity and the same irrational slope. -/
theorem characteristic_factor_language_of_complexity {u : ℕ → Bool} {α : ℝ}
    (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (hf : Tendsto (fun n : ℕ => (factorTrueCount u 0 n : ℝ) / (n : ℝ)) atTop (nhds α))
    (hc : ∀ n, (wordFactorSet u n).card = n + 1) (n : ℕ) :
    wordFactorSet u n = wordFactorSet (lowerMechanicalWord α α) n := by
  classical
  refine wordFactorSet_eq_of_discrepancy (α := α)
    (factor_discrepancy hα hf (balanced_of_factor_complexity hc)) ?_ hc ?_ n
  · intro i m
    have he : (factorTrueCount (lowerMechanicalWord α α) i m : ℝ) =
        (lowerMechanicalWindowTrueCount α α i m : ℝ) := by
      simp [factorTrueCount, lowerMechanicalWindowTrueCount]
    rw [he]
    exact lower_mechanical_window_true_discrepancy h0.le h1 i m
  · intro m
    let emb : (Fin m → Bool) ↪ List Bool := ⟨List.ofFn, List.ofFn_injective⟩
    have he : (wordFactorSet (lowerMechanicalWord α α) m).map emb =
        lowerMechanicalFactorSet α α m := by
      ext w
      rw [Finset.mem_map, mem_lowerMechanicalFactorSet]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, rfl⟩ := mem_wordFactorSet.mp hx
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨wordFactor (lowerMechanicalWord α α) m i, mem_wordFactorSet.mpr ⟨i, rfl⟩, rfl⟩
    rw [← Finset.card_map emb, he, lower_mechanical_factor_complexity h0.le h1 hα]

#print axioms characteristic_factor_language_of_complexity

end D5.S1.Words.Complexity
