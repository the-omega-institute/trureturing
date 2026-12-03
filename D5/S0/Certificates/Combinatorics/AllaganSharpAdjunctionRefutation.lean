/- GID: D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.claim; result=D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.result; claim=D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.claim
   digest: A seven-colour family has adjunction ratio 5/8 at s = d = 3, refuting the proposed exponential bound. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Refutation of Conjecture 8.3 in Allagan et al., arXiv:2612.00371v1. -/

namespace Trureturing.OpenProblems.AllaganSharpAdjunction

set_option maxRecDepth 2048
set_option maxHeartbeats 150000

open scoped BigOperators

private def Hits {n : ℕ} (A : List (Finset (Fin n))) (T : Finset (Fin n)) : Prop :=
  ∀ L ∈ A, (T ∩ L).Nonempty

private instance {n : ℕ} (A : List (Finset (Fin n))) (T : Finset (Fin n)) :
    Decidable (Hits A T) := by
  unfold Hits
  infer_instance

private def MinimalHits {n : ℕ} (A : List (Finset (Fin n))) (T : Finset (Fin n)) : Prop :=
  Hits A T ∧ ∀ x ∈ T, ¬ Hits A (T.erase x)

private instance {n : ℕ} (A : List (Finset (Fin n))) (T : Finset (Fin n)) :
    Decidable (MinimalHits A T) := by
  unfold MinimalHits
  infer_instance

private def minimalHittingSets {n : ℕ} (A : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (MinimalHits A)

private theorem mem_minimalHittingSets {n : ℕ} (A : List (Finset (Fin n))) (T : Finset (Fin n)) :
    T ∈ minimalHittingSets A ↔ Hits A T ∧ ∀ Q ⊆ T, Hits A Q → Q = T := by
  simp only [minimalHittingSets, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, MinimalHits]
  constructor
  · rintro ⟨hit, minimal⟩
    refine ⟨hit, ?_⟩
    intro Q hQT hQ
    by_contra hne
    obtain ⟨x, hx, hsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp
      (ssubset_iff_subset_ne.mpr ⟨hQT, hne⟩)
    refine minimal x hx ?_
    intro L hL
    obtain ⟨y, hy⟩ := hQ L hL
    exact ⟨y, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hy).1,
      (Finset.mem_inter.mp hy).2⟩⟩
  · rintro ⟨hit, minimal⟩
    refine ⟨hit, ?_⟩
    intro x hx h
    exact (Finset.erase_ssubset hx).ne (minimal _ (Finset.erase_subset x T) h)

/-- The real weight from §1, with the same normalizing size before and after adjunction. -/
noncomputable def weight {n : ℕ} (s : ℕ) (A : List (Finset (Fin n))) : ℝ :=
  letI := Classical.propDecidable
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
      (fun T => Hits A T ∧ ∀ Q ⊆ T, Hits A Q → Q = T), ((s : ℝ) ^ T.card)⁻¹

private def ratWeight {n : ℕ} (s : ℕ) (A : List (Finset (Fin n))) : ℚ :=
  ∑ T ∈ minimalHittingSets A, ((s : ℚ) ^ T.card)⁻¹

private theorem ratWeight_cast {n : ℕ} (s : ℕ) (A : List (Finset (Fin n))) :
    (ratWeight s A : ℝ) = weight s A := by
  let _ := Classical.propDecidable
  have hSets : minimalHittingSets A =
      (Finset.univ : Finset (Fin n)).powerset.filter
        (fun T => Hits A T ∧ ∀ Q ⊆ T, Hits A Q → Q = T) := by
    ext T
    simp [mem_minimalHittingSets]
  simp [weight, ratWeight, Rat.cast_sum, Rat.cast_pow, hSets]

private def old : List (Finset (Fin 7)) :=
  [{0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {3, 4, 5},
    {2, 3, 6}, {1, 4, 6}, {3, 4, 6}, {0, 5, 6}]

private def joined : Finset (Fin 7) := {0, 1, 2}

private def expectedOld : Finset (Finset (Fin 7)) :=
      {{0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5},
        {3, 4, 5}, {3, 4, 6}, {3, 5, 6}, {4, 5, 6}, {0, 1, 2, 3}, {0, 1, 2, 4}}

private def expectedAdjoined : Finset (Finset (Fin 7)) :=
      {{0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5},
        {0, 1, 2, 3}, {0, 1, 2, 4}}

private def subsets (colors : List (Fin 7)) : List (Finset (Fin 7)) :=
  match colors with
  | [] => [∅]
  | x :: xs =>
    let smaller := subsets xs
    smaller ++ smaller.map (insert x)

private theorem mem_subsets {colors : List (Fin 7)} {T : Finset (Fin 7)}
    (h : ∀ x ∈ T, x ∈ colors) : T ∈ subsets colors := by
  induction colors generalizing T with
  | nil =>
    have hEmpty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact List.not_mem_nil (h x hx)
    simp [hEmpty, subsets]
  | cons a xs ih =>
    simp only [subsets, List.mem_append, List.mem_map]
    by_cases ha : a ∈ T
    · right
      refine ⟨T.erase a, ih ?_, Finset.insert_erase ha⟩
      intro x hx
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (h x hm)).resolve_left hne
    · left
      apply ih
      intro x hx
      exact (List.mem_cons.mp (h x hx)).resolve_left (fun e => ha (e ▸ hx))

private def verifies (A : List (Finset (Fin 7))) (expected : Finset (Finset (Fin 7)))
    (T : Finset (Fin 7)) : Bool :=
  decide (MinimalHits A T) == decide (T ∈ expected)

-- Each kernel computation checks the eight ways to add colours 4, 5 and 6.
private def checkGroup (A : List (Finset (Fin 7))) (expected : Finset (Finset (Fin 7)))
    (base : Finset (Fin 7)) : Bool :=
  (subsets [4, 5, 6]).all fun rest => verifies A expected (base ∪ rest)

private theorem checkedGroups_eq {A : List (Finset (Fin 7))}
    {expected : Finset (Finset (Fin 7))}
    (h : ∀ base ∈ subsets [0, 1, 2, 3], checkGroup A expected base = true) :
    minimalHittingSets A = expected := by
  ext T
  let left := T ∩ ({0, 1, 2, 3} : Finset (Fin 7))
  let right := T ∩ ({4, 5, 6} : Finset (Fin 7))
  have left_mem : left ∈ subsets [0, 1, 2, 3] := by
    apply mem_subsets
    intro x hx
    simpa using (Finset.mem_inter.mp hx).2
  have right_mem : right ∈ subsets [4, 5, 6] := by
    apply mem_subsets
    intro x hx
    simpa using (Finset.mem_inter.mp hx).2
  have all_colors : ({0, 1, 2, 3} : Finset (Fin 7)) ∪ {4, 5, 6} = Finset.univ := by
    decide +kernel
  have union_eq : left ∪ right = T := by
    simp [left, right, ← Finset.inter_union_distrib_left, all_colors]
  have checked := List.all_eq_true.mp (h left left_mem) right right_mem
  rw [union_eq] at checked
  simpa [verifies, minimalHittingSets] using checked

private theorem old_sets : minimalHittingSets old = expectedOld := by
  apply checkedGroups_eq
  simp only [subsets, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem adjoined_sets : minimalHittingSets (old ++ [joined]) = expectedAdjoined := by
  apply checkedGroups_eq
  simp only [subsets, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem old_weight : weight 3 old = 32 / 81 := by
  have h : ratWeight 3 old = 32 / 81 := by
    rw [ratWeight, old_sets]
    decide +kernel
  rw [← ratWeight_cast, h]
  norm_num

private theorem adjoined_weight : weight 3 (old ++ [joined]) = 20 / 81 := by
  have h : ratWeight 3 (old ++ [joined]) = 20 / 81 := by
    rw [ratWeight, adjoined_sets]
    decide +kernel
  rw [← ratWeight_cast, h]
  norm_num

/-- Sharp adjunction for finite indexed families, with the palette relabelled by `Fin n`. -/
def claim : Prop :=
  ∀ (n s d : ℕ) (A : List (Finset (Fin n))) (D : Finset (Fin n)),
    1 ≤ s → d ≤ s → (∀ L ∈ A, L.card = s) → D.card = d →
    (1 - Real.exp (-((d : ℝ) / s))) * weight s A ≤ weight s (A ++ [D])

/-- The seven-colour instance violates the sharp adjunction bound. -/
theorem result : ¬ claim := by
  intro h
  have hOld : ∀ L ∈ old, L.card = 3 := by decide
  have hJoined : joined.card = 3 := by decide
  have hClaim := h 7 3 3 old joined (by decide) (by decide) hOld hJoined
  have hInv : Real.exp (-1) < (3 / 8 : ℝ) :=
    lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  rw [old_weight, adjoined_weight] at hClaim
  norm_num at hClaim
  linarith

end Trureturing.OpenProblems.AllaganSharpAdjunction
