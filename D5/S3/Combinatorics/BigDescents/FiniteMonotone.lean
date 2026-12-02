/- GID: D5/S3/Combinatorics/BigDescents/FiniteMonotone
   generality: G
   mirror-B: none(waiver:covered-by-big-descent-distribution-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite distribution when both monotone triples are forbidden. -/

import D5.S3.Combinatorics.BigDescents.IncBlocksBigDescents
import Mathlib.Data.List.Permutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

open D5.S3.Combinatorics.Nonnesting.NonnestingDefs

private def rankValues (a b c : ℕ) (i : ℕ) : ℕ :=
  if i = 1 then a else if i = 2 then b else c

/-- Bounded occurrence test on the six classical patterns of size three. -/
private theorem finite_occurs_iff (σ w : List ℕ) (hσ : letters σ = 3)
    (hmem : ∀ i ∈ σ, 1 ≤ i ∧ i ≤ 3) :
    Occurs σ w ↔ ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w,
      a < b ∧ b < c ∧ (σ.map (rankValues a b c)).Sublist w := by
  constructor
  · rintro ⟨x, hx, hm, hs, _⟩
    rw [hσ] at hx hm
    refine ⟨x 1, hm 1 (by decide) (by decide), x 2, hm 2 (by decide) (by decide),
      x 3, hm 3 (by decide) (by decide), hx 1 (by decide) (by decide),
      hx 2 (by decide) (by decide), ?_⟩
    have heq : σ.map (rankValues (x 1) (x 2) (x 3)) = σ.map x := by
      apply List.map_congr_left
      intro i hi
      have := hmem i hi
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    rwa [heq]
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hs⟩
    refine ⟨rankValues a b c, ?_, ?_, hs, by simp⟩
    · intro i hi hlt
      rw [hσ] at hlt
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · exact hab
      · exact hbc
    · intro i hi hle
      rw [hσ] at hle
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc

private theorem increasing_occurs {a b c : ℕ} {w : List ℕ}
    (hab : a < b) (hbc : b < c) (hs : [a,b,c].Sublist w) : Occurs [1,2,3] w := by
  apply (finite_occurs_iff _ _ (by decide) (by decide)).2
  exact ⟨a, hs.subset (by simp), b, hs.subset (by simp), c, hs.subset (by simp),
    hab, hbc, hs⟩

private theorem decreasing_occurs {a b c : ℕ} {w : List ℕ}
    (hab : b < a) (hbc : c < b) (hs : [a,b,c].Sublist w) : Occurs [3,2,1] w := by
  apply (finite_occurs_iff _ _ (by decide) (by decide)).2
  exact ⟨c, hs.subset (by simp), b, hs.subset (by simp), a, hs.subset (by simp),
    hbc, hab, hs⟩

/-- Every five distinct values contain a monotone triple in their original order. -/
private theorem five_monotone (a b c d e : ℕ) (hn : [a,b,c,d,e].Nodup) :
    Occurs [1,2,3] [a,b,c,d,e] ∨ Occurs [3,2,1] [a,b,c,d,e] := by
  by_contra h
  push Not at h
  obtain ⟨hi, hd⟩ := h
  have htriple (x y z : ℕ) (hs : [x,y,z].Sublist [a,b,c,d,e]) :
      ¬ (x < y ∧ y < z) ∧ ¬ (z < y ∧ y < x) := by
    exact ⟨fun h => hi (increasing_occurs h.1 h.2 hs),
      fun h => hd (decreasing_occurs h.2 h.1 hs)⟩
  have habc := htriple a b c (by simp)
  have habd := htriple a b d (by simp)
  have habe := htriple a b e (by simp)
  have hacd := htriple a c d (by simp)
  have hace := htriple a c e (by simp)
  have hade := htriple a d e (by simp)
  have hbcd := htriple b c d (by simp)
  have hbce := htriple b c e (by simp)
  have hbde := htriple b d e (by simp)
  have hcde := htriple c d e (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hn
  omega

private theorem occurs_of_sublist_finite {σ v w : List ℕ}
    (hs : v.Sublist w) (ho : Occurs σ v) : Occurs σ w := by
  obtain ⟨f, hlt, hm, hsub, _⟩ := ho
  exact ⟨f, hlt, fun i hi hj => hs.subset (hm i hi hj), hsub.trans hs, by simp⟩

private theorem monotone_length_le_four (w : List ℕ) (hn : w.Nodup)
    (hi : ¬ Occurs [1,2,3] w) (hd : ¬ Occurs [3,2,1] w) : w.length ≤ 4 := by
  by_contra h
  have hlen : (w.take 5).length = 5 := List.length_take_of_le (by omega)
  have hs := List.take_sublist 5 w
  have hh := hs.nodup hn
  generalize w.take 5 = v at hlen hs hh
  rcases v with _ | ⟨a, v⟩
  · simp at hlen
  rcases v with _ | ⟨b, v⟩
  · simp at hlen
  rcases v with _ | ⟨c, v⟩
  · simp at hlen
  rcases v with _ | ⟨d, v⟩
  · simp at hlen
  rcases v with _ | ⟨e, v⟩
  · simp at hlen
  have hv : v = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hlen
    omega
  subst v
  rcases five_monotone a b c d e hh with h | h
  · exact hi (occurs_of_sublist_finite hs h)
  · exact hd (occurs_of_sublist_finite hs h)

/-- The six length-three permutations. -/
def finitePatterns : List (List ℕ) :=
  [[1,2,3], [1,3,2], [2,1,3], [2,3,1], [3,1,2], [3,2,1]]

/-- Membership in the explicit pattern list is exactly permutation of [1,2,3]. -/
theorem finitePatterns_iff (σ : List ℕ) :
    σ ∈ finitePatterns ↔ σ.Perm (List.range' 1 3) := by
  have hperm : finitePatterns.Perm (List.range' 1 3).permutations' := by decide
  exact hperm.mem_iff.trans List.mem_permutations'

private def boundedOccurs (σ w : List ℕ) : Prop :=
  ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w,
    a < b ∧ b < c ∧ (σ.map (rankValues a b c)).Sublist w

private instance (σ w : List ℕ) : Decidable (boundedOccurs σ w) := by
  unfold boundedOccurs
  infer_instance

private theorem boundedOccurs_iff (σ w : List ℕ) (hσ : σ ∈ finitePatterns) :
    boundedOccurs σ w ↔ Occurs σ w := by
  have h1 : ∀ s ∈ finitePatterns, letters s = 3 := by decide
  have h2 : ∀ s ∈ finitePatterns, ∀ i ∈ s, 1 ≤ i ∧ i ≤ 3 := by decide
  exact (finite_occurs_iff σ w (h1 σ hσ) (h2 σ hσ)).symm

/-- The complete explicit list of permutations avoiding both monotone patterns. -/
private def monotoneWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | 2 => [[1,2], [2,1]]
  | 3 => [[1,3,2], [2,1,3], [2,3,1], [3,1,2]]
  | 4 => [[2,1,4,3], [2,4,1,3], [3,1,4,2], [3,4,1,2]]
  | _ => []

private def smallMonotone (n : ℕ) : List (List ℕ) :=
  (List.range' 1 n).permutations'.filter fun w =>
    decide (¬ boundedOccurs [1,2,3] w ∧ ¬ boundedOccurs [3,2,1] w)

private theorem smallMonotone_check (n : ℕ) (hn : n ≤ 4) :
    ∀ w, w ∈ smallMonotone n ↔ w ∈ monotoneWords n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro w
    have hperm : (smallMonotone 0).Perm (monotoneWords 0) := by decide
    exact hperm.mem_iff
  · intro w
    have hperm : (smallMonotone 1).Perm (monotoneWords 1) := by decide
    exact hperm.mem_iff
  · intro w
    have hperm : (smallMonotone 2).Perm (monotoneWords 2) := by decide
    exact hperm.mem_iff
  · intro w
    have hperm : (smallMonotone 3).Perm (monotoneWords 3) := by decide
    exact hperm.mem_iff
  · intro w
    have hperm : (smallMonotone 4).Perm (monotoneWords 4) := by decide
    exact hperm.mem_iff

private theorem monotoneWords_iff (n : ℕ) (w : List ℕ) :
    w ∈ monotoneWords n ↔ w.Perm (List.range' 1 n) ∧
      ¬ Occurs [1,2,3] w ∧ ¬ Occurs [3,2,1] w := by
  by_cases hn : n ≤ 4
  · rw [← smallMonotone_check n hn w]
    simp only [smallMonotone, List.mem_filter, List.mem_permutations', decide_eq_true_eq,
      boundedOccurs_iff _ _ (by decide : [1,2,3] ∈ finitePatterns),
      boundedOccurs_iff _ _ (by decide : [3,2,1] ∈ finitePatterns)]
  · have he : monotoneWords n = [] := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      rfl
    rw [he]
    constructor
    · simp
    · rintro ⟨hp, hi, hd⟩
      have h := monotone_length_le_four w (hp.nodup_iff.mpr List.nodup_range') hi hd
      have hlen := hp.length_eq
      simp at hlen
      omega

/-- Explicit patterns in each word of the monotone-avoiding class of lengths at most four. -/
private def patternRow (w : List ℕ) : List (List ℕ) :=
  match w with
  | [1,3,2] => [[1,3,2]]
  | [2,1,3] => [[2,1,3]]
  | [2,3,1] => [[2,3,1]]
  | [3,1,2] => [[3,1,2]]
  | [2,1,4,3] => [[1,3,2], [2,1,3]]
  | [2,4,1,3] => [[1,3,2], [2,1,3], [2,3,1], [3,1,2]]
  | [3,1,4,2] => [[1,3,2], [2,1,3], [2,3,1], [3,1,2]]
  | [3,4,1,2] => [[2,3,1], [3,1,2]]
  | _ => []

private def allMonotoneWords : List (List ℕ) :=
  monotoneWords 0 ++ monotoneWords 1 ++ monotoneWords 2 ++
  monotoneWords 3 ++ monotoneWords 4

private theorem patternRow_correct (w : List ℕ) (hw : w ∈ allMonotoneWords)
    (σ : List ℕ) (hσ : σ ∈ finitePatterns) :
    Occurs σ w ↔ σ ∈ patternRow w := by
  have h : ∀ v ∈ allMonotoneWords, ∀ s ∈ finitePatterns,
      boundedOccurs s v ↔ s ∈ patternRow v := by decide
  exact (boundedOccurs_iff σ w hσ).symm.trans (h w hw σ hσ)

private theorem patternRow_avoid (P : Set (List ℕ))
    (hP : ∀ σ ∈ P, σ ∈ finitePatterns) (w : List ℕ) (hw : w ∈ allMonotoneWords) :
    (∀ σ ∈ P, ¬ Occurs σ w) ↔ ∀ σ ∈ patternRow w, σ ∉ P := by
  constructor
  · intro h σ hs hp
    exact h σ hp ((patternRow_correct w hw σ (hP σ hp)).mpr hs)
  · intro h σ hp ho
    exact h σ ((patternRow_correct w hw σ (hP σ hp)).mp ho) hp

/-- The source frequency for case F uses the adjacent-pair big-descent count. -/
private noncomputable def caseFFrequency (P : Set (List ℕ)) (n k : ℕ) : ℕ :=
  {w : List ℕ | w.Perm (List.range' 1 n) ∧
    (∀ σ ∈ P, ¬ Occurs σ w) ∧ bigDescents w = k}.ncard

private theorem ncard_list_pred (xs : List (List ℕ)) (hn : xs.Nodup)
    (R : List ℕ → Prop) [DecidablePred R] :
    {w | w ∈ xs ∧ R w}.ncard = xs.countP (fun w => decide (R w)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have htail := (List.nodup_cons.mp hn).2
    have hf : {w | w ∈ xs ∧ R w}.Finite := by
      exact (Set.toFinite (↑xs.toFinset : Set (List ℕ))).subset (by simp; aesop)
    by_cases hx : R x
    · have he : {w | w ∈ x :: xs ∧ R w} = insert x {w | w ∈ xs ∧ R w} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_cons]
        aesop
      rw [he, Set.ncard_insert_of_notMem (by
        exact fun h => (List.nodup_cons.mp hn).1 h.1) hf, ih htail]
      simp [hx]
    · have he : {w | w ∈ x :: xs ∧ R w} = {w | w ∈ xs ∧ R w} := by
        ext w
        simp only [Set.mem_ofPred_eq, List.mem_cons]
        aesop
      rw [he, ih htail]
      simp [hx]

private theorem monotoneWords_nodup (n : ℕ) : (monotoneWords n).Nodup := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        cases n with
        | zero => decide
        | succ n =>
          cases n with
          | zero => decide
          | succ n => simp [monotoneWords]

private theorem monotoneWords_subset (n : ℕ) : ∀ w ∈ monotoneWords n, w ∈ allMonotoneWords := by
  intro w hw
  by_cases hn : n ≤ 4
  · have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp only [allMonotoneWords, List.mem_append] <;> tauto
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp [monotoneWords] at hw

private theorem caseF_count (P : Set (List ℕ)) [DecidablePred (· ∈ P)]
    (hP : ∀ σ ∈ P, σ ∈ finitePatterns) (hi : [1,2,3] ∈ P) (hd : [3,2,1] ∈ P)
    (n k : ℕ) :
    caseFFrequency P n k =
      (monotoneWords n).countP (fun w =>
        decide ((∀ σ ∈ patternRow w, σ ∉ P) ∧ bigDescents w = k)) := by
  unfold caseFFrequency
  rw [← ncard_list_pred _ (monotoneWords_nodup n)]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, havoid, hk⟩
    have hw := (monotoneWords_iff n w).mpr ⟨hp, havoid _ hi, havoid _ hd⟩
    exact ⟨hw, (patternRow_avoid P hP w (monotoneWords_subset n w hw)).mp havoid, hk⟩
  · rintro ⟨hw, havoid, hk⟩
    exact ⟨((monotoneWords_iff n w).mp hw).1,
      (patternRow_avoid P hP w (monotoneWords_subset n w hw)).mpr havoid, hk⟩

/-- Closed frequencies for case F. The formula uses only the four mixed-pattern bits. -/
def caseFDistribution (P : Set (List ℕ)) [DecidablePred (· ∈ P)] (n k : ℕ) : ℕ :=
  match n with
  | 0 | 1 => if 0 = k then 1 else 0
  | 2 => if 0 = k then 2 else 0
  | 3 =>
    (if [1,3,2] ∉ P ∧ 0 = k then 1 else 0) +
    (if [2,1,3] ∉ P ∧ 0 = k then 1 else 0) +
    (if [2,3,1] ∉ P ∧ 1 = k then 1 else 0) +
    (if [3,1,2] ∉ P ∧ 1 = k then 1 else 0)
  | 4 =>
    (if ([1,3,2] ∉ P ∧ [2,1,3] ∉ P) ∧ 0 = k then 1 else 0) +
    (if ([2,3,1] ∉ P ∧ [3,1,2] ∉ P) ∧ 1 = k then 1 else 0)
  | _ => 0

/-- Case F for every size and every big-descent number, including the empty word. -/
private theorem caseF_frequency_eq (P : Set (List ℕ)) [DecidablePred (· ∈ P)]
    (hP : ∀ σ ∈ P, σ ∈ finitePatterns) (hi : [1,2,3] ∈ P) (hd : [3,2,1] ∈ P)
    (hMix : ∃ σ ∈ P, σ ∈ ([[1,3,2], [2,1,3], [2,3,1], [3,1,2]] : List (List ℕ)))
    (n k : ℕ) :
    caseFFrequency P n k = caseFDistribution P n k := by
  rw [caseF_count P hP hi hd n k]
  have hm : ¬ ([1,3,2] ∉ P ∧ [2,1,3] ∉ P ∧ [2,3,1] ∉ P ∧ [3,1,2] ∉ P) := by
    rintro ⟨h1,h2,h3,h4⟩
    obtain ⟨σ, hσ, hmem⟩ := hMix
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> contradiction
  have he : n ≤ 4 ∨ 5 ≤ n := by omega
  rcases he with hn | hn
  · have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl
    · simp only [monotoneWords, List.countP_cons, List.countP_nil]
      simp [patternRow, bigDescents, caseFDistribution, List.consecutivePairs]
    · simp only [monotoneWords, List.countP_cons, List.countP_nil]
      simp [patternRow, bigDescents, caseFDistribution, List.consecutivePairs]
    · simp only [monotoneWords, List.countP_cons, List.countP_nil]
      simp [patternRow, bigDescents, caseFDistribution, List.consecutivePairs]
      by_cases h : 0 = k <;> simp [h]
    · simp only [monotoneWords, List.countP_cons, List.countP_nil]
      simp [patternRow, bigDescents, caseFDistribution, List.consecutivePairs]
      omega
    · simp only [monotoneWords, List.countP_cons, List.countP_nil]
      simp [patternRow, bigDescents, caseFDistribution, List.consecutivePairs, hm, and_assoc]
      exact Nat.add_comm _ _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rfl

/-- Source domain: both monotone patterns belong to a basis of at least three distinct patterns. -/
private theorem caseF_frequency_of_card (P : Set (List ℕ)) [DecidablePred (· ∈ P)]
    (hP : ∀ σ ∈ P, σ ∈ finitePatterns) (hi : [1,2,3] ∈ P) (hd : [3,2,1] ∈ P)
    (hcard : 3 ≤ P.ncard) (n k : ℕ) :
    {w : List ℕ | w.Perm (List.range' 1 n) ∧
      (∀ σ ∈ P, ¬ Occurs σ w) ∧
      w.consecutivePairs.countP (fun p => decide (p.2 + 1 < p.1)) = k}.ncard =
        caseFDistribution P n k := by
  have hMix : ∃ σ ∈ P, σ ∈ ([[1,3,2], [2,1,3], [2,3,1], [3,1,2]] : List (List ℕ)) := by
    by_contra h
    have hsub : P ⊆ ({[1,2,3], [3,2,1]} : Set (List ℕ)) := by
      intro σ hσ
      have hs := hP σ hσ
      simp only [finitePatterns, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact (h ⟨_, hσ, by simp⟩).elim
      · exact (h ⟨_, hσ, by simp⟩).elim
      · exact (h ⟨_, hσ, by simp⟩).elim
      · exact (h ⟨_, hσ, by simp⟩).elim
      · simp
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_pair (by decide : ([1,2,3] : List ℕ) ≠ [3,2,1])] at hle
    omega
  exact caseF_frequency_eq P hP hi hd hMix n k

/-- Case F stated wholly in terms of permutations, avoidance, and source frequencies. -/
theorem caseF_distribution (P : Set (List ℕ)) [DecidablePred (· ∈ P)]
    (hP : ∀ σ ∈ P, σ.Perm (List.range' 1 3))
    (hi : [1,2,3] ∈ P) (hd : [3,2,1] ∈ P) (hcard : 3 ≤ P.ncard) (n k : ℕ) :
    {w : List ℕ | w.Perm (List.range' 1 n) ∧
      (∀ σ ∈ P, ¬ Occurs σ w) ∧
      w.consecutivePairs.countP (fun p => decide (p.2 + 1 < p.1)) = k}.ncard =
        caseFDistribution P n k :=
  caseF_frequency_of_card P (fun σ h => (finitePatterns_iff σ).mpr (hP σ h))
    hi hd hcard n k

end D5.S3.Combinatorics.BigDescents
