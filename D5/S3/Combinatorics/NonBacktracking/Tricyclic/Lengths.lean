/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parallel-edge relabeling realizes the tricyclic base shift. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Nonhub

/-! An admissible length tuple can be relabeled so that every unit edge comes first
in its parallel class. The relabeling preserves the total length and the quadratic. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

/-- Length conditions for a simple subdivision of a core's loops and parallel edges. -/
def AdmissibleLengths (c : Core) (x : Edge c → ℕ) : Prop :=
  (∀ e, 1 ≤ x e) ∧ (∀ e, (ends c e).1 = (ends c e).2 → 3 ≤ x e) ∧
    (∀ e f, ends c e = ends c f → x e = 1 → x f = 1 → e = f)

private theorem earlier_parallel (c : Core) (e : Edge c) :
    (List.range e.val).any (fun j => (endpoints c)[j]? == some (ends c e)) = true ↔
      ∃ f : Edge c, f < e ∧ ends c f = ends c e := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, hj, he⟩
    have hj' := List.mem_range.mp hj
    have hf : j < (endpoints c).size := hj'.trans e.isLt
    rw [beq_iff_eq, Array.getElem?_eq_getElem hf, Option.some.injEq] at he
    exact ⟨⟨j, hf⟩, hj', he⟩
  · rintro ⟨f, hf, he⟩
    refine ⟨f.val, List.mem_range.mpr hf, ?_⟩
    rw [beq_iff_eq, Array.getElem?_eq_getElem f.isLt, Option.some.injEq]
    exact he

private theorem base_eq_one (c : Core) (e : Edge c)
    (hn : (ends c e).1 ≠ (ends c e).2)
    (hfirst : ¬ ∃ f : Edge c, f < e ∧ ends c f = ends c e) :
    base c e = 1 := by
  have h := mt (earlier_parallel c e).mp hfirst
  simp [base, hn, h]

private theorem base_eq_two (c : Core) (e : Edge c)
    (hn : (ends c e).1 ≠ (ends c e).2) (h : ∃ f : Edge c, f < e ∧ ends c f = ends c e) :
    base c e = 2 := by
  simp [base, hn, (earlier_parallel c e).mpr h]

theorem admissible_of_base_le (c : Core) (x : Edge c → ℕ) (hx : ∀ e, base c e ≤ x e) :
    AdmissibleLengths c x := by
  have hp (e : Edge c) : 1 ≤ base c e := by
    unfold base
    split
    · decide
    · split <;> decide
  refine ⟨fun e => (hp e).trans (hx e), fun e h => ?_, fun e f h he hf => ?_⟩
  · simpa [base, h] using hx e
  · have contradiction_at_later (i j : Edge c) (hlt : i < j)
        (hs : ends c i = ends c j) (hj : x j = 1) : False := by
      have hbase := hx j
      rw [hj] at hbase
      by_cases hl : (ends c j).1 = (ends c j).2
      · simp [base, hl] at hbase
      · rw [base_eq_two c j hl ⟨i, hlt, hs⟩] at hbase
        omega
    rcases lt_trichotomy e f with hlt | hEq | hgt
    · exact (contradiction_at_later e f hlt h hf).elim
    · exact hEq
    · exact (contradiction_at_later f e hgt h.symm he).elim

private theorem base_le_iff_first (c : Core) (x : Edge c → ℕ) (hx : AdmissibleLengths c x)
    (e : Edge c) :
    base c e ≤ x e ↔ (∃ f : Edge c, f < e ∧ ends c f = ends c e) → x e ≠ 1 := by
  by_cases hl : (ends c e).1 = (ends c e).2
  · have hmin := hx.2.1 e hl
    simp [base, hl, hmin, show x e ≠ 1 by omega]
  · by_cases h : ∃ f : Edge c, f < e ∧ ends c f = ends c e
    · rw [base_eq_two c e hl h]
      have hp := hx.1 e
      simp only [h, true_implies]
      omega
    · rw [base_eq_one c e hl h]
      simp [h, hx.1 e]

set_option maxRecDepth 10000 in
private theorem parallel_swap_coefficient (c : Core) (e f i j : Edge c)
    (h : ends c e = ends c f) :
    coefficient c (Equiv.swap e f i) (Equiv.swap e f j) = coefficient c i j := by
  revert e f i j
  fin_cases c <;> decide +kernel

private theorem swap_preserves_ends (c : Core) (e f : Edge c)
    (h : ends c e = ends c f) (i : Edge c) : ends c (Equiv.swap e f i) = ends c i := by
  by_cases hi : i = e
  · subst i
    simpa using h.symm
  by_cases hj : i = f
  · subst i
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem swap_value (c : Core) (e f : Edge c)
    (h : ends c e = ends c f) (x : Edge c → ℕ) :
    lengthValue c (fun i => x (Equiv.swap e f i)) = lengthValue c x := by
  let σ := Equiv.swap e f
  unfold lengthValue W
  apply congrArg (fun t : ℚ => t / 2)
  calc
    _ = ∑ i, ∑ j, coefficient c (σ i) (σ j) * (x (σ i) : ℚ) * (x (σ j) : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [parallel_swap_coefficient c e f i j h]
    _ = ∑ i, ∑ j, coefficient c (σ i) j * (x (σ i) : ℚ) * (x j : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Equiv.sum_comp σ (fun j => coefficient c (σ i) j * (x (σ i) : ℚ) * (x j : ℚ))
    _ = _ := Equiv.sum_comp σ
      (fun i => ∑ j, coefficient c i j * (x i : ℚ) * (x j : ℚ))

private theorem admissible_relabel (c : Core) (x : Edge c → ℕ)
    (hx : AdmissibleLengths c x) (σ : Equiv.Perm (Edge c))
    (hσ : ∀ e, ends c (σ e) = ends c e) :
    AdmissibleLengths c (x ∘ σ) := by
  refine ⟨fun e => hx.1 (σ e), fun e he => hx.2.1 (σ e) (by rw [hσ, he]),
    fun e f hef he hf => σ.injective (hx.2.2 (σ e) (σ f) (by rw [hσ, hσ, hef]) he hf)⟩

private def outOfOrder (c : Core) (x : Edge c → ℕ) : Finset (Edge c) :=
  Finset.univ.filter fun e => x e < base c e

theorem normalize_lengths (c : Core) (x : Edge c → ℕ) (hx : AdmissibleLengths c x) :
    ∃ σ : Equiv.Perm (Edge c), (∀ e, ends c (σ e) = ends c e) ∧
      (∀ e, base c e ≤ x (σ e)) ∧ total c (x ∘ σ) = total c x ∧
        lengthValue c (x ∘ σ) = lengthValue c x := by
  let P (x : Edge c → ℕ) := ∃ σ : Equiv.Perm (Edge c), (∀ e, ends c (σ e) = ends c e) ∧
    (∀ e, base c e ≤ x (σ e)) ∧ total c (x ∘ σ) = total c x ∧
      lengthValue c (x ∘ σ) = lengthValue c x
  change P x
  have go (n : ℕ) : ∀ x : Edge c → ℕ, AdmissibleLengths c x →
      (outOfOrder c x).card = n → P x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases hall : ∀ e, base c e ≤ x e
      · exact ⟨Equiv.refl _, fun _ => rfl, hall, rfl, rfl⟩
      push Not at hall
      obtain ⟨e, he⟩ := hall
      have he' := mt (base_le_iff_first c x hx e).mpr (not_le.mpr he)
      push Not at he'
      obtain ⟨⟨g, hg, hge⟩, he1⟩ := he'
      let cls := Finset.univ.filter fun f : Edge c => ends c f = ends c e
      have hecls : e ∈ cls := by simp [cls]
      let f := cls.min' ⟨e, hecls⟩
      have hfmin (j : Edge c) (hj : ends c j = ends c e) : f ≤ j :=
        Finset.min'_le _ _ (by simp [cls, hj])
      have hfcls : f ∈ cls := Finset.min'_mem cls ⟨e, hecls⟩
      have hfe : ends c f = ends c e := (Finset.mem_filter.mp hfcls).2
      have hflt : f < e := (hfmin g hge).trans_lt hg
      have hne : f ≠ e := hflt.ne
      have hloop : (ends c e).1 ≠ (ends c e).2 := fun h => by
        have hmin := hx.2.1 e h
        omega
      have hfirst : base c f = 1 := base_eq_one c f (by rwa [hfe]) (by
        rintro ⟨j, hj, hjf⟩
        exact (not_lt_of_ge (hfmin j (hjf.trans hfe))) hj)
      have hf1 : x f ≠ 1 := fun hf => hne (hx.2.2 f e hfe hf he1)
      let τ := Equiv.swap f e
      have hτ := swap_preserves_ends c f e hfe
      have hnew : AdmissibleLengths c (x ∘ τ) := admissible_relabel c x hx τ hτ
      have hsub : outOfOrder c (x ∘ τ) ⊂ outOfOrder c x := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          by_cases hfj : j = f
          · subst j
            simp [τ, hfirst, he1] at hj'
          by_cases hej : j = e
          · subst j
            rw [base_eq_two c e hloop ⟨g, hg, hge⟩] at hj'
            simp [τ] at hj'
            have := hx.1 f
            omega
          · have hfix : τ j = j := Equiv.swap_apply_of_ne_of_ne hfj hej
            simpa [outOfOrder, hfix] using hj'
        · intro hEq
          have hemem : e ∈ outOfOrder c x := by simpa [outOfOrder] using he
          rw [← hEq] at hemem
          have he' := (Finset.mem_filter.mp hemem).2
          rw [base_eq_two c e hloop ⟨g, hg, hge⟩] at he'
          simp [τ] at he'
          have := hx.1 f
          omega
      obtain ⟨σ, hσ, hbase, htotal, hvalue⟩ := ih _ (by
        rw [← hn]
        exact Finset.card_lt_card hsub) (x ∘ τ) hnew rfl
      refine ⟨σ.trans τ, fun j => (hτ (σ j)).trans (hσ j), hbase, ?_, ?_⟩
      · change total c ((x ∘ τ) ∘ σ) = total c x
        rw [htotal]
        exact Equiv.sum_comp τ x
      · change lengthValue c ((x ∘ τ) ∘ σ) = lengthValue c x
        rw [hvalue]
        exact swap_value c f e hfe x
  exact go _ x hx rfl

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
