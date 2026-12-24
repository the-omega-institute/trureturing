/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First hitting times in deterministic subdivisions of finite chains. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.FirstHit

/-! # Subdividing the states of a finite Markov chain -/

open Matrix Relation Filter
open scoped Topology

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The states of the deterministic expansion, ordered by position within each dart. -/
abbrev State (ℓ : ι → ℕ) := Σ i, Fin (ℓ i)

/-- The number of expanded states. -/
def totalLength (ℓ : ι → ℕ) : ℕ := ∑ i, ℓ i

variable {ℓ : ι → ℕ}

private def start (hℓ : ∀ i, 0 < ℓ i) (i : ι) : State ℓ := ⟨i, ⟨0, hℓ i⟩⟩

private def last (hℓ : ∀ i, 0 < ℓ i) (i : ι) : State ℓ :=
  ⟨i, ⟨ℓ i - 1, by have := hℓ i; omega⟩⟩

/-- At internal positions the chain advances deterministically. At the final
position on a dart it applies the core transition and enters at position zero. -/
noncomputable def transition (Q : Matrix ι ι ℝ) : Matrix (State ℓ) (State ℓ) ℝ :=
  fun a b => if h : a.2.val + 1 < ℓ a.1 then
    if b = ⟨a.1, ⟨a.2.val + 1, h⟩⟩ then 1 else 0
  else if b.2.val = 0 then Q a.1 b.1 else 0

private theorem mulVec_internal (Q : Matrix ι ι ℝ) (f : State ℓ → ℝ) (a : State ℓ)
    (ha : a.2.val + 1 < ℓ a.1) :
    (transition Q *ᵥ f) a = f ⟨a.1, ⟨a.2.val + 1, ha⟩⟩ := by
  simp [transition, ha, Matrix.mulVec, dotProduct]

private theorem mulVec_terminal (Q : Matrix ι ι ℝ) (f : State ℓ → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (a : State ℓ) (ha : ¬ a.2.val + 1 < ℓ a.1) :
    (transition Q *ᵥ f) a = ∑ i, Q a.1 i * f (start hℓ i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hz (k : Fin (ℓ i)) : k.val = 0 ↔ k = ⟨0, hℓ i⟩ :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp [transition, ha, start, hz]

theorem expanded_row {Q : Matrix ι ι ℝ} (hrow : Q ∈ rowStochastic ℝ ι)
    (hℓ : ∀ i, 0 < ℓ i) :
    (transition Q : Matrix (State ℓ) (State ℓ) ℝ) ∈ rowStochastic ℝ (State ℓ) := by
  refine ⟨fun a b => ?_, funext fun a => ?_⟩
  · unfold transition
    split <;> split
    · exact zero_le_one
    · exact le_rfl
    · exact hrow.1 _ _
    · exact le_rfl
  · by_cases ha : a.2.val + 1 < ℓ a.1
    · rw [mulVec_internal _ _ a ha]
      rfl
    · rw [mulVec_terminal _ _ hℓ a ha]
      simpa using sum_row_of_mem_rowStochastic hrow a.1

omit [Fintype ι] [DecidableEq ι] in
private theorem state_eq_iff {a b : State ℓ} :
    a = b ↔ a.1 = b.1 ∧ a.2.val = b.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rcases a with ⟨i, s⟩
    rcases b with ⟨j, k⟩
    rintro ⟨h, hsk⟩
    dsimp at h hsk
    subst j
    rw [show s = k from Fin.ext hsk]

/-- Subdivision preserves column stochasticity. An internal target has one
predecessor, while a target at a dart's start inherits a column of the core. -/
theorem expanded_col {Q : Matrix ι ι ℝ} (hcol : Q ∈ colStochastic ℝ ι)
    (hℓ : ∀ i, 0 < ℓ i) :
    (transition Q : Matrix (State ℓ) (State ℓ) ℝ) ∈ colStochastic ℝ (State ℓ) := by
  refine (mem_colStochastic_iff_sum).mpr ⟨fun a b => ?_, fun b => ?_⟩
  · unfold transition
    split <;> split
    · exact zero_le_one
    · exact le_rfl
    · exact hcol.1 _ _
    · exact le_rfl
  · by_cases hb : b.2.val = 0
    · have hpoint (a : State ℓ) :
          transition Q a b = if a = last hℓ a.1 then Q a.1 b.1 else 0 := by
        have hlast : a = last hℓ a.1 ↔ ¬ a.2.val + 1 < ℓ a.1 := by
          rw [state_eq_iff]
          have := a.2.isLt
          simp only [last, true_and]
          omega
        by_cases ha : a.2.val + 1 < ℓ a.1
        · have hnext : b ≠ ⟨a.1, ⟨a.2.val + 1, ha⟩⟩ := by
            intro he
            have h := (state_eq_iff.mp he).2
            dsimp at h
            omega
          simp [transition, ha, hnext, hlast]
        · simp [transition, hb, ha, hlast]
      rw [Fintype.sum_sigma]
      simp only [hpoint, last, Sigma.mk.injEq, heq_eq_eq, true_and]
      rw [← sum_col_of_mem_colStochastic hcol b.1]
      apply Finset.sum_congr rfl
      intro i _
      exact Fintype.sum_ite_eq' ((last hℓ i).2 : Fin (ℓ i)) (fun _ => Q i b.1)
    · let p : State ℓ := ⟨b.1, ⟨b.2.val - 1, by have := b.2.isLt; omega⟩⟩
      have hprev (a : State ℓ) : transition Q a b = if a = p then 1 else 0 := by
        by_cases ha : a.2.val + 1 < ℓ a.1
        · have he : b = ⟨a.1, ⟨a.2.val + 1, ha⟩⟩ ↔ a = p := by
            simp only [state_eq_iff, p]
            constructor <;> rintro ⟨h, hs⟩ <;> exact ⟨h.symm, by omega⟩
          simp [transition, ha, he]
        · have hne : a ≠ p := by
            rintro rfl
            have := b.2.isLt
            dsimp [p] at ha
            omega
          simp [transition, ha, hb, hne]
      simp [hprev]

omit [Fintype ι] in
private theorem reaches_later (Q : Matrix ι ι ℝ) (i : ι) (s k : Fin (ℓ i)) (hsk : s ≤ k) :
    ReflTransGen (fun a b : State ℓ => 0 < transition Q a b) ⟨i, s⟩ ⟨i, k⟩ := by
  have step (n : ℕ) (hn : s.val ≤ n) (hlt : n < ℓ i) :
      ReflTransGen (fun a b : State ℓ => 0 < transition Q a b) ⟨i,s⟩ ⟨i,⟨n,hlt⟩⟩ := by
    induction n, hn using Nat.le_induction with
    | base => exact .refl
    | succ n hn ih =>
      refine (ih (by omega)).tail ?_
      change 0 < transition Q ⟨i, ⟨n, by omega⟩⟩ ⟨i, ⟨n + 1, hlt⟩⟩
      simp [transition, hlt]
  exact step k.val hsk k.isLt

omit [Fintype ι] in
private theorem reaches_start_of_pos {Q : Matrix ι ι ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (a : State ℓ) {j : ι} (hj : 0 < Q a.1 j) :
    ReflTransGen (fun b c : State ℓ => 0 < transition Q b c) a (start hℓ j) := by
  have ha : a.2 ≤ (last hℓ a.1).2 := by
    have := a.2.isLt
    change a.2.val ≤ ℓ a.1 - 1
    omega
  refine (reaches_later Q a.1 a.2 (last hℓ a.1).2 ha).tail ?_
  have he : ¬ (ℓ a.1 - 1) + 1 < ℓ a.1 := by omega
  simpa [transition, last, start, he] using hj

/-- Expansion preserves reachability for an irreducible stochastic core chain. -/
theorem expanded_irreducible {Q : Matrix ι ι ℝ} (hrow : Q ∈ rowStochastic ℝ ι)
    (hirr : Irreducible Q) (hℓ : ∀ i, 0 < ℓ i) :
    Irreducible (transition Q : Matrix (State ℓ) (State ℓ) ℝ) := by
  intro a b
  obtain ⟨j, hj⟩ : ∃ j, 0 < Q a.1 j := by
    by_contra! h
    have hz : ∀ j, Q a.1 j = 0 := fun j => le_antisymm (h j) (hrow.1 _ _)
    have hs := sum_row_of_mem_rowStochastic hrow a.1
    simp_rw [hz, Finset.sum_const_zero] at hs
    exact zero_ne_one hs
  have hc (i : ι) :
      ReflTransGen (fun b c : State ℓ => 0 < transition Q b c)
        (start hℓ j) (start hℓ i) := by
    induction hirr j i with
    | refl => exact .refl
    | @tail i k _ hik ih => exact ih.trans (reaches_start_of_pos hℓ (start hℓ i) hik)
  exact (reaches_start_of_pos hℓ a hj).trans
    ((hc b.1).trans (reaches_later Q b.1 (start hℓ b.1).2 b.2 (Nat.zero_le _)))

/-- The expanded chain's first-hit formula, including the overshoot term when the
initial and target states have the same dart and the initial position is later. -/
noncomputable def hitFormula (Q : Matrix ι ι ℝ) (b a : State ℓ) : ℝ :=
  corePotential Q (fun i => ℓ i) b.1 a.1 + b.2.val - a.2.val +
    if a.1 = b.1 ∧ b.2.val < a.2.val then (totalLength ℓ : ℝ) else 0

private theorem solve_hit [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) (hℓ : ∀ i, 0 < ℓ i) (b : State ℓ) :
    IsFirstHit (transition Q) b (hitFormula Q b) := by
  intro a
  have hcore := core_potential_spec hrow hcol hirr (fun i => (ℓ i : ℝ)) b.1
  by_cases hab : a = b
  · subst a
    simp [hitFormula, hcore.1]
  rw [ite_eq_right hab]
  have hpos_ne (h : a.1 = b.1) : b.2.val ≠ a.2.val := by
    intro he
    exact hab (state_eq_iff.mpr ⟨h, he.symm⟩)
  by_cases ha : a.2.val + 1 < ℓ a.1
  · rw [mulVec_internal _ _ a ha]
    have hovershoot :
        (a.1 = b.1 ∧ b.2.val < a.2.val + 1) ↔ (a.1 = b.1 ∧ b.2.val < a.2.val) := by
      refine ⟨fun ⟨h, hle⟩ => ⟨h, ?_⟩, fun ⟨h, hlt⟩ => ⟨h, by omega⟩⟩
      have := hpos_ne h
      omega
    simp only [hitFormula, Nat.cast_add, Nat.cast_one, hovershoot]
    ring
  · rw [mulVec_terminal _ _ hℓ a ha]
    have havg : (∑ i, Q a.1 i * hitFormula Q b (start hℓ i)) =
        (Q *ᵥ corePotential Q (fun i => (ℓ i : ℝ)) b.1) a.1 + b.2.val := by
      simp only [hitFormula, start, Nat.cast_zero, sub_zero, Nat.not_lt_zero, and_false,
        ite_false, add_zero, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_row_of_mem_rowStochastic hrow, one_mul, Matrix.mulVec, dotProduct]
    rw [havg]
    have hlast : a.2.val + 1 = ℓ a.1 := by have := a.2.isLt; omega
    have hl : (a.2.val : ℝ) + 1 = ℓ a.1 := by exact_mod_cast hlast
    have hsrc := hcore.2 a.1
    have ht : (totalLength ℓ : ℝ) = ∑ i, (ℓ i : ℝ) := by simp [totalLength]
    by_cases h : a.1 = b.1
    · have hk : b.2.val < a.2.val := by
        have hle : b.2.val < ℓ a.1 := h.symm ▸ b.2.isLt
        have := hpos_ne h
        omega
      simp only [ite_eq_left h, hitFormula, ite_eq_left (And.intro h hk), ht] at hsrc ⊢
      linarith
    · rw [ite_eq_right h] at hsrc
      unfold hitFormula
      rw [ite_eq_right (fun h' : a.1 = b.1 ∧ b.2.val < a.2.val => h h'.1), add_zero]
      linarith

/-- The formula is the unique first-step solution and equals the limit of the
finite-path expectations of the censored first visit. -/
theorem expanded_first_hit [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) (hℓ : ∀ i, 0 < ℓ i) (b : State ℓ) :
    IsFirstHit (transition Q) b (hitFormula Q b) ∧
    firstHit (transition Q) b = hitFormula Q b ∧
    (∀ a, Tendsto (fun n => truncatedFirstHit (transition Q) b n a) atTop
      (𝓝 (hitFormula Q b a))) ∧
    ∀ f, IsFirstHit (transition Q) b f → f = hitFormula Q b := by
  have hp := expanded_row hrow hℓ
  have hr := expanded_irreducible hrow hirr hℓ
  have hh := solve_hit hrow hcol hirr hℓ b
  have hmean := first_hit_of_solution hp (fun a => hr a b) hh
  exact ⟨hh, hmean.1, hmean.2, fun _ hf => first_hit_unique hp (fun a => hr a b) hf hh⟩

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain
