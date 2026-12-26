/- GID: D5/S0/Computability/GuardedRules/ReducedSchedules
   generality: G
   mirror-B: D5/B/S0/Computability/GuardedRules/ReducedSchedules
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Commuting reduced rules with nonzero guards halt in a computed state and round count. -/

import D5.S0.Computability.GuardedRules.FiringSequences

/-!
# Schedules of commuting reduced rules

For a reduced rule `(a, d)` with `d ≠ 0` the number of possible firings from `s` is the smallest
quotient `⌊s i / d i⌋` over the registers of the guard. For a pairwise commuting family of
different reduced rules this gives everything about its executions in closed form: whether they
halt, how long they are, where they end, and how many rounds are needed when several rules may fire
at the same time.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.GuardedRules.ReducedSchedules

open D5.S0.Computability.GuardedRules.Commutation
open D5.S0.Computability.GuardedRules.Commutation.Rule
open D5.S0.Computability.GuardedRules.FiringSequences

variable {I J : Type*}

/-- The state `F(s) = s + ∑ k_j (a_j - d_j)` with `k_j = firingCount (r j) s`, written with integer
coordinates. -/
noncomputable def finalState (r : J → Rule I) (s : I →₀ ℕ) (i : I) : ℤ :=
  s i + ∑ᶠ j, (firingCount (r j) s : ℤ) * (r j).disp i

private theorem exists_d_ne {r : Rule I} (hd : r.d ≠ 0) : ∃ i, r.d i ≠ 0 := by
  by_contra h
  push Not at h
  exact hd (Finsupp.ext h)

private theorem firingCount_mul_le {r : Rule I} (hd : r.d ≠ 0) (s : I →₀ ℕ) (i : I) :
    firingCount r s * r.d i ≤ s i := (le_firingCount hd).1 le_rfl i

private theorem firingCount_ne_zero {r : Rule I} (hd : r.d ≠ 0) {s : I →₀ ℕ} :
    firingCount r s ≠ 0 ↔ r.d ≤ s := by
  rw [← Nat.one_le_iff_ne_zero, le_firingCount hd]
  exact forall_congr' fun i => by rw [one_mul]

private theorem firingCount_support_finite {r : J → Rule I} (hd : ∀ j, (r j).d ≠ 0)
    (hS : Separated r) (s : I →₀ ℕ) : {j | firingCount (r j) s ≠ 0}.Finite := by
  choose f hf using fun j => exists_d_ne (hd j)
  refine Set.Finite.of_injOn (f := f) (t := ↑s.support) ?_ ?_ s.support.finite_toSet
  · intro j hj
    have h1 := (firingCount_ne_zero (hd j)).1 hj (f j)
    have h2 := hf j
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    omega
  · intro j _ t _ hjt
    by_contra hne
    rcases hS.1 j t hne (f j) with h | h
    · exact hf j h
    · exact hf t (hjt ▸ h)

/-- At a register of one guard, a combination of displacements sees one rule only. -/
private theorem finsum_disp_at {r : J → Rule I} (hS : Separated r) (c : J → ℕ) {t : J} {i : I}
    (hi : (r t).d i ≠ 0) :
    ∑ᶠ j, (c j : ℤ) * (r j).disp i = -(c t * (r t).d i : ℕ) := by
  rw [finsum_eq_single _ t]
  · rw [disp, (hS.2 t t i).resolve_left hi]; push_cast; ring
  · intro j hj
    rw [disp, (hS.1 j t hj i).resolve_right hi, (hS.2 t j i).resolve_left hi]
    simp

/-! ### Rounds -/

/-- Fire every rule of the finite set `W` once, jointly. -/
noncomputable def fireSet (r : J → Rule I) (W : Finset J) (s : I →₀ ℕ) : I →₀ ℕ :=
  s - ∑ j ∈ W, (r j).d + ∑ j ∈ W, (r j).a

/-- A strategy given by rounds: in each round a finite set of rules fires jointly, which needs
`∑_{j ∈ W} d_j ≤ s` at the current state. Each rule fires at most once per round. -/
def RoundsFirable (r : J → Rule I) : List (Finset J) → (I →₀ ℕ) → Prop
  | [], _ => True
  | W :: Ws, s => ∑ j ∈ W, (r j).d ≤ s ∧ RoundsFirable r Ws (fireSet r W s)

/-- The state after a list of rounds. -/
noncomputable def runRounds (r : J → Rule I) (Ws : List (Finset J)) (s : I →₀ ℕ) : I →₀ ℕ :=
  Ws.foldl (fun t W => fireSet r W t) s

open Classical in
/-- The set of all rules enabled at `s` (as a finite set; `∅` if there are infinitely many). -/
noncomputable def enabledSet (r : J → Rule I) (s : I →₀ ℕ) : Finset J :=
  if h : {j | (r j).d ≤ s}.Finite then h.toFinset else ∅

/-- The strategy which in each of `n` rounds fires every enabled rule once. -/
noncomputable def greedy (r : J → Rule I) : ℕ → (I →₀ ℕ) → List (Finset J)
  | 0, _ => []
  | n + 1, s => enabledSet r s :: greedy r n (fireSet r (enabledSet r s) s)

section Schedules

variable {r : J → Rule I}

private theorem sum_firingCount_smul_le (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (s : I →₀ ℕ)
    (F : Finset J) (i : I) (c : J → ℕ) (hc : ∀ j, c j ≤ firingCount (r j) s) :
    ∑ j ∈ F, c j * (r j).d i ≤ s i := by
  by_cases h : ∃ t ∈ F, (r t).d i ≠ 0
  · obtain ⟨t, ht, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem t ht]
    · exact le_trans (Nat.mul_le_mul_right _ (hc t)) (firingCount_mul_le (hd t) s i)
    · intro j _ hj
      rw [(hS.1 j t hj i).resolve_right hi, mul_zero]
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => by rw [h j hj, mul_zero]]
    exact Nat.zero_le _

private theorem sum_firingCount_le (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (s : I →₀ ℕ)
    (F : Finset J) :
    ∑ j ∈ F, firingCount (r j) s ≤ s.sum fun _ n => n := by
  calc ∑ j ∈ F, firingCount (r j) s
      ≤ ∑ j ∈ F, ∑ i ∈ s.support, firingCount (r j) s * (r j).d i := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : firingCount (r j) s = 0
        · rw [h]; exact Nat.zero_le _
        · obtain ⟨i, hi⟩ := exists_d_ne (hd j)
          have h1 := (firingCount_ne_zero (hd j)).1 h i
          have h2 : i ∈ s.support := by rw [Finsupp.mem_support_iff]; omega
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun i => firingCount (r j) s * (r j).d i) (fun _ _ => Nat.zero_le _) h2)
          exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
    _ = ∑ i ∈ s.support, ∑ j ∈ F, firingCount (r j) s * (r j).d i := Finset.sum_comm
    _ ≤ ∑ i ∈ s.support, s i :=
        Finset.sum_le_sum fun i _ => sum_firingCount_smul_le hd hS s F i _ fun _ => le_rfl
    _ = s.sum fun _ n => n := rfl

private theorem fireSet_at (hS : Separated r) {W : Finset J} {s : I →₀ ℕ}
    (hW : ∑ j ∈ W, (r j).d ≤ s) {t : J} {i : I} (hi : (r t).d i ≠ 0) :
    (t ∈ W → fireSet r W s i + (r t).d i = s i) ∧ (t ∉ W → fireSet r W s i = s i) := by
  classical
  have h1 : (∑ j ∈ W, (r j).a) i = 0 := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ => (hS.2 t j i).resolve_left hi
  have h2 : (∑ j ∈ W, (r j).d) i = if t ∈ W then (r t).d i else 0 := by
    rw [Finsupp.finsetSum_apply]
    split_ifs with ht
    · exact Finset.sum_eq_single_of_mem t ht fun j _ hj => (hS.1 j t hj i).resolve_right hi
    · exact Finset.sum_eq_zero fun j hj =>
        (hS.1 j t (fun h => ht (h ▸ hj)) i).resolve_right hi
  have h3 := hW i
  simp only [fireSet, Finsupp.add_apply, Finsupp.tsub_apply]
  rw [h2] at *
  constructor
  · intro ht
    simp only [ht, ite_true] at *
    omega
  · intro ht
    simp only [ht, ite_false] at *
    omega

/-- A joint round lowers `k_t` by one for its members and keeps the other values. -/
private theorem firingCount_fireSet [DecidableEq J] (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r)
    {W : Finset J} {s : I →₀ ℕ} (hW : ∑ j ∈ W, (r j).d ≤ s) (t : J) :
    firingCount (r t) (fireSet r W s) + (if t ∈ W then 1 else 0) = firingCount (r t) s := by
  have key : ∀ n, (n ≤ firingCount (r t) (fireSet r W s) ↔
      n + (if t ∈ W then 1 else 0) ≤ firingCount (r t) s) := by
    intro n
    rw [le_firingCount (hd t), le_firingCount (hd t)]
    refine forall_congr' fun i => ?_
    by_cases hi : (r t).d i = 0
    · simp [hi]
    · have h1 := fireSet_at hS hW hi
      by_cases ht : t ∈ W
      · have h2 := h1.1 ht
        rw [ite_eq_left ht, add_mul, one_mul]
        omega
      · rw [h1.2 ht, ite_eq_right ht, add_zero]
  have h1 := (key _).1 le_rfl
  by_cases ht : t ∈ W
  · rw [ite_eq_left ht] at *
    have h2 := (key (firingCount (r t) s - 1)).2 (by omega)
    omega
  · rw [ite_eq_right ht] at *
    have h2 := (key (firingCount (r t) s)).2 (by omega)
    omega

private theorem firingCount_T [DecidableEq J] (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r)
    (s : I →₀ ℕ) (j t : J) :
    firingCount (r t) ((r j).T s) = firingCount (r t) s - if t = j then 1 else 0 := by
  by_cases hs : (r j).d ≤ s
  · have h1 := firingCount_fireSet hd hS (W := {j}) (s := s) (by simpa using hs) t
    have h2 : fireSet r {j} s = (r j).T s := by simp [fireSet, T, hs]
    simp only [h2, Finset.mem_singleton] at h1
    omega
  · have h1 : (r j).T s = s := by simp [T, hs]
    rw [h1]
    by_cases ht : t = j
    · subst ht
      have := mt (firingCount_ne_zero (hd t)).1 hs
      omega
    · rw [ite_eq_right ht, Nat.sub_zero]

private theorem run_eq [DecidableEq J] (hd : ∀ j, (r j).d ≠ 0)
    (hS : Separated r) (S : Finset J) (w : List J) (hw : ∀ j ∈ w, j ∈ S) (s : I →₀ ℕ) (i : I) :
    (run r w s i : ℤ) = s i +
      ∑ j ∈ S, ((min (w.count j) (firingCount (r j) s) : ℕ) : ℤ) * (r j).disp i := by
  induction w generalizing s with
  | nil => simp [run]
  | cons j w ih =>
    have h2 : run r (j :: w) s = run r w ((r j).T s) := rfl
    have hj : j ∈ S := hw j (by simp)
    have h3 : ((r j).T s i : ℤ) = s i +
        ((min 1 (firingCount (r j) s) : ℕ) : ℤ) * (r j).disp i := by
      by_cases hs : (r j).d ≤ s
      · have h4 := (firingCount_ne_zero (hd j)).2 hs
        have h5 : (r j).T s i = s i - (r j).d i + (r j).a i := by simp [T, hs]
        rw [h5, disp, min_eq_left (Nat.one_le_iff_ne_zero.2 h4)]
        push_cast [Nat.cast_sub (hs i)]
        ring
      · have h4 := mt (firingCount_ne_zero (hd j)).1 hs
        simp [T, hs, not_not.1 h4]
    rw [h2, ih (fun t ht => hw t (by simp [ht])), h3, add_assoc,
      ← Finset.sum_erase_add S _ hj, ← Finset.sum_erase_add S _ hj]
    have h5 : ∀ t ∈ S.erase j,
        ((min (w.count t) (firingCount (r t) ((r j).T s)) : ℕ) : ℤ) * (r t).disp i =
        ((min ((j :: w).count t) (firingCount (r t) s) : ℕ) : ℤ) * (r t).disp i := by
      intro t ht
      have ht' := Finset.ne_of_mem_erase ht
      rw [firingCount_T hd hS, ite_eq_right ht', List.count_cons_of_ne (Ne.symm ht'), Nat.sub_zero]
    rw [Finset.sum_congr rfl h5, firingCount_T hd hS, ite_eq_left rfl, List.count_cons_self]
    have h6 : min (w.count j + 1) (firingCount (r j) s) =
        min 1 (firingCount (r j) s) + min (w.count j) (firingCount (r j) s - 1) := by omega
    rw [h6]
    push_cast
    ring

private theorem bddAbove_firingCount (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (s : I →₀ ℕ) :
    BddAbove (Set.range fun j => firingCount (r j) s) :=
  ⟨_, Set.forall_mem_range.2 fun j => by simpa using sum_firingCount_le hd hS s {j}⟩

private theorem halted_iff_firingCount (hd : ∀ j, (r j).d ≠ 0) {s : I →₀ ℕ} :
    Halted r s ↔ ∀ j, firingCount (r j) s = 0 :=
  forall_congr' fun j => by rw [← firingCount_ne_zero (hd j), not_not]

private theorem enabled_finite (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (s : I →₀ ℕ) :
    {j | (r j).d ≤ s}.Finite :=
  (firingCount_support_finite hd hS s).subset fun j hj => (firingCount_ne_zero (hd j)).2 hj

private theorem mem_enabledSet (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (s : I →₀ ℕ) (j : J) :
    j ∈ enabledSet r s ↔ (r j).d ≤ s := by
  simp [enabledSet, enabled_finite hd hS s]

private theorem sum_enabled_le (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (s : I →₀ ℕ)
    (W : Finset J) (hW : ∀ j ∈ W, (r j).d ≤ s) : ∑ j ∈ W, (r j).d ≤ s := by
  classical
  intro i
  rw [Finsupp.finsetSum_apply]
  have h := sum_firingCount_smul_le hd hS s W i (fun j => if (r j).d ≤ s then 1 else 0) fun j => by
    split_ifs with h
    · exact Nat.one_le_iff_ne_zero.2 ((firingCount_ne_zero (hd j)).2 h)
    · exact Nat.zero_le _
  rwa [Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (hW j hj), one_mul]] at h

private theorem finalState_eq_sum {s : I →₀ ℕ} {E : Finset J}
    (hE : ∀ j, firingCount (r j) s ≠ 0 → j ∈ E) (i : I) :
    finalState r s i = s i + ∑ j ∈ E, (firingCount (r j) s : ℤ) * (r j).disp i := by
  rw [finalState, finsum_eq_sum_of_support_subset]
  intro j hj
  refine hE j fun h => hj ?_
  simp [h]

/-- The predicted final state does not change under a joint round. -/
private theorem finalState_fireSet (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) {W : Finset J}
    {s : I →₀ ℕ} (hW : ∑ j ∈ W, (r j).d ≤ s) (i : I) :
    finalState r (fireSet r W s) i = finalState r s i := by
  classical
  set E := (firingCount_support_finite hd hS s).toFinset ∪ W with hE
  have h1 := firingCount_fireSet hd hS hW
  have hWE : W ⊆ E := Finset.subset_union_right
  rw [finalState_eq_sum (E := E), finalState_eq_sum (E := E)]
  · have h2 : (fireSet r W s i : ℤ) = s i + ∑ j ∈ W, (r j).disp i := by
      have h3 := hW i
      rw [Finsupp.finsetSum_apply] at h3
      simp only [fireSet, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.finsetSum_apply,
        disp, Finset.sum_sub_distrib]
      push_cast [Nat.cast_sub h3]
      ring
    have h4 : ∑ j ∈ W, (r j).disp i =
        ∑ j ∈ E, (if j ∈ W then 1 else 0) * (r j).disp i := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hWE]
    rw [h2, h4, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h1 j]
    push_cast
    ring
  · intro j hj
    exact Finset.mem_union_left _ (by simpa using hj)
  · intro j hj
    have := h1 j
    refine Finset.mem_union_left _ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega

private theorem runRounds_final (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (Ws : List (Finset J))
    (s : I →₀ ℕ) (h : RoundsFirable r Ws s) (hh : Halted r (runRounds r Ws s)) (i : I) :
    (runRounds r Ws s i : ℤ) = finalState r s i := by
  induction Ws generalizing s with
  | nil =>
    have h1 := (halted_iff_firingCount hd).1 hh
    simp only [runRounds, List.foldl_nil] at h1 ⊢
    simp [finalState, h1]
  | cons W Ws ih =>
    rw [← finalState_fireSet hd hS h.1]
    exact ih _ h.2 hh

private theorem firingCount_runRounds (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r)
    (Ws : List (Finset J)) (s : I →₀ ℕ) (h : RoundsFirable r Ws s) (t : J) :
    firingCount (r t) s ≤ firingCount (r t) (runRounds r Ws s) + Ws.length := by
  classical
  induction Ws generalizing s with
  | nil => simp [runRounds]
  | cons W Ws ih =>
    have h1 := ih _ h.2
    have h2 := firingCount_fireSet hd hS h.1 t
    have h3 : (if t ∈ W then 1 else 0) ≤ 1 := by split_ifs <;> omega
    change _ ≤ firingCount (r t) (runRounds r Ws (fireSet r W s)) + (Ws.length + 1)
    omega

private theorem greedy_spec (hd : ∀ j, (r j).d ≠ 0) (hS : Separated r) (n : ℕ) (s : I →₀ ℕ) :
    RoundsFirable r (greedy r n s) s ∧
      ∀ t, firingCount (r t) (runRounds r (greedy r n s) s) = firingCount (r t) s - n := by
  classical
  induction n generalizing s with
  | zero => exact ⟨trivial, fun t => rfl⟩
  | succ n ih =>
    have h1 : ∑ j ∈ enabledSet r s, (r j).d ≤ s :=
      sum_enabled_le hd hS s _ fun j hj => (mem_enabledSet hd hS s j).1 hj
    obtain ⟨h2, h3⟩ := ih (fireSet r (enabledSet r s) s)
    refine ⟨⟨h1, h2⟩, fun t => ?_⟩
    change firingCount (r t) (runRounds r (greedy r n _) (fireSet r (enabledSet r s) s)) = _
    have h4 := firingCount_fireSet hd hS h1 t
    rw [h3 t]
    by_cases ht : t ∈ enabledSet r s
    · rw [ite_eq_left ht] at h4
      omega
    · rw [ite_eq_right ht] at h4
      have h5 := mt (firingCount_ne_zero (hd t)).1 (mt (mem_enabledSet hd hS s t).2 ht)
      omega

end Schedules

/-! ### The executions of a commuting family -/

section Main

variable {r : J → Rule I}

/-- Let the rules be reduced, pairwise distinct and pairwise commuting. Some state has a finite
maximal firing sequence iff every guard is nonzero.

Suppose that every guard is nonzero, let `s` be any state and write `k_j = firingCount (r j) s`.
Only finitely many `k_j` are nonzero and their sum is at most the sum of the entries of `s`. No
firing sequence from `s` is infinite and a maximal one exists. The maximal ones are exactly the
words in which each `j` occurs `k_j` times; each has length `∑ k_j` and ends in `F(s)`. -/
theorem halts_of_commuting [DecidableEq J] (hred : ∀ j, (r j).Reduced)
    (hinj : Function.Injective r)
    (hcomm : Pairwise fun j t => Function.Commute (r j).T (r t).T) :
    ((∃ s w, IsMaximalWord r s w) ↔ ∀ j, (r j).d ≠ 0) ∧
    ((∀ j, (r j).d ≠ 0) → ∀ s : I →₀ ℕ,
      {j | firingCount (r j) s ≠ 0}.Finite ∧
      ∑ᶠ j, firingCount (r j) s ≤ s.sum (fun _ n => n) ∧
      (¬ ∃ σ, IsInfiniteFiring r s σ) ∧ (∃ w, IsMaximalWord r s w) ∧
      (∀ w, IsMaximalWord r s w ↔ ∀ j, w.count j = firingCount (r j) s) ∧
      ∀ w, IsMaximalWord r s w →
        w.length = ∑ᶠ j, firingCount (r j) s ∧ ∀ i, (run r w s i : ℤ) = finalState r s i) := by
  have key : (∀ j, (r j).d ≠ 0) → ∀ s : I →₀ ℕ,
      {j | firingCount (r j) s ≠ 0}.Finite ∧
      ∑ᶠ j, firingCount (r j) s ≤ s.sum (fun _ n => n) ∧
      (¬ ∃ σ, IsInfiniteFiring r s σ) ∧ (∃ w, IsMaximalWord r s w) ∧
      (∀ w, IsMaximalWord r s w ↔ ∀ j, w.count j = firingCount (r j) s) ∧
      ∀ w, IsMaximalWord r s w →
        w.length = ∑ᶠ j, firingCount (r j) s ∧
          ∀ i, (run r w s i : ℤ) = finalState r s i := by
    intro hd s
    have hS := separated_iff.2 ⟨hred, hcomm, fun j t hne h => absurd (hinj h) hne⟩
    have hfin := firingCount_support_finite hd hS s
    have hk : ∀ j, maxFirings (r j) s = (firingCount (r j) s : ℕ∞) := fun j =>
      (maxFirings_eq_firingCount (r j)).2 ⟨hred j, hd j⟩ s
    have hguard : Pairwise fun j t => ∀ i, (r j).disp i ≠ 0 →
        (r t).d i ≤ min ((r j).a i) ((r j).d i) := fun j t hjt i hi => by
      have h0 : (r t).d i = 0 := by
        by_contra h
        exact hi (by simp [disp, (hS.1 j t hjt i).resolve_right h, (hS.2 t j i).resolve_left h])
      rw [h0]
      exact Nat.zero_le _
    have hsum : ∑ᶠ j, firingCount (r j) s = ∑ j ∈ hfin.toFinset, firingCount (r j) s :=
      finsum_eq_sum_of_support_subset _ fun j hj => by simpa using hj
    have htsum : ∑' j, maxFirings (r j) s = ((∑ᶠ j, firingCount (r j) s : ℕ) : ℕ∞) := by
      rw [tsum_eq_sum (s := hfin.toFinset), hsum, Nat.cast_sum]
      · exact Finset.sum_congr rfl fun j _ => hk j
      · intro j hj
        rw [hk j, Nat.cast_eq_zero]
        simpa using hj
    obtain ⟨h1, h2, -, h4⟩ := (maximal_firing_sequences hguard s).1
      (by rw [htsum]; exact ENat.natCast_ne_top _)
    refine ⟨hfin, hsum ▸ sum_firingCount_le hd hS s _, h1,
      (exists_maximalWord_or_infiniteFiring r s).resolve_right h1, fun w => ?_,
      fun w hw => ⟨?_, fun i => ?_⟩⟩
    · rw [h2 w]
      exact forall_congr' fun j => by rw [hk j, ENat.natCast_inj]
    · have h5 := (h4 w hw).1
      rw [htsum] at h5
      exact_mod_cast h5
    · rw [(h4 w hw).2 i, finalState]
      simp only [hk, ENat.toNat_natCast]
  refine ⟨⟨fun ⟨s, w, hw⟩ j hj => hw.2 j ?_, fun hd => ?_⟩, key⟩
  · rw [hj]
    exact zero_le
  · exact ⟨0, (key hd 0).2.2.2.1⟩

/-- For pairwise commuting, pairwise distinct reduced rules with nonzero guards, applying the total
maps along any finite word `w` gives `s + ∑ min(|w|_j, k_j) (a_j - d_j)`, where `|w|_j` is the
number of occurrences of `j` in `w` and `k_j = firingCount (r j) s`. This is the final state `F(s)`
iff `|w|_j ≥ k_j` for every `j`. -/
theorem run_of_commuting [DecidableEq J] (hred : ∀ j, (r j).Reduced) (hd : ∀ j, (r j).d ≠ 0)
    (hinj : Function.Injective r) (hcomm : Pairwise fun j t => Function.Commute (r j).T (r t).T)
    (s : I →₀ ℕ) (w : List J) :
    (∀ i, (run r w s i : ℤ) =
      s i + ∑ᶠ j, ((min (w.count j) (firingCount (r j) s) : ℕ) : ℤ) * (r j).disp i) ∧
    ((∀ i, (run r w s i : ℤ) = finalState r s i) ↔ ∀ j, firingCount (r j) s ≤ w.count j) := by
  have hS := separated_iff.2 ⟨hred, hcomm, fun j t hne h => absurd (hinj h) hne⟩
  have h1 : ∀ i, (run r w s i : ℤ) =
      s i + ∑ᶠ j, ((min (w.count j) (firingCount (r j) s) : ℕ) : ℤ) * (r j).disp i := by
    intro i
    rw [run_eq hd hS w.toFinset w (fun j hj => List.mem_toFinset.2 hj),
      finsum_eq_sum_of_support_subset]
    intro j hj
    by_contra h
    apply hj
    have h2 := List.count_eq_zero_of_not_mem fun h' => h (List.mem_toFinset.2 h')
    simp [h2]
  refine ⟨h1, fun h t => ?_, fun h i => ?_⟩
  · obtain ⟨i, hi⟩ := exists_d_ne (hd t)
    have h2 := h i
    rw [h1 i, finalState, finsum_disp_at hS _ hi, finsum_disp_at hS _ hi] at h2
    have h3 : min (w.count t) (firingCount (r t) s) * (r t).d i =
        firingCount (r t) s * (r t).d i := by
      have := add_left_cancel h2
      exact_mod_cast neg_injective this
    have h4 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) h3
    omega
  · rw [h1 i, finalState]
    congr 1
    exact finsum_congr fun j => by rw [min_eq_right (h j)]

/-- Let the rules be reduced, pairwise distinct and pairwise commuting, with nonzero guards.

All enabled rules, of which there are finitely many, can fire jointly. Firing every enabled rule
once per round is possible for any number `n` of rounds, and it halts within `n` rounds iff
`n ≥ max_j k_j`, where `k_j = firingCount (r j) s`. Every strategy by joint rounds that halts takes
at least `max_j k_j` rounds and ends in `F(s)`. The bound also holds if the rules of a round fire
one after the other, each at most once per round. -/
theorem rounds_of_commuting (hred : ∀ j, (r j).Reduced) (hd : ∀ j, (r j).d ≠ 0)
    (hinj : Function.Injective r) (hcomm : Pairwise fun j t => Function.Commute (r j).T (r t).T)
    (s : I →₀ ℕ) :
    (∀ j, j ∈ enabledSet r s ↔ (r j).d ≤ s) ∧ ∑ j ∈ enabledSet r s, (r j).d ≤ s ∧
    (∀ n, RoundsFirable r (greedy r n s) s ∧
      (Halted r (runRounds r (greedy r n s) s) ↔ ⨆ j, firingCount (r j) s ≤ n)) ∧
    (∀ Ws, RoundsFirable r Ws s → Halted r (runRounds r Ws s) →
      ⨆ j, firingCount (r j) s ≤ Ws.length ∧ ∀ i, (runRounds r Ws s i : ℤ) = finalState r s i) ∧
    (∀ ws : List (List J), (∀ w ∈ ws, w.Nodup) → IsMaximalWord r s ws.flatten →
      ⨆ j, firingCount (r j) s ≤ ws.length) := by
  classical
  have hS := separated_iff.2 ⟨hred, hcomm, fun j t hne h => absurd (hinj h) hne⟩
  refine ⟨mem_enabledSet hd hS s, sum_enabled_le hd hS s _ fun j hj =>
    (mem_enabledSet hd hS s j).1 hj, fun n => ?_, fun Ws h1 h2 => ⟨?_, fun i => ?_⟩,
    fun ws hnd hw => ?_⟩
  · obtain ⟨h1, h2⟩ := greedy_spec hd hS n s
    refine ⟨h1, ?_⟩
    rw [halted_iff_firingCount hd, ciSup_le_iff' (bddAbove_firingCount hd hS s)]
    exact forall_congr' fun j => by rw [h2 j]; omega
  · refine ciSup_le' fun j => ?_
    have h3 := firingCount_runRounds hd hS Ws s h1 j
    rw [(halted_iff_firingCount hd).1 h2 j] at h3
    omega
  · exact runRounds_final hd hS Ws s h1 h2 i
  · refine ciSup_le' fun j => ?_
    have h1 := (((halts_of_commuting hred hinj hcomm).2 hd s).2.2.2.2.1 _).1 hw j
    rw [List.count_flatten] at h1
    rw [← h1]
    calc (ws.map (List.count j)).sum ≤ (ws.map (List.count j)).length • 1 := by
          refine List.sum_le_length_nsmul _ _ fun n hn => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hn
          exact List.nodup_iff_count_le_one.1 (hnd w hw) j
      _ = ws.length := by simp

end Main

end D5.S0.Computability.GuardedRules.ReducedSchedules
