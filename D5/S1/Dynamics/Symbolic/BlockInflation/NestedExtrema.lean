/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nested maxima and minima commute with block inflation iff late windows have two cells. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scale law for nested maxima and minima

A nested rule is `Q₁_{i₁ ∈ W₁} Q₂_{i₂ ∈ W₂} ⋯ x (v + i₁ e₁ + i₂ e₂ + ⋯)`, where every `Q_k` is a
maximum or a minimum over a nonempty finite interval `W_k` of shifts along its own axis. The
alphabet is any lattice.

* `scaleLaw_nestedRule_iff`: delete the quantifiers with a one-point window and call the maximal
  initial run of equal quantifiers the first block. At each single `b ≥ 2` the scale law holds if
  and only if every window outside the first block has exactly two points.

The value of a nested rule is the value of a game: one player chooses the shifts at the maxima, the
other the shifts at the minima, in the order of the quantifiers. For sufficiency the player of the
two-point windows waits at the left end of the window until the last moment. For necessity a
configuration of two coordinates lets the outer player escape from a window of three points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets

variable {ι : Type*}

/-- One quantifier of a nested rule: the maximum (`isMax = true`) or the minimum (`isMax = false`)
over the shifts `lo ≤ i ≤ hi` along `axis`. -/
structure Quantifier (ι : Type*) where
  /-- The axis along which the quantifier looks. -/
  axis : ι
  /-- Maximum or minimum. -/
  isMax : Bool
  /-- The left end of the window. -/
  lo : ℤ
  /-- The right end of the window. -/
  hi : ℤ
  lo_le_hi : lo ≤ hi

variable [DecidableEq ι] {A : Type*}

/-- The rule of a single quantifier: `(quantifierStep q x)(v)` is the maximum or the minimum of
`x (v + i e_axis)` over `lo ≤ i ≤ hi`. -/
def quantifierStep [Lattice A] (q : Quantifier ι) (x : (ι → ℤ) → A) (v : ι → ℤ) : A :=
  if q.isMax then
    (Finset.Icc q.lo q.hi).sup' (Finset.nonempty_Icc.2 q.lo_le_hi) fun i =>
      x (v + Pi.single q.axis i)
  else
    (Finset.Icc q.lo q.hi).inf' (Finset.nonempty_Icc.2 q.lo_le_hi) fun i =>
      x (v + Pi.single q.axis i)

/-- The nested rule `Q₁_{i₁ ∈ W₁} Q₂_{i₂ ∈ W₂} ⋯ x (v + i₁ e₁ + i₂ e₂ + ⋯)`, the first quantifier
of the list being the outermost one. -/
def nestedRule [Lattice A] : List (Quantifier ι) → ((ι → ℤ) → A) → (ι → ℤ) → A
  | [], x => x
  | q :: qs, x => quantifierStep q (nestedRule qs x)

/-- The quantifiers outside the first block: delete the quantifiers with a one-point window, and
drop the maximal initial run of equal quantifiers among the others. -/
def outsideFirstBlock (qs : List (Quantifier ι)) : List (Quantifier ι) :=
  match qs.filter fun q => q.lo < q.hi with
  | [] => []
  | q :: qs' => (q :: qs').dropWhile fun r => r.isMax == q.isMax

section Lattice

variable [Lattice A]

private theorem step_of_isMax {q : Quantifier ι} (h : q.isMax = true) (x : (ι → ℤ) → A)
    (v : ι → ℤ) : quantifierStep q x v =
      (Finset.Icc q.lo q.hi).sup' (Finset.nonempty_Icc.2 q.lo_le_hi) fun i =>
        x (v + Pi.single q.axis i) := by
  rw [quantifierStep, ite_eq_left h]

private theorem step_of_isMin {q : Quantifier ι} (h : q.isMax = false) (x : (ι → ℤ) → A)
    (v : ι → ℤ) : quantifierStep q x v =
      (Finset.Icc q.lo q.hi).inf' (Finset.nonempty_Icc.2 q.lo_le_hi) fun i =>
        x (v + Pi.single q.axis i) := by
  rw [quantifierStep, ite_eq_right (by simp [h])]

private theorem nestedRule_append (qs rs : List (Quantifier ι)) (x : (ι → ℤ) → A) :
    nestedRule (qs ++ rs) x = nestedRule qs (nestedRule rs x) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (quantifierStep q) ih

private theorem step_mono (q : Quantifier ι) {x y : (ι → ℤ) → A} (h : ∀ v, x v ≤ y v)
    (v : ι → ℤ) : quantifierStep q x v ≤ quantifierStep q y v := by
  cases hq : q.isMax
  · rw [step_of_isMin hq, step_of_isMin hq]
    exact Finset.inf'_mono_fun fun i _ => h _
  · rw [step_of_isMax hq, step_of_isMax hq]
    exact Finset.sup'_mono_fun fun i _ => h _

private theorem nestedRule_mono (qs : List (Quantifier ι)) {x y : (ι → ℤ) → A}
    (h : ∀ v, x v ≤ y v) : ∀ v, nestedRule qs x v ≤ nestedRule qs y v := by
  induction qs with
  | nil => exact h
  | cons q qs ih => exact step_mono q ih

private theorem step_shift (q : Quantifier ι) (x : (ι → ℤ) → A) (s v : ι → ℤ) :
    quantifierStep q (fun v => x (v + s)) v = quantifierStep q x (v + s) := by
  simp only [quantifierStep, add_right_comm]

private theorem nestedRule_shift (qs : List (Quantifier ι)) (x : (ι → ℤ) → A) (s : ι → ℤ) :
    nestedRule qs (fun v => x (v + s)) = fun v => nestedRule qs x (v + s) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    funext v
    rw [nestedRule, ih, step_shift, nestedRule]

/-! ### Duality -/

/-- Exchange maximum and minimum. -/
private def Quantifier.flip (q : Quantifier ι) : Quantifier ι := { q with isMax := !q.isMax }

private theorem step_flip (q : Quantifier ι) (x : (ι → ℤ) → A) (v : ι → ℤ) :
    quantifierStep q.flip (fun w => OrderDual.toDual (x w)) v =
      OrderDual.toDual (quantifierStep q x v) := by
  cases hq : q.isMax
  · rw [step_of_isMax (by simp [Quantifier.flip, hq]), step_of_isMin hq, Finset.toDual_inf']
    rfl
  · rw [step_of_isMin (by simp [Quantifier.flip, hq]), step_of_isMax hq, Finset.toDual_sup']
    rfl

private theorem nestedRule_cons (q : Quantifier ι) (qs : List (Quantifier ι))
    (x : (ι → ℤ) → A) : nestedRule (q :: qs) x = quantifierStep q (nestedRule qs x) := by
  rw [nestedRule]

private theorem nestedRule_flip (qs : List (Quantifier ι)) :
    (nestedRule (qs.map Quantifier.flip) : ((ι → ℤ) → Aᵒᵈ) → (ι → ℤ) → Aᵒᵈ) =
      (nestedRule qs : ((ι → ℤ) → A) → (ι → ℤ) → A) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    funext x v
    rw [List.map_cons, nestedRule, ih]
    have h1 := step_flip q (nestedRule qs x : (ι → ℤ) → A) v
    have h2 := congrFun (nestedRule_cons (A := A) q qs x) v
    exact h1.trans (congrArg OrderDual.toDual h2.symm)

omit [DecidableEq ι] in
private theorem map_axis_flip (qs : List (Quantifier ι)) :
    (qs.map Quantifier.flip).map Quantifier.axis = qs.map Quantifier.axis := by
  rw [List.map_map]
  rfl

/-! ### One round of the game -/

private theorem single_ne {k k' : ι} (h : k' ≠ k) (w : ι → ℤ) (i : ℤ) :
    (w + Pi.single k i : ι → ℤ) k' = w k' := by
  rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private theorem single_self (k : ι) (w : ι → ℤ) (i : ℤ) :
    (w + Pi.single k i : ι → ℤ) k = w k + i := by
  rw [Pi.add_apply, Pi.single_eq_same]

/-- A lower bound from a strategy: the maximizer plays `g q` at each of its quantifiers `q`, the
minimizer plays anything. -/
private theorem le_nestedRule_of_strategy (g : Quantifier ι → ℤ) (y : (ι → ℤ) → A) (a : A) :
    ∀ qs : List (Quantifier ι), (qs.map Quantifier.axis).Nodup →
      (∀ q ∈ qs, q.isMax = true → q.lo ≤ g q ∧ g q ≤ q.hi) → ∀ w : ι → ℤ,
      (∀ i : ι → ℤ, (∀ q ∈ qs, (q.isMax = true → i q.axis = g q) ∧ q.lo ≤ i q.axis ∧
        i q.axis ≤ q.hi) → (∀ k ∉ qs.map Quantifier.axis, i k = 0) → a ≤ y (w + i)) →
      a ≤ nestedRule qs y w := by
  intro qs
  induction qs with
  | nil =>
    intro _ _ w h
    have h1 := h 0 (by simp) (by simp)
    rw [add_zero] at h1
    exact h1
  | cons q qs ih =>
    intro hnd hg w h
    rw [List.map_cons, List.nodup_cons] at hnd
    have key : ∀ j, (q.isMax = true → j = g q) → q.lo ≤ j → j ≤ q.hi →
        a ≤ nestedRule qs y (w + Pi.single q.axis j) := by
      intro j hj h1 h2
      refine ih hnd.2 (fun r hr => hg r (List.mem_cons_of_mem _ hr)) _ fun i hi hi0 => ?_
      have h3 := h (Pi.single q.axis j + i) ?_ ?_
      · rwa [← add_assoc] at h3
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · rw [Pi.add_apply, Pi.single_eq_same, hi0 _ hnd.1, add_zero]
          exact ⟨hj, h1, h2⟩
        · have hne : r.axis ≠ q.axis := fun h =>
            hnd.1 (h ▸ List.mem_map_of_mem hr)
          rw [Pi.add_apply, Pi.single_eq_of_ne hne, zero_add]
          exact hi r hr
      · intro k hk
        rw [List.map_cons, List.mem_cons, not_or] at hk
        rw [Pi.add_apply, Pi.single_eq_of_ne hk.1, hi0 k hk.2, add_zero]
    cases hq : q.isMax
    · rw [nestedRule, step_of_isMin hq]
      refine Finset.le_inf' _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      exact key j (by simp [hq]) hj.1 hj.2
    · rw [nestedRule, step_of_isMax hq]
      have h1 := hg q List.mem_cons_self hq
      exact Finset.le_sup'_of_le _ (Finset.mem_Icc.2 h1) (key (g q) (fun _ => rfl) h1.1 h1.2)

/-- The position of the game with `t` rounds to go, on the axis of `q`, relative to the coarse cell
`u`. The maximizer waits on its two-point axes: there the offset is at least `b - t`. -/
private def Pos (b t : ℕ) (q : Quantifier ι) (w u : ℤ) : Prop :=
  if q.isMax = true ∧ q.lo < q.hi then
    b * (u + q.lo) + b - t ≤ w + t * q.lo ∧ w + t * q.lo ≤ b * (u + q.lo) + b - 1
  else b * (u + q.lo) ≤ w + t * q.lo ∧ w + t * q.hi ≤ b * (u + q.hi) + b - 1

/-- The last round. -/
private theorem last_round {b : ℕ} (hb : 1 ≤ b) (x : (ι → ℤ) → A) :
    ∀ qs : List (Quantifier ι), (qs.map Quantifier.axis).Nodup →
      (∀ q ∈ qs, q.isMax = true → q.hi ≤ q.lo + 1) → ∀ w u : ι → ℤ,
      (∀ k ∉ qs.map Quantifier.axis, w k / (b : ℤ) = u k) →
      (∀ q ∈ qs, Pos b 1 q (w q.axis) (u q.axis)) →
      nestedRule qs x u ≤ nestedRule qs (inflate b x) w := by
  have hb0 : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
  intro qs
  induction qs with
  | nil =>
    intro _ _ w u h _
    exact le_of_eq (congrArg x (funext fun k => (h k (by simp)).symm))
  | cons q qs ih =>
    intro hnd hw w u h0 hpos
    rw [List.map_cons, List.nodup_cons] at hnd
    have key : ∀ i j, (w q.axis + i) / (b : ℤ) = u q.axis + j →
        nestedRule qs x (u + Pi.single q.axis j) ≤
          nestedRule qs (inflate b x) (w + Pi.single q.axis i) := by
      intro i j hij
      refine ih hnd.2 (fun r hr => hw r (List.mem_cons_of_mem _ hr)) _ _ (fun k hk => ?_)
        fun r hr => ?_
      · by_cases hkq : k = q.axis
        · subst hkq
          rw [single_self, single_self, hij]
        · rw [single_ne hkq, single_ne hkq]
          exact h0 k (by rw [List.map_cons, List.mem_cons, not_or]; exact ⟨hkq, hk⟩)
      · have hne : r.axis ≠ q.axis := fun h => hnd.1 (h ▸ List.mem_map_of_mem hr)
        rw [single_ne hne, single_ne hne]
        exact hpos r (List.mem_cons_of_mem _ hr)
    have hq1 := hpos q List.mem_cons_self
    have hlohi := q.lo_le_hi
    rw [Pos, Nat.cast_one, one_mul, one_mul] at hq1
    cases hq : q.isMax
    · rw [nestedRule, nestedRule, step_of_isMin hq, step_of_isMin hq]
      rw [ite_eq_right (by simp [hq])] at hq1
      refine Finset.le_inf' _ _ fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      refine (Finset.inf'_le _ (b := (w q.axis + i) / (b : ℤ) - u q.axis) ?_).trans
        (key i _ (by ring))
      rw [Finset.mem_Icc]
      constructor
      · rw [le_sub_iff_add_le, Int.le_ediv_iff_mul_le hb0]
        linarith
      · rw [sub_le_iff_le_add, Int.ediv_le_iff_le_mul hb0]
        linarith
    · rw [nestedRule, nestedRule, step_of_isMax hq, step_of_isMax hq]
      refine Finset.sup'_le _ _ fun j hj => ?_
      refine Finset.le_sup'_of_le _ hj (key j j ?_)
      rw [Finset.mem_Icc] at hj
      have h2 := hw q List.mem_cons_self hq
      rw [Int.ediv_eq_iff_of_pos hb0]
      by_cases hlt : q.lo < q.hi
      · rw [ite_eq_left ⟨hq, hlt⟩] at hq1
        obtain rfl | rfl : j = q.lo ∨ j = q.lo + 1 := by omega
        · constructor <;> linarith
        · constructor <;> linarith
      · rw [ite_eq_right (by simp [hlt])] at hq1
        obtain rfl : j = q.lo := by omega
        have h3 : q.hi = q.lo := by omega
        rw [h3] at hq1
        constructor <;> linarith

/-- **What the maximizer guarantees.** If every maximum has a window of at most two points, `b`
fine steps give at least the value of one coarse step. -/
private theorem inflate_le_iterate {b : ℕ} (hb : 1 ≤ b) {qs : List (Quantifier ι)}
    (hnd : (qs.map Quantifier.axis).Nodup) (hmax : ∀ q ∈ qs, q.isMax = true → q.hi ≤ q.lo + 1)
    (x : (ι → ℤ) → A) (w : ι → ℤ) :
    inflate b (nestedRule qs x) w ≤ (nestedRule qs)^[b] (inflate b x) w := by
  have hb0 : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
  have key : ∀ t : ℕ, 1 ≤ t → t ≤ b → ∀ w u : ι → ℤ,
      (∀ k ∉ qs.map Quantifier.axis, w k / (b : ℤ) = u k) →
      (∀ q ∈ qs, Pos b t q (w q.axis) (u q.axis)) →
      nestedRule qs x u ≤ (nestedRule qs)^[t] (inflate b x) w := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ w u h0 hpos => last_round hb x qs hnd hmax w u h0 hpos
    | succ t ht ih =>
      intro htb w u h0 hpos
      rw [Function.iterate_succ_apply']
      refine le_nestedRule_of_strategy (fun q => if q.lo < q.hi ∧
        w q.axis + (t + 1 : ℕ) * q.lo < b * (u q.axis + q.lo) + b - t then q.lo + 1 else q.lo)
        _ _ qs hnd (fun q hq hm => ?_) w fun i hi hi0 => ?_
      · have h1 := q.lo_le_hi
        split_ifs <;> omega
      · refine ih (by omega) (w + i) u (fun k hk => ?_) fun q hq => ?_
        · rw [Pi.add_apply, hi0 k hk, add_zero]
          exact h0 k hk
        · have h1 := hpos q hq
          have h2 := hi q hq
          have h3 : ((t + 1 : ℕ) : ℤ) * q.lo = t * q.lo + q.lo := by push_cast; ring
          have h4 : ((t + 1 : ℕ) : ℤ) * q.hi = t * q.hi + q.hi := by push_cast; ring
          rw [Pos] at h1 ⊢
          rw [Pi.add_apply]
          rw [h3] at h1 h2
          rw [h4] at h1
          by_cases hc : q.isMax = true ∧ q.lo < q.hi
          · rw [ite_eq_left hc] at h1 ⊢
            have h5 := h2.1 hc.1
            push_cast at h1
            split_ifs at h5 with h6
            · rw [h5]
              constructor <;> linarith [h6.2, (by exact_mod_cast ht : (1 : ℤ) ≤ t)]
            · have h7 := fun h => h6 ⟨hc.2, h⟩
              rw [h5]
              constructor <;> linarith [not_lt.1 h7]
          · rw [ite_eq_right hc] at h1 ⊢
            constructor <;> linarith [h2.2.1, h2.2.2]
  refine key b hb le_rfl w _ (fun k _ => rfl) fun q _ => ?_
  have h1 := Int.mul_ediv_add_emod (w q.axis) b
  have h2 := Int.emod_nonneg (w q.axis) hb0.ne'
  have h3 := Int.emod_lt_of_pos (w q.axis) hb0
  change Pos b b q (w q.axis) (w q.axis / (b : ℤ))
  rw [Pos]
  split_ifs <;> constructor <;> linarith

end Lattice

/-- **What the minimizer guarantees.** -/
private theorem iterate_le_inflate [Lattice A] {b : ℕ} (hb : 1 ≤ b) {qs : List (Quantifier ι)}
    (hnd : (qs.map Quantifier.axis).Nodup) (hmin : ∀ q ∈ qs, q.isMax = false → q.hi ≤ q.lo + 1)
    (x : (ι → ℤ) → A) (w : ι → ℤ) :
    (nestedRule qs)^[b] (inflate b x) w ≤ inflate b (nestedRule qs x) w := by
  have h := inflate_le_iterate (A := Aᵒᵈ) hb (qs := qs.map Quantifier.flip)
    (by rwa [map_axis_flip]) (by
      intro q hq hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact hmin r hr (by simpa [Quantifier.flip] using hm)) x w
  rw [nestedRule_flip] at h
  exact h

private theorem nestedRule_le_of_forall [Lattice A] {qs : List (Quantifier ι)}
    (hnd : (qs.map Quantifier.axis).Nodup) {y : (ι → ℤ) → A} {a : A} {w : ι → ℤ}
    (h : ∀ i : ι → ℤ, (∀ q ∈ qs, q.lo ≤ i q.axis ∧ i q.axis ≤ q.hi) →
      (∀ k ∉ qs.map Quantifier.axis, i k = 0) → y (w + i) ≤ a) : nestedRule qs y w ≤ a := by
  have h1 := le_nestedRule_of_strategy (A := Aᵒᵈ) (fun q => q.lo) y a (qs.map Quantifier.flip)
    (by rwa [map_axis_flip]) (fun q _ _ => ⟨le_rfl, q.lo_le_hi⟩) w ?_
  · rw [nestedRule_flip] at h1
    exact h1
  · intro i hi hi0
    rw [map_axis_flip] at hi0
    exact h i (fun q hq => (hi q.flip (List.mem_map_of_mem hq)).2) hi0

private theorem le_nestedRule_of_choice [Lattice A] {qs : List (Quantifier ι)}
    (hnd : (qs.map Quantifier.axis).Nodup) (hqs : ∀ q ∈ qs, q.hi = q.lo ∨ q.isMax = true)
    (y : (ι → ℤ) → A) (w : ι → ℤ) {i : ι → ℤ}
    (hi : ∀ q ∈ qs, q.lo ≤ i q.axis ∧ i q.axis ≤ q.hi)
    (hi0 : ∀ k ∉ qs.map Quantifier.axis, i k = 0) : y (w + i) ≤ nestedRule qs y w := by
  refine le_nestedRule_of_strategy (fun q => i q.axis) y _ qs hnd (fun q hq _ => hi q hq) w
    fun j hj hj0 => le_of_eq ?_
  congr 2
  funext k
  by_cases hk : k ∈ qs.map Quantifier.axis
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
    have h1 := hj q hq
    rcases hqs q hq with h2 | h2
    · have := hi q hq
      omega
    · exact (h1.1 h2).symm
  · rw [hi0 k hk, hj0 k hk]

/-- Sufficiency: a first block of maxima with arbitrary windows, then windows of at most two
points. -/
private theorem scaleLaw_of_blocks [Lattice A] {b : ℕ} (hb : 1 ≤ b) {pre post : List (Quantifier ι)}
    (hnd : ((pre ++ post).map Quantifier.axis).Nodup)
    (hpre : ∀ q ∈ pre, q.hi = q.lo ∨ q.isMax = true) (hpost : ∀ q ∈ post, q.hi ≤ q.lo + 1) :
    ScaleLaw (nestedRule (pre ++ post) : ((ι → ℤ) → A) → (ι → ℤ) → A) b := by
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  intro x
  funext w
  refine le_antisymm (iterate_le_inflate hb hnd (fun q hq hm => ?_) x w) ?_
  · rcases List.mem_append.1 hq with h | h
    · rcases hpre q h with h1 | h1
      · omega
      · simp [hm] at h1
    · exact hpost q h
  rw [List.map_append, List.nodup_append] at hnd
  rw [inflate, nestedRule_append]
  refine nestedRule_le_of_forall hnd.1 fun i hi hi0 => ?_
  have key : ∀ (t : ℕ) (z : (ι → ℤ) → A) (w : ι → ℤ), (nestedRule post)^[t] z (w + t • i) ≤
      (nestedRule (pre ++ post))^[t] z w := by
    intro t z
    induction t with
    | zero => intro w; simp
    | succ t ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nestedRule_append]
      refine le_trans ?_ (le_nestedRule_of_choice hnd.1 hpre _ w hi hi0)
      have h1 := nestedRule_mono post ih (w + i)
      rw [nestedRule_shift] at h1
      rwa [succ_nsmul', ← add_assoc]
  refine le_trans (le_trans (le_of_eq ?_)
    (inflate_le_iterate hb hnd.2.1 (fun q hq _ => hpost q hq) x (w + b • i))) (key b _ w)
  rw [inflate]
  congr 1
  funext k
  change w k / (b : ℤ) + i k = (w k + b • i k) / (b : ℤ)
  rw [nsmul_eq_mul, Int.add_mul_ediv_left _ _ hb0]

/-! ### Necessity -/

section Wide

variable [Lattice A] {l k : ι}

/-- `y` depends only on the coordinates `l` and `k`. -/
private def Dep (l k : ι) (y : (ι → ℤ) → A) : Prop :=
  ∀ v v' : ι → ℤ, v l = v' l → v k = v' k → y v = y v'

private theorem Dep.step {y : (ι → ℤ) → A} (hy : Dep l k y) (q : Quantifier ι) :
    Dep l k (quantifierStep q y) := by
  intro v v' h1 h2
  have h3 : ∀ i, y (v + Pi.single q.axis i) = y (v' + Pi.single q.axis i) := by
    intro i
    apply hy <;> simp only [Pi.add_apply, h1, h2]
  simp only [quantifierStep, h3]

private theorem Dep.step_eq {y : (ι → ℤ) → A} (hy : Dep l k y) {q : Quantifier ι}
    (h1 : l ≠ q.axis) (h2 : k ≠ q.axis) : quantifierStep q y = y := by
  funext v
  have h3 : ∀ i, y (v + Pi.single q.axis i) = y v := fun i =>
    hy _ _ (single_ne h1 v i) (single_ne h2 v i)
  simp only [quantifierStep, h3, Finset.sup'_const, Finset.inf'_const, ite_self]

private theorem Dep.nestedRule_eq {y : (ι → ℤ) → A} (hy : Dep l k y) {qs : List (Quantifier ι)}
    (h1 : l ∉ qs.map Quantifier.axis) (h2 : k ∉ qs.map Quantifier.axis) :
    nestedRule qs y = y := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h1 h2
    rw [nestedRule, ih h1.2 h2.2, hy.step_eq h1.1 h2.1]

/-- A maximum over at least two points outside a minimum over at least three points destroys the
law at every `b ≥ 2`. -/
private theorem not_scaleLaw_of_wide {b : ℕ} (hb : 2 ≤ b) {pre mid post : List (Quantifier ι)}
    {q r : Quantifier ι}
    (hnd : ((pre ++ q :: (mid ++ r :: post)).map Quantifier.axis).Nodup)
    (hq : q.isMax = true) (hr : r.isMax = false) (hq2 : q.lo < q.hi) (hr3 : r.lo + 2 ≤ r.hi)
    {a₀ a₁ : A} (ha : a₀ < a₁) :
    ¬ ScaleLaw (nestedRule (pre ++ q :: (mid ++ r :: post)) : ((ι → ℤ) → A) → (ι → ℤ) → A) b := by
  have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℤ) < b := by omega
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_append,
    List.mem_cons, not_or] at hnd
  obtain ⟨-, ⟨⟨hqm, hqr, hqp⟩, -, ⟨hrp, -⟩, hmr⟩, hpre⟩ := hnd
  have hqpre : q.axis ∉ pre.map Quantifier.axis := fun h => hpre _ h _ (Or.inl rfl) rfl
  have hrpre : r.axis ∉ pre.map Quantifier.axis := fun h =>
    hpre _ h _ (Or.inr (Or.inr (Or.inl rfl))) rfl
  have hrmid : r.axis ∉ mid.map Quantifier.axis := fun h => hmr _ h _ (Or.inl rfl) rfl
  -- on configurations of the two coordinates only the two quantifiers matter
  have hF : ∀ y : (ι → ℤ) → A, Dep q.axis r.axis y →
      nestedRule (pre ++ q :: (mid ++ r :: post)) y = quantifierStep q (quantifierStep r y) := by
    intro y hy
    rw [nestedRule_append, nestedRule, nestedRule_append, nestedRule, hy.nestedRule_eq hqp hrp,
      (hy.step r).nestedRule_eq hqm hrmid, ((hy.step r).step q).nestedRule_eq hqpre hrpre]
  classical
  set x : (ι → ℤ) → A := fun p => if (p q.axis = q.lo ∧ p r.axis = r.lo) ∨
    (q.lo < p q.axis ∧ p r.axis = r.hi) then a₀ else a₁ with hx
  have hxdep : Dep q.axis r.axis x := by
    intro v v' h1 h2
    simp only [hx, h1, h2]
  have hIdep : Dep q.axis r.axis (inflate b x) := by
    intro v v' h1 h2
    apply hxdep
    · change v q.axis / (b : ℤ) = v' q.axis / (b : ℤ)
      rw [h1]
    · change v r.axis / (b : ℤ) = v' r.axis / (b : ℤ)
      rw [h2]
  -- the coarse value at the origin is `a₀`
  have hcoarse : nestedRule (pre ++ q :: (mid ++ r :: post)) x 0 ≤ a₀ := by
    rw [hF x hxdep, step_of_isMax hq]
    refine Finset.sup'_le _ _ fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [step_of_isMin hr]
    have hval : ∀ j, (0 + Pi.single q.axis i + Pi.single r.axis j : ι → ℤ) q.axis = i ∧
        (0 + Pi.single q.axis i + Pi.single r.axis j : ι → ℤ) r.axis = j := by
      intro j
      rw [single_ne hqr, single_self, single_self, single_ne (Ne.symm hqr)]
      simp
    rcases eq_or_lt_of_le hi.1 with h1 | h1
    · refine (Finset.inf'_le _ (b := r.lo) (Finset.mem_Icc.2 ⟨le_rfl, r.lo_le_hi⟩)).trans ?_
      rw [hx]
      dsimp only
      rw [(hval _).1, (hval _).2, ite_eq_left (Or.inl ⟨h1.symm, rfl⟩)]
    · refine (Finset.inf'_le _ (b := r.hi) (Finset.mem_Icc.2 ⟨r.lo_le_hi, le_rfl⟩)).trans ?_
      rw [hx]
      dsimp only
      rw [(hval _).1, (hval _).2, ite_eq_left (Or.inr ⟨h1, rfl⟩)]
  -- the maximizer waits one step short of the boundary
  have hfine : ∀ t : ℕ, ∀ w : ι → ℤ, w q.axis = b * q.lo + b - 1 - (t + 1 : ℕ) * q.lo →
      a₁ ≤ (nestedRule (pre ++ q :: (mid ++ r :: post)))^[t + 1] (inflate b x) w ∧
      Dep q.axis r.axis
        ((nestedRule (pre ++ q :: (mid ++ r :: post)))^[t + 1] (inflate b x)) := by
    intro t
    induction t with
    | zero =>
      intro w hw
      rw [zero_add, Function.iterate_one, hF _ hIdep]
      refine ⟨?_, (hIdep.step r).step q⟩
      rw [zero_add, Nat.cast_one, one_mul] at hw
      have hval : ∀ i j, (w + Pi.single q.axis i + Pi.single r.axis j : ι → ℤ) q.axis =
          w q.axis + i ∧ (w + Pi.single q.axis i + Pi.single r.axis j : ι → ℤ) r.axis =
          w r.axis + j := by
        intro i j
        rw [single_ne hqr, single_self, single_self, single_ne (Ne.symm hqr)]
        exact ⟨rfl, rfl⟩
      rw [step_of_isMax hq]
      by_cases hc : b * (r.lo + 1) ≤ w r.axis + r.lo
      · refine Finset.le_sup'_of_le _ (b := q.lo) (Finset.mem_Icc.2 ⟨le_rfl, q.lo_le_hi⟩) ?_
        rw [step_of_isMin hr]
        refine Finset.le_inf' _ _ fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have h1 : (w q.axis + q.lo) / (b : ℤ) = q.lo := by
          rw [Int.ediv_eq_iff_of_pos hb0]
          constructor <;> linarith
        have h2 : r.lo + 1 ≤ (w r.axis + j) / (b : ℤ) := by
          rw [Int.le_ediv_iff_mul_le hb0]
          linarith
        obtain ⟨hz1, hz2⟩ := hval q.lo j
        generalize w + Pi.single q.axis q.lo + Pi.single r.axis j = z at hz1 hz2 ⊢
        rw [inflate, hx]
        change a₁ ≤ ite (z q.axis / (b : ℤ) = q.lo ∧ z r.axis / (b : ℤ) = r.lo ∨
          q.lo < z q.axis / (b : ℤ) ∧ z r.axis / (b : ℤ) = r.hi) a₀ a₁
        rw [hz1, hz2, h1, ite_eq_right]
        rintro (h3 | h3)
        · omega
        · omega
      · refine Finset.le_sup'_of_le _ (b := q.lo + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
        rw [step_of_isMin hr]
        refine Finset.le_inf' _ _ fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have h1 : (w q.axis + (q.lo + 1)) / (b : ℤ) = q.lo + 1 := by
          rw [Int.ediv_eq_iff_of_pos hb0]
          constructor <;> linarith
        have h2 : (w r.axis + j) / (b : ℤ) < r.hi := by
          rw [Int.ediv_lt_iff_lt_mul hb0]
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ b - 2 by omega)
            (show (0 : ℤ) ≤ r.hi - r.lo - 2 by omega)]
        obtain ⟨hz1, hz2⟩ := hval (q.lo + 1) j
        generalize w + Pi.single q.axis (q.lo + 1) + Pi.single r.axis j = z at hz1 hz2 ⊢
        rw [inflate, hx]
        change a₁ ≤ ite (z q.axis / (b : ℤ) = q.lo ∧ z r.axis / (b : ℤ) = r.lo ∨
          q.lo < z q.axis / (b : ℤ) ∧ z r.axis / (b : ℤ) = r.hi) a₀ a₁
        rw [hz1, hz2, h1, ite_eq_right]
        rintro (h3 | h3)
        · omega
        · omega
    | succ t ih =>
      intro w hw
      have hdep := (ih (Function.update w q.axis (b * q.lo + b - 1 - (t + 1 : ℕ) * q.lo))
        (by rw [Function.update_self])).2
      rw [Function.iterate_succ_apply', hF _ hdep]
      refine ⟨?_, (hdep.step r).step q⟩
      rw [step_of_isMax hq]
      refine Finset.le_sup'_of_le _ (b := q.lo) (Finset.mem_Icc.2 ⟨le_rfl, q.lo_le_hi⟩) ?_
      rw [step_of_isMin hr]
      refine Finset.le_inf' _ _ fun j hj => (ih _ ?_).1
      rw [single_ne hqr, single_self, hw]
      push_cast
      ring
  intro hlaw
  have h1 := congrFun (hlaw x) (Pi.single q.axis ((b : ℤ) - 1))
  obtain ⟨t, ht⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
  have h2 := (hfine t (Pi.single q.axis ((b : ℤ) - 1)) (by
    rw [Pi.single_eq_same, ← ht]; ring)).1
  rw [← ht, h1] at h2
  have h3 : (Pi.single q.axis ((b : ℤ) - 1) : ι → ℤ) / (b : ι → ℤ) = 0 := by
    funext k
    change (Pi.single q.axis ((b : ℤ) - 1) : ι → ℤ) k / (b : ℤ) = 0
    by_cases hk : k = q.axis
    · subst hk
      rw [Pi.single_eq_same]
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    · rw [Pi.single_eq_of_ne hk, Int.zero_ediv]
  rw [inflate, h3] at h2
  exact absurd (h2.trans hcoarse) (not_le_of_gt ha)

end Wide

private theorem scaleLaw_flip_iff [Lattice A] (qs : List (Quantifier ι)) (b : ℕ) :
    ScaleLaw (nestedRule (qs.map Quantifier.flip) : ((ι → ℤ) → Aᵒᵈ) → (ι → ℤ) → Aᵒᵈ) b ↔
      ScaleLaw (nestedRule qs : ((ι → ℤ) → A) → (ι → ℤ) → A) b := by
  rw [nestedRule_flip]
  exact Iff.rfl

private theorem not_scaleLaw_of_sublist [Lattice A] {b : ℕ} (hb : 2 ≤ b)
    {qs : List (Quantifier ι)} (hnd : (qs.map Quantifier.axis).Nodup) {q r : Quantifier ι}
    (hsub : [q, r].Sublist qs) (hqr : q.isMax ≠ r.isMax) (hq2 : q.lo < q.hi)
    (hr3 : r.lo + 2 ≤ r.hi) {a₀ a₁ : A} (ha : a₀ < a₁) :
    ¬ ScaleLaw (nestedRule qs : ((ι → ℤ) → A) → (ι → ℤ) → A) b := by
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := List.cons_sublist_iff.1 hsub
  obtain ⟨pre, m₁, rfl⟩ := List.append_of_mem h1
  obtain ⟨m₂, post, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h2)
  have hlist : pre ++ q :: m₁ ++ (m₂ ++ r :: post) = pre ++ q :: ((m₁ ++ m₂) ++ r :: post) := by
    simp
  rw [hlist] at hnd ⊢
  cases hq : q.isMax
  · rw [← scaleLaw_flip_iff]
    rw [← map_axis_flip] at hnd
    simp only [List.map_append, List.map_cons] at hnd ⊢
    have := not_scaleLaw_of_wide (A := Aᵒᵈ) hb (pre := pre.map Quantifier.flip)
      (mid := m₁.map Quantifier.flip ++ m₂.map Quantifier.flip) (post := post.map Quantifier.flip)
      (q := q.flip) (r := r.flip) (by simpa only [List.map_append, List.map_cons] using hnd)
      (by simp [Quantifier.flip, hq])
      (by
        have : r.isMax = true := by simpa [hq] using hqr.symm
        simp [Quantifier.flip, this]) hq2 hr3 (a₀ := OrderDual.toDual a₁)
      (a₁ := OrderDual.toDual a₀) (OrderDual.toDual_lt_toDual.2 ha)
    exact this
  · refine not_scaleLaw_of_wide hb hnd hq ?_ hq2 hr3 ha
    simpa [hq] using hqr.symm

omit [DecidableEq ι] in
private theorem filter_dropWhile (p : Quantifier ι → Bool) (m : Bool) (qs : List (Quantifier ι)) :
    (qs.dropWhile fun q => !p q || q.isMax == m).filter p =
      (qs.filter p).dropWhile fun q => q.isMax == m := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases hp : p q <;> cases hm : (q.isMax == m) <;>
      simp [hp, hm, ih]

/-- **Nested maxima and minima.** Let `F` be the rule `Q₁_{i₁ ∈ W₁} Q₂_{i₂ ∈ W₂} ⋯` with nonempty
finite windows along distinct axes, over any alphabet that is a lattice with at least two elements
(for instance `{0, 1}`). Delete the quantifiers with one-point windows and call the maximal initial
run of equal quantifiers the first block. At each single scale `b ≥ 2` the rule satisfies the scale
law if and only if every remaining window outside the first block has exactly two points. -/
theorem scaleLaw_nestedRule_iff [Lattice A] [Nontrivial A] {b : ℕ} (hb : 2 ≤ b)
    (qs : List (Quantifier ι)) (hqs : (qs.map Quantifier.axis).Nodup) :
    ScaleLaw (nestedRule qs : ((ι → ℤ) → A) → (ι → ℤ) → A) b ↔
      ∀ q ∈ outsideFirstBlock qs, q.hi = q.lo + 1 := by
  rw [outsideFirstBlock]
  have hact : ∀ q ∈ qs.filter fun q => q.lo < q.hi, q.lo < q.hi := fun q hq => by
    simpa using (List.mem_filter.1 hq).2
  constructor
  · intro hlaw r hr
    cases hfil : qs.filter fun q => q.lo < q.hi with
    | nil => simp [hfil] at hr
    | cons q₀ qs' =>
      rw [hfil] at hr hact
      dsimp only at hr
      by_contra hne
      have hsuf := List.dropWhile_suffix (l := q₀ :: qs') fun r => r.isMax == q₀.isMax
      have hrlt := hact r (hsuf.subset hr)
      have hr3 : r.lo + 2 ≤ r.hi := by omega
      obtain ⟨a, a', haa⟩ := exists_pair_ne A
      have ha : a ⊓ a' < a ⊔ a' := inf_lt_sup.2 haa
      have hsubl : ∀ s : List (Quantifier ι), s.Sublist (q₀ :: qs') → s.Sublist qs := fun s hs =>
        (hs.trans (by rw [← hfil]; exact List.filter_sublist))
      -- find an earlier quantifier of the other kind
      by_cases hm : r.isMax = q₀.isMax
      · cases hdw : (q₀ :: qs').dropWhile fun r => r.isMax == q₀.isMax with
        | nil => rw [hdw] at hr; simp at hr
        | cons r₀ rs =>
          have hr₀ : r₀.isMax ≠ q₀.isMax := by
            have := List.head_dropWhile_not (fun r => r.isMax == q₀.isMax) (l := q₀ :: qs')
              (by rw [hdw]; simp)
            simpa [hdw] using this
          rw [hdw] at hr hsuf
          have hrs : r ∈ rs := (List.mem_cons.1 hr).resolve_left (by
            rintro rfl
            exact hr₀ hm)
          refine not_scaleLaw_of_sublist hb hqs (hsubl [r₀, r] ?_) (by rw [hm]; exact hr₀)
            (hact r₀ (hsuf.subset List.mem_cons_self)) hr3 ha hlaw
          exact ((List.singleton_sublist.2 hrs).cons_cons r₀).trans hsuf.sublist
      · have hrs : r ∈ qs' := (List.mem_cons.1 (hsuf.subset hr)).resolve_left (by
          rintro rfl
          exact hm rfl)
        exact not_scaleLaw_of_sublist hb hqs (hsubl [q₀, r]
          ((List.singleton_sublist.2 hrs).cons_cons q₀)) (Ne.symm hm)
          (hact q₀ List.mem_cons_self) hr3 ha hlaw
  · intro h
    obtain ⟨m, hm⟩ : ∃ m : Bool, ∀ q ∈ (qs.filter fun q => q.lo < q.hi).dropWhile
        (fun r => r.isMax == m), q.hi = q.lo + 1 := by
      cases hfil : qs.filter fun q => q.lo < q.hi with
      | nil => exact ⟨true, by simp⟩
      | cons q₀ qs' =>
        rw [hfil] at h
        exact ⟨q₀.isMax, h⟩
    set P : Quantifier ι → Bool := fun q => !decide (q.lo < q.hi) || q.isMax == m with hP
    have hsplit : qs.takeWhile P ++ qs.dropWhile P = qs := List.takeWhile_append_dropWhile
    have hpre : ∀ q ∈ qs.takeWhile P, q.hi = q.lo ∨ q.isMax = m := by
      intro q hq
      have h1 := List.mem_takeWhile_imp hq
      have h2 := q.lo_le_hi
      by_cases h3 : q.lo < q.hi
      · right; simpa [hP, h3] using h1
      · left; omega
    have hpost : ∀ q ∈ qs.dropWhile P, q.hi ≤ q.lo + 1 := by
      intro q hq
      by_cases h3 : q.lo < q.hi
      · refine le_of_eq (hm q ?_)
        rw [← filter_dropWhile (fun q => decide (q.lo < q.hi)) m qs]
        exact List.mem_filter.2 ⟨hq, by simpa using h3⟩
      · omega
    rw [← hsplit] at hqs ⊢
    cases m
    · rw [← scaleLaw_flip_iff, List.map_append]
      refine scaleLaw_of_blocks (by omega) (by rwa [← List.map_append, map_axis_flip]) ?_ ?_
      · intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact (hpre r hr).imp id fun h => by simp [Quantifier.flip, h]
      · intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact hpost r hr
    · exact scaleLaw_of_blocks (by omega) hqs hpre hpost

end D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
