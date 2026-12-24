/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directed strands partition graph darts and are paired by reversal. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression

/-! # The directed strands of a simple graph

A dart with a branch tail specifies an oriented strand. Its positions end at
the first branch head. Reversing the finite segment gives the unique label of
each dart and pairs the oriented strands.
-/

open Function
open scoped Function

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (hb : Nonempty (Branch G))

/-- The dart reached after the indicated number of degree-two continuations. -/
noncomputable def atIndex (a : G.Dart) (n : ℕ) : G.Dart :=
  ((advance G)^[n]) a

@[simp] theorem atIndex_zero (a : G.Dart) : atIndex G a 0 = a := rfl

private theorem atIndex_succ (a : G.Dart) (n : ℕ) :
    atIndex G a (n + 1) = advance G (atIndex G a n) :=
  iterate_succ_apply' _ _ _

/-- The index of the first dart with a branch head. -/
noncomputable def terminal (a : G.Dart) : ℕ :=
  Nat.find (advance_hits_branch G hc hd hb a)

theorem terminal_head (a : G.Dart) :
    3 ≤ G.degree (atIndex G a (terminal G hc hd hb a)).snd :=
  Nat.find_spec (advance_hits_branch G hc hd hb a)

private theorem terminal_le {a : G.Dart} {n : ℕ}
    (h : 3 ≤ G.degree (atIndex G a n).snd) : terminal G hc hd hb a ≤ n :=
  Nat.find_min' (advance_hits_branch G hc hd hb a) h

theorem step_atIndex {a : G.Dart} {n : ℕ} (hn : n < terminal G hc hd hb a) :
    Step G (atIndex G a n) (atIndex G a (n + 1)) := by
  rw [atIndex_succ]
  apply advance_step
  have hmin := hd (atIndex G a n).snd
  have hmax := Nat.find_min (advance_hits_branch G hc hd hb a) hn
  change ¬ 3 ≤ G.degree (atIndex G a n).snd at hmax
  omega

theorem internal_tail {a : G.Dart} {n : ℕ} (hpos : 0 < n)
    (hn : n ≤ terminal G hc hd hb a) : G.degree (atIndex G a n).fst = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hs := step_atIndex G hc hd hb (a := a) (n := m) (by omega)
  rw [← hs.2.1, hs.1]

private theorem le_terminal_of_internal {a : G.Dart} {n : ℕ}
    (h : ∀ k < n, G.degree (atIndex G a k).snd = 2) :
    n ≤ terminal G hc hd hb a := by
  by_contra! hn
  have htwo := h _ hn
  have hbranch := terminal_head G hc hd hb a
  omega

/-- Reversing any prefix of a strand follows the same darts in reverse order. -/
theorem reverse_segment (a : G.Dart) {n : ℕ} (hn : n ≤ terminal G hc hd hb a)
    {k : ℕ} (hk : k ≤ n) :
    atIndex G (atIndex G a n).symm k = (atIndex G a (n - k)).symm := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atIndex_succ, ih (by omega)]
    have hs := step_atIndex G hc hd hb (a := a) (n := n - (k + 1)) (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega] at hs
    exact (hs.reverse G).advance_eq G

private theorem le_terminal_reverse_segment (a : G.Dart) {n : ℕ}
    (hn : n ≤ terminal G hc hd hb a) :
    n ≤ terminal G hc hd hb (atIndex G a n).symm := by
  apply le_terminal_of_internal
  intro k hk
  rw [reverse_segment G hc hd hb a hn (by omega : k ≤ n)]
  exact internal_tail G hc hd hb (by omega : 0 < n - k) (by omega)

private theorem terminal_reverse_segment (i : Start G) {n : ℕ}
    (hn : n ≤ terminal G hc hd hb i) :
    terminal G hc hd hb (atIndex G i n).symm = n := by
  refine le_antisymm (terminal_le G hc hd hb ?_) (le_terminal_reverse_segment G hc hd hb i hn)
  rw [reverse_segment G hc hd hb i.val hn (le_refl n), Nat.sub_self]
  exact i.property

/-- Positive length of a strand, including its terminal dart. -/
noncomputable def length (i : Start G) : ℕ :=
  terminal G hc hd hb i + 1

@[simp] theorem length_pos (i : Start G) : 0 < length G hc hd hb i :=
  Nat.succ_pos _

/-- The dart at the terminal position of an oriented strand. -/
noncomputable def last (i : Start G) : G.Dart :=
  atIndex G i (terminal G hc hd hb i)

/-- The reverse strand starts with the reversal of the terminal dart. -/
noncomputable def reverse (i : Start G) : Start G :=
  ⟨(last G hc hd hb i).symm, terminal_head G hc hd hb i⟩

@[simp] theorem terminal_reverse (i : Start G) :
    terminal G hc hd hb (reverse G hc hd hb i) = terminal G hc hd hb i :=
  terminal_reverse_segment G hc hd hb i le_rfl

@[simp] theorem length_reverse (i : Start G) :
    length G hc hd hb (reverse G hc hd hb i) = length G hc hd hb i := by
  simp [length]

/-- The strand reversal is an involution. -/
theorem reverse_involutive : Involutive (reverse G hc hd hb) := by
  intro i
  apply Subtype.ext
  change (atIndex G (reverse G hc hd hb i) (terminal G hc hd hb (reverse G hc hd hb i))).symm =
    i.val
  rw [terminal_reverse, show (reverse G hc hd hb i).val =
    (atIndex G i (terminal G hc hd hb i)).symm from rfl,
    reverse_segment G hc hd hb i.val le_rfl le_rfl, Nat.sub_self]
  exact i.val.symm_symm

/-- A directed strand differs from its reverse. Its center would otherwise
be a self-reverse dart or a step that immediately reverses a dart. -/
theorem reverse_ne (i : Start G) : reverse G hc hd hb i ≠ i := by
  intro he
  let n := terminal G hc hd hb i
  have hreflect (k : ℕ) (hk : k ≤ n) :
      atIndex G i k = (atIndex G i (n - k)).symm := by
    have hr := reverse_segment G hc hd hb i.val (n := n) le_rfl hk
    change atIndex G (reverse G hc hd hb i) k = _ at hr
    simpa only [he] using hr
  let k := n / 2
  have hk : k ≤ n := by dsimp [k]; omega
  by_cases hn : n - k = k
  · exact (atIndex G i k).symm_ne (by simpa only [hn] using (hreflect k hk).symm)
  · have hnext : n - k = k + 1 := by dsimp [k] at *; omega
    have hs := step_atIndex G hc hd hb (a := i.val) (n := k) (by omega)
    exact hs.2.2 (by simpa only [hnext, SimpleGraph.Dart.symm_symm] using
      (congrArg SimpleGraph.Dart.symm (hreflect k hk)).symm)

/-- Every graph dart has exactly one strand and one position in that strand. -/
noncomputable def label : State (length G hc hd hb) ≃ G.Dart :=
  Equiv.ofBijective (fun a => atIndex G a.1 a.2) (by
    constructor
    · rintro ⟨i, s⟩ ⟨j, t⟩ h
      change atIndex G i s = atIndex G j t at h
      have hs : s.val ≤ terminal G hc hd hb i := Nat.le_of_lt_succ s.isLt
      have ht : t.val ≤ terminal G hc hd hb j := Nat.le_of_lt_succ t.isLt
      have hn := terminal_reverse_segment G hc hd hb i hs
      rw [h, terminal_reverse_segment G hc hd hb j ht] at hn
      have hi := reverse_segment G hc hd hb i.val hs (le_refl s.val)
      have hj := reverse_segment G hc hd hb j.val ht (le_refl t.val)
      rw [Nat.sub_self] at hi hj
      rw [h, ← hn] at hi
      have hij : i = j := Subtype.ext (by
        simpa using congrArg SimpleGraph.Dart.symm (hi.symm.trans hj))
      subst j
      exact congrArg (Sigma.mk i) (Fin.ext hn.symm)
    · intro a
      let n := terminal G hc hd hb a.symm
      let i : Start G := ⟨(atIndex G a.symm n).symm, terminal_head G hc hd hb a.symm⟩
      have hi : n ≤ terminal G hc hd hb i :=
        le_terminal_reverse_segment G hc hd hb a.symm le_rfl
      refine ⟨⟨i, ⟨n, Nat.lt_succ_of_le hi⟩⟩, ?_⟩
      change atIndex G (atIndex G a.symm n).symm n = a
      rw [reverse_segment G hc hd hb a.symm le_rfl le_rfl, Nat.sub_self]
      exact a.symm_symm)

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression
