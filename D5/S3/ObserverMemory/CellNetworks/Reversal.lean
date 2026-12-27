/- GID: D5/S3/ObserverMemory/CellNetworks/Reversal
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/CellNetworks/Reversal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reversing time in cell networks turns the digits backwards and is not a relabelling. -/

import D5.S3.ObserverMemory.CellNetworks.Symmetries
import Mathlib.Tactic.Abel

/-!
# Time reversal of a network of cells

The inverse of a tick is conjugate, by an explicit involution, to a tick in which the private
digits turn the other way. Whether a public history can also be run backwards by a network whose
digits turn in the original sense is decided cell by cell, and the fields of the neighbours do not
occur in the condition. If the set of cells is not empty, the all-zero world of every network has a
public history that cannot be reversed in this way under a control that is constant in time, not
even by another network on the same cells. With controls that vary in time every sequence of public
configurations is a public history, but no sequence of controls reverses the histories of all
worlds at once.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv

namespace D5.S3.ObserverMemory.CellNetworks.Reversal

open Symmetries

variable {d : ℕ} {V : Type*}

private lemma bits_add_self (b : Bits d) : b + b = 0 :=
  funext fun k => CharTwo.add_self_eq_zero (b k)

private lemma word_add_self (w : Word d) : w + w = 0 := by
  have h : ∀ m : Digit, m + m = 0 := by decide
  exact funext fun k => h (w k)

/-! ## Time reversal is the opposite turn -/

/-- The map `(p, n, u) ↦ (p ⊕ F(n, u) ⊕ E, n, u)` at every cell, with the field `E` of the present
public words. -/
def mirror (N : Network d V) (W : V → Cell d) : V → Cell d := fun i =>
  ⟨(W i).p + doors (W i).n (W i).u + N.field (fun j => (W j).n) i, (W i).n, (W i).u⟩

/-- **Time reversal is the opposite turn of the digits.** On every network the map `mirror` is an
involution and conjugates the inverse of the tick under the control `c` to one tick in which the
private digits turn by the inverse permutation, under the control `R(c) ⊕ 1`, where `1` is the word
with all digits `1`. -/
theorem time_reversal (N : Network d V) (c : V → Word d) :
    (∀ W, mirror N (mirror N W) = W) ∧
    ∀ W, mirror N ((N.step c).symm (mirror N W)) =
      N.tick turn.symm (fun i => turn (c i) + fun _ => (1, 0)) W := by
  constructor
  · intro W
    funext i
    have h : ∀ p a b : Bits d, p + a + b + a + b = p := fun p a b => by
      calc p + a + b + a + b = p + (a + a) + (b + b) := by abel
        _ = p := by rw [bits_add_self, bits_add_self, add_zero, add_zero]
    simp only [mirror, h]
  · intro W
    funext i
    have h : ∀ n e f : Bits d, n + e + f + f + e = n := fun n e f => by
      calc n + e + f + f + e = n + (f + f) + (e + e) := by abel
        _ = n := by rw [bits_add_self, bits_add_self, add_zero, add_zero]
    have h' : ∀ u c : Word d, turn.symm u + c = turn.symm (u + (turn c + fun _ => (1, 0))) := by
      have hd : ∀ a b : Digit, rot.symm a + b = rot.symm (a + (rot b + (1, 0))) := by decide
      exact fun u c => funext fun k => hd (u k) (c k)
    simp only [mirror, Network.step, Network.tick, cell, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      h, h']

/-! ## Public histories -/

/-- The public history of the world `W` under the constant control `c`: the present public words at
the times `t ∈ ℤ`. -/
def history (N : Network d V) (c : V → Word d) (W : V → Cell d) (t : ℤ) : V → Bits d :=
  fun i => ((N.step c ^ t) W i).n

/-- One tick of a private word under the control `Δ`: `u ↦ R (u ⊕ Δ)`. -/
def turnBy (Δ : Word d) : Perm (Word d) := (Equiv.addRight Δ).trans turn

private lemma eq_zpow_of_succ {α : Type*} (f : Perm α) (X : ℤ → α)
    (h : ∀ t, X (t + 1) = f (X t)) (t : ℤ) : X t = (f ^ t) (X 0) := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih => rw [h, ih, ← Perm.mul_apply, ← zpow_one_add, add_comm]
  | pred i ih =>
    have h1 := h (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    apply f.injective
    rw [← h1, ← Perm.mul_apply, ← zpow_one_add]
    congr 2; ring

private lemma zpow_succ_apply {α : Type*} (f : Perm α) (x : α) (t : ℤ) :
    (f ^ (t + 1)) x = f ((f ^ t) x) := by
  rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]

section Histories

variable (N : Network d V)

private lemma step_zpow_u (c : V → Word d) (W : V → Cell d) (i : V) (t : ℤ) :
    ((N.step c ^ t) W i).u = (turnBy (c i) ^ t) (W i).u := by
  have := eq_zpow_of_succ (turnBy (c i)) (fun t => ((N.step c ^ t) W i).u)
    (fun t => by rw [zpow_succ_apply]; rfl) t
  simpa using this

private lemma step_zpow_p (c : V → Word d) (W : V → Cell d) (i : V) (t : ℤ) :
    ((N.step c ^ t) W i).p = history N c W (t - 1) i := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by ring⟩
  rw [zpow_succ_apply, add_sub_cancel_right]
  rfl

/-- The second-order recurrence of the public words. -/
private lemma history_succ (c : V → Word d) (W : V → Cell d) (i : V) (t : ℤ) :
    history N c W (t + 1) i = history N c W (t - 1) i +
      doors (history N c W t i) ((turnBy (c i) ^ t) (W i).u) + N.field (history N c W t) i := by
  rw [← step_zpow_p, ← step_zpow_u N c W i t]
  simp only [history]
  rw [zpow_succ_apply]
  rfl

/-- A sequence of public configurations is a public history exactly if it satisfies the recurrence
for some private words. -/
private lemma exists_history_iff (c : V → Word d) (ν : ℤ → V → Bits d) :
    (∃ W, ∀ t, history N c W t = ν t) ↔ ∀ i, ∃ u : Word d, ∀ t : ℤ,
      ν (t + 1) i = ν (t - 1) i + doors (ν t i) ((turnBy (c i) ^ t) u) + N.field (ν t) i := by
  constructor
  · rintro ⟨W, h⟩ i
    refine ⟨(W i).u, fun t => ?_⟩
    rw [← h, ← h, ← h]
    exact history_succ N c W i t
  · intro h
    choose u hu using h
    refine ⟨fun i => ⟨ν (-1) i, ν 0 i, u i⟩, fun t => ?_⟩
    have := eq_zpow_of_succ (N.step c)
      (fun t => fun i => (⟨ν (t - 1) i, ν t i, (turnBy (c i) ^ t) (u i)⟩ : Cell d)) (fun t => ?_) t
    · funext i
      have h2 := congrArg Cell.n (congrFun this i)
      simpa [history] using h2.symm
    · funext i
      ext1
      · simp only [add_sub_cancel_right]; rfl
      · exact hu i t
      · exact zpow_succ_apply _ _ _

private lemma add_shift (a b f e : Bits d) (h : b = a + f + e) : a = b + f + e := by
  subst h
  calc a = a + (f + f) + (e + e) := by rw [bits_add_self, bits_add_self, add_zero, add_zero]
    _ = a + f + e + f + e := by abel

/-- **The fields drop out of public reversal.** Let `U u = R (u ⊕ c_i)` and `U' u = R (u ⊕ c'_i)`
be the turns of the private word of the cell `i` under two constant controls. The reversed public
history of a world `W` under `c` is a public history under `c'` exactly if every cell `i` has a
private word `u'` such that `U'^(-s) u'` and `U^s u_i` give the same door output on the public word
of the cell at every time `s`. The fields do not occur in this condition. -/
theorem reversed_history_iff (c c' : V → Word d) (W : V → Cell d) :
    (∃ W', ∀ t, history N c' W' t = history N c W (-t)) ↔ ∀ i, ∃ u' : Word d, ∀ s : ℤ,
      doors (history N c W s i) ((turnBy (c' i) ^ (-s)) u') =
        doors (history N c W s i) ((turnBy (c i) ^ s) (W i).u) := by
  rw [exists_history_iff N c' fun t => history N c W (-t)]
  refine forall_congr' fun i => exists_congr fun u' => ?_
  rw [← (Equiv.neg ℤ).forall_congr_right]
  refine forall_congr' fun s => ?_
  have h := add_shift _ _ _ _ (history_succ N c W i s)
  have e1 : -(-s + 1) = s - 1 := by ring
  have e2 : -(-s - 1) = s + 1 := by ring
  simp only [Equiv.neg_apply, neg_neg, e1, e2]
  rw [h, add_left_inj, add_right_inj, eq_comm]

/-! ## The all-zero world -/

/-- The turn of one digit under the control digit `e`. -/
private def rotBy (e : Digit) : Perm Digit := (Equiv.addRight e).trans rot

private lemma turnBy_zpow_apply (Δ u : Word d) (t : ℤ) (k : ZMod d) :
    (turnBy Δ ^ t) u k = (rotBy (Δ k) ^ t) (u k) := by
  have := eq_zpow_of_succ (rotBy (Δ k)) (fun t => (turnBy Δ ^ t) u k) (fun t => by
    rw [zpow_succ_apply]; rfl) t
  simpa using this

/-- The world with all bits and digits zero. -/
def zeroWorld : V → Cell d := fun _ => ⟨0, 0, 0⟩

private lemma field_const (x : V → ZMod 2) (i : V) :
    N.field (fun j _ => x j) i = fun _ => ∑ j ∈ N.graph.neighborFinset i, x j := by
  funext k
  simp [Network.field, permute, Finset.sum_apply]

/-- The recurrence for words that are constant along the axes. -/
private lemma zero_history_step {t t' t'' : ℤ} {x y : V → ZMod 2}
    (h : (t' = t - 1 ∧ t'' = t + 1) ∨ (t' = t + 1 ∧ t'' = t - 1))
    (hx : history N 0 zeroWorld t' = fun i _ => x i)
    (hy : history N 0 zeroWorld t = fun i _ => y i) :
    history N 0 zeroWorld t'' = fun i _ =>
      x i + door ((rotBy 0 ^ t) 0) (y i) (y i) + ∑ j ∈ N.graph.neighborFinset i, y j := by
  funext i
  have h1 : history N 0 zeroWorld t'' i = history N 0 zeroWorld t' i +
      doors (history N 0 zeroWorld t i) ((turnBy 0 ^ t) 0) +
        N.field (history N 0 zeroWorld t) i := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact history_succ N 0 zeroWorld i t
    · exact add_shift _ _ _ _ (history_succ N 0 zeroWorld i t)
  rw [h1, hx, hy, field_const]
  funext k
  simp only [doors, Pi.add_apply, turnBy_zpow_apply]
  rfl

private lemma zero_history_zero : history N (0 : V → Word d) zeroWorld 0 = fun _ _ => 0 := rfl

private lemma zero_history_neg_one : history N (0 : V → Word d) zeroWorld (-1) = fun _ _ => 0 := by
  funext i
  have := step_zpow_p N 0 (zeroWorld : V → Cell d) i 0
  exact this.symm

/-- The early public words of the all-zero world: `0` at the times `-1, 0, 1`, all ones at the time
`2`, and at the times `3` and `-3` the parity of the degree and its complement. -/
private lemma zero_history_values :
    history N (0 : V → Word d) zeroWorld (-3) = (fun i _ => 1 + (N.graph.degree i : ZMod 2)) ∧
    history N (0 : V → Word d) zeroWorld (-1) = (fun _ _ => 0) ∧
    history N (0 : V → Word d) zeroWorld 0 = (fun _ _ => 0) ∧
    history N (0 : V → Word d) zeroWorld 1 = (fun _ _ => 0) ∧
    history N (0 : V → Word d) zeroWorld 2 = (fun _ _ => 1) ∧
    history N (0 : V → Word d) zeroWorld 3 = fun i _ => (N.graph.degree i : ZMod 2) := by
  have r0 : door ((rotBy 0 ^ (0 : ℤ)) 0) 0 0 = 0 := by decide
  have r1 : door ((rotBy 0 ^ (1 : ℤ)) 0) 0 0 = 1 := by decide
  have r2 : door ((rotBy 0 ^ (2 : ℤ)) 0) 1 1 = 0 := by decide
  have r3 : door ((rotBy 0 ^ (-1 : ℤ)) 0) 0 0 = 1 := by decide
  have r4 : door ((rotBy 0 ^ (-2 : ℤ)) 0) 1 1 = 1 := by decide
  have m0 := zero_history_zero (d := d) N
  have m1 := zero_history_neg_one (d := d) N
  have p1 : history N (0 : V → Word d) zeroWorld 1 = fun _ _ => 0 := by
    rw [zero_history_step N (t := 0) (Or.inl (by norm_num)) m1 m0]
    funext j _
    rw [r0, Finset.sum_const_zero, add_zero, add_zero]
  have p2 : history N (0 : V → Word d) zeroWorld 2 = fun _ _ => 1 := by
    rw [zero_history_step N (t := 1) (Or.inl (by norm_num)) m0 p1]
    funext j _
    rw [r1, Finset.sum_const_zero, add_zero, zero_add]
  have p3 : history N (0 : V → Word d) zeroWorld 3 = fun i _ => (N.graph.degree i : ZMod 2) := by
    rw [zero_history_step N (t := 2) (Or.inl (by norm_num)) p1 p2]
    funext j _
    rw [r2]; simp
  have m2 : history N (0 : V → Word d) zeroWorld (-2) = fun _ _ => 1 := by
    rw [zero_history_step N (t := -1) (Or.inr (by norm_num)) m0 m1]
    funext j _
    rw [r3, Finset.sum_const_zero, add_zero, zero_add]
  have m3 : history N (0 : V → Word d) zeroWorld (-3) =
      fun i _ => 1 + (N.graph.degree i : ZMod 2) := by
    rw [zero_history_step N (t := -2) (Or.inr (by norm_num)) m1 m2]
    funext j _
    rw [r4]; simp
  exact ⟨m3, m1, m0, p1, p2, p3⟩

/-- No digit `a` and no control digit `e` satisfy the recurrence along the reversed public words of
the all-zero world at the times `-3, …, 3`. Here `x` and `y` are the parities of the numbers of
neighbours of the cell and of its image, and `s` and `s'` are the sums of the parities over the
neighbours of the cell and over the cells whose images are neighbours of the image. -/
private lemma digit_obstruction : ∀ (a e : Digit) (x y s s' : ZMod 2), ¬
    (door ((rotBy e ^ (-0 : ℤ)) a) 0 0 + 0 = door ((rotBy 0 ^ (0 : ℤ)) 0) 0 0 + 0 ∧
    door ((rotBy e ^ (-1 : ℤ)) a) 0 0 + 0 = door ((rotBy 0 ^ (1 : ℤ)) 0) 0 0 + 0 ∧
    door ((rotBy e ^ (- -1 : ℤ)) a) 0 0 + 0 = door ((rotBy 0 ^ (-1 : ℤ)) 0) 0 0 + 0 ∧
    door ((rotBy e ^ (-2 : ℤ)) a) 1 1 + y = door ((rotBy 0 ^ (2 : ℤ)) 0) 1 1 + x ∧
    door ((rotBy e ^ (-3 : ℤ)) a) x x + s' = door ((rotBy 0 ^ (3 : ℤ)) 0) x x + s ∧
    door ((rotBy e ^ (- -3 : ℤ)) a) (1 + x) (1 + x) + (y + s') =
      door ((rotBy 0 ^ (-3 : ℤ)) 0) (1 + x) (1 + x) + (x + s)) := by
  decide +kernel

/-- **A public history that cannot be reversed.** Let the set of cells be nonempty. Reverse the
public history of the all-zero world of a network `N` under the control `0`, and relabel it by an
arbitrary permutation of the cells and arbitrary axis permutations. The result is not the public
history of any world of any network `N'` on the same cells, under any control that is constant in
time. In particular this holds for `N' = N`. -/
theorem no_reversed_history [Nonempty V] (N' : Network d V) (g : Relabelling d V)
    (c' : V → Word d) (W' : V → Cell d) :
    ∃ t, history N' c' W' t ≠ g.words (history N 0 zeroWorld (-t)) := by
  by_contra! hW'
  obtain ⟨i⟩ := ‹Nonempty V›
  have cancel : ∀ a b p q s s' : ZMod 2, a = b + p + s → b = a + q + s' → p + s = q + s' := by
    decide
  have read : ∀ t : ℤ, history N' c' W' t (g.cells i) (g.axes i 0) =
      history N 0 zeroWorld (-t) i 0 := fun t => by
    rw [hW']; simp [Relabelling.words, permute]
  -- the recurrence of `N'` on the axis `g.axes i 0` of the cell `g.cells i`
  have key : ∀ (s : ℤ) (x : V → ZMod 2), history N 0 zeroWorld s = (fun j _ => x j) →
      door ((rotBy (c' (g.cells i) (g.axes i 0)) ^ (-s)) ((W' (g.cells i)).u (g.axes i 0)))
          (x i) (x i) + ∑ j ∈ N'.graph.neighborFinset (g.cells i), x (g.cells.symm j) =
        door ((rotBy 0 ^ s) 0) (x i) (x i) + ∑ j ∈ N.graph.neighborFinset i, x j := by
    intro s x hx
    have hx' : history N' c' W' (-s) = fun j _ => x (g.cells.symm j) := by
      rw [hW', neg_neg, hx]; rfl
    have h1 := congrFun (history_succ N' c' W' (g.cells i) (-s)) (g.axes i 0)
    have h2 := congrFun (history_succ N 0 zeroWorld i s) 0
    rw [Pi.add_apply, Pi.add_apply, read, read, hx', field_const] at h1
    rw [Pi.add_apply, Pi.add_apply, hx, field_const] at h2
    simp only [doors, turnBy_zpow_apply, Equiv.symm_apply_apply] at h1 h2
    have e1 : -(-s + 1) = s - 1 := by ring
    have e2 : -(-s - 1) = s + 1 := by ring
    rw [e1, e2] at h1
    exact cancel _ _ _ _ _ _ h1 h2
  obtain ⟨m3, m1, m0, p1, p2, p3⟩ := zero_history_values (d := d) N
  have k0 := key 0 _ m0
  have k1 := key 1 _ p1
  have k1' := key (-1) _ m1
  have k2 := key 2 _ p2
  have k3 := key 3 _ p3
  have k3' := key (-3) _ m3
  simp only [Finset.sum_const_zero] at k0 k1 k1'
  simp only [Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul, mul_one] at k2 k3'
  exact digit_obstruction _ _ _ _ _ _ ⟨k0, k1, k1', k2, k3, k3'⟩

/-! ## Controls that vary in time -/

/-- **With controls that vary in time every public sequence occurs.** For every sequence `ν` of
public configurations there are controls `c t` and a trajectory of the network under them whose
present public words are `ν`. -/
theorem exists_controls (ν : ℤ → V → Bits d) :
    ∃ (c : ℤ → V → Word d) (X : ℤ → V → Cell d),
      (∀ t, X (t + 1) = N.step (c t) (X t)) ∧ ∀ t i, (X t i).n = ν t i := by
  have hdoor : ∀ x y z : ZMod 2, door (x, 0) y z = x := by decide
  let w : ℤ → V → Word d := fun t i k => ((ν (t + 1) i + ν (t - 1) i + N.field (ν t) i) k, 0)
  have hw : ∀ t i, doors (ν t i) (w t i) = ν (t + 1) i + ν (t - 1) i + N.field (ν t) i :=
    fun t i => funext fun k => hdoor _ _ _
  refine ⟨fun t i => w t i + turn.symm (w (t + 1) i),
    fun t i => ⟨ν (t - 1) i, ν t i, w t i⟩, fun t => ?_, fun t i => rfl⟩
  funext i
  have e : ∀ a b f : Bits d, a = b + (a + b + f) + f := fun a b f => by
    calc a = a + (b + b) + (f + f) := by rw [bits_add_self, bits_add_self, add_zero, add_zero]
      _ = b + (a + b + f) + f := by abel
  have e' : ∀ a b : Word d, a + (a + b) = b := fun a b => by
    rw [← add_assoc, word_add_self, zero_add]
  change (⟨ν (t + 1 - 1) i, ν (t + 1) i, w (t + 1) i⟩ : Cell d) =
    ⟨ν t i, ν (t - 1) i + doors (ν t i) (w t i) + N.field (ν t) i,
      turn (w t i + (w t i + turn.symm (w (t + 1) i)))⟩
  rw [hw, ← e, e', Equiv.apply_symm_apply, add_sub_cancel_right]

/-- A trajectory with prescribed permutations at every time and prescribed value at the time `0`. -/
private lemma exists_trajectory {α : Type*} (f : ℤ → Perm α) (x : α) :
    ∃ X : ℤ → α, X 0 = x ∧ ∀ t, X (t + 1) = f t (X t) := by
  let P : ℕ → α := fun n => Nat.rec x (fun n y => f n y) n
  let Q : ℕ → α := fun n => Nat.rec x (fun n y => (f (-(n : ℤ) - 1)).symm y) n
  have hQ : ∀ n : ℕ, f (-(n : ℤ) - 1) (Q (n + 1)) = Q n := fun n => Equiv.apply_symm_apply _ _
  let X : ℤ → α := fun t => if 0 ≤ t then P t.toNat else Q (-t).toNat
  have hX : ∀ n : ℕ, X (-(n : ℤ)) = Q n := by
    intro n
    rcases n with _ | n
    · rfl
    · have h1 : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by push_cast; omega
      simp only [X, ite_eq_right h1, neg_neg, Int.toNat_natCast]
  refine ⟨X, rfl, fun t => ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    have h1 : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have h2 : ((n : ℤ) + 1).toNat = n + 1 := by omega
    simp only [X, ite_eq_left h1, ite_eq_left ht, h2, Int.toNat_natCast, P]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = -(n : ℤ) - 1 := ⟨(-t - 1).toNat, by omega⟩
    have h1 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [sub_add_cancel, hX, ← hQ n]
    congr 1
    rw [h1, hX]

/-- The door values that the reversal of two worlds with the digits `0` and `1` would require at the
times `0` and `1`. The digits `Δ` and `e` are those of the two controls, and `a` and `b` are the
parities of the degrees. -/
private lemma uniform_obstruction : ∀ (Δ e : Digit) (a b : ZMod 2), ∃ m : Digit,
    ∀ (v u : Digit) (q : ZMod 2), m = rot (v + Δ) → 0 = q + door v 1 1 + a →
      1 = 1 + door m 0 0 + door u 0 0 → q ≠ door (rot (u + e)) 1 1 + b := by
  decide +kernel

/-- **No sequence of controls reverses all worlds.** Let `N` and `N'` be networks on the same
nonempty set of cells, let `c` and `c'` be sequences of controls, and let `g` be any relabelling,
with an arbitrary permutation of the cells and arbitrary axis permutations. Then `N` has a
trajectory `X` under the controls `c t` such that the public history of `X`, reversed and relabelled
by `g`, is not the public history of any trajectory of `N'` under the controls `c' t`. In particular
this holds for `N' = N`. -/
theorem no_uniform_reversal [Nonempty V] (N' : Network d V) (g : Relabelling d V)
    (c c' : ℤ → V → Word d) :
    ∃ X : ℤ → V → Cell d, (∀ t, X (t + 1) = N.step (c t) (X t)) ∧
      ∀ Y : ℤ → V → Cell d, (∀ t, Y (t + 1) = N'.step (c' t) (Y t)) →
        ∃ t, (fun i => (Y t i).n) ≠ g.words fun i => (X (-t) i).n := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨m, hm⟩ := uniform_obstruction (c (-1) i 0) (c' 0 (g.cells i) (g.axes i 0))
    (N.graph.degree i) (N'.graph.degree (g.cells i))
  obtain ⟨X, hX0, hX⟩ := exists_trajectory (fun t => N.step (c t))
    (fun _ => ⟨fun _ => 1, fun _ => 0, fun _ => m⟩)
  refine ⟨X, hX, fun Y hY => ?_⟩
  by_contra! H
  -- one tick, read on one axis of one cell
  have tick : ∀ (N : Network d V) (Z : ℤ → V → Cell d) (e : ℤ → V → Word d),
      (∀ t, Z (t + 1) = N.step (e t) (Z t)) →
      ∀ (t t' : ℤ) (x : ZMod 2) (j : V) (l : ZMod d), t' = t + 1 →
        (fun j => (Z t j).n) = (fun _ _ => x) → (Z t' j).p = (fun _ => x) ∧
          (Z t' j).n l = (Z t j).p l + door ((Z t j).u l) x x + N.graph.degree j * x ∧
          (Z t' j).u l = rot ((Z t j).u l + e t j l) := by
    rintro N Z e hZ t _ x j l rfl hx
    have hxj : (Z t j).n = fun _ => x := congrFun hx j
    have hf : N.field (fun j => (Z t j).n) j = fun _ => (N.graph.degree j : ZMod 2) * x := by
      rw [hx, field_const N (fun _ => x) j]
      simp
    have h : Z (t + 1) j = ⟨(Z t j).n, (Z t j).p + doors (Z t j).n (Z t j).u +
        N.field (fun j => (Z t j).n) j, turn ((Z t j).u + e t j)⟩ := by rw [hZ]; rfl
    rw [h, hf, hxj]
    exact ⟨rfl, rfl, rfl⟩
  have shift : ∀ (N : Network d V) (Z : ℤ → V → Cell d) (e : ℤ → V → Word d),
      (∀ t, Z (t + 1) = N.step (e t) (Z t)) →
      ∀ (t t' : ℤ) (j : V), t' = t + 1 → (Z t' j).p = (Z t j).n := by
    rintro N Z e hZ t _ j rfl
    rw [hZ]; rfl
  have read : ∀ t : ℤ, (Y t (g.cells i)).n (g.axes i 0) = (X (-t) i).n 0 := fun t => by
    have := congrFun (congrFun (H t) (g.cells i)) (g.axes i 0)
    simpa [Relabelling.words, permute] using this
  -- the trajectory `X` at the times `-1, 0, 1`
  have x0 : (fun j => (X 0 j).n) = fun _ _ => 0 := by rw [hX0]
  have x1 : (fun j => (X (-1) j).n) = fun _ _ => 1 := by
    funext j
    rw [← shift N X c hX (-1) 0 j rfl, hX0]
  obtain ⟨-, a1, a2⟩ := tick N X c hX (-1) 0 1 i 0 rfl x1
  obtain ⟨-, b1, -⟩ := tick N X c hX 0 1 0 i 0 rfl x0
  -- the trajectory `Y` at the times `-1, 0, 1, 2`
  have y0 : (fun j => (Y 0 j).n) = fun _ _ => 0 := by rw [H 0, neg_zero, x0]; rfl
  have y1 : (fun j => (Y 1 j).n) = fun _ _ => 1 := by rw [H 1, x1]; rfl
  obtain ⟨c0, c1, c2⟩ := tick N' Y c' hY 0 1 0 (g.cells i) (g.axes i 0) rfl y0
  obtain ⟨-, d1, -⟩ := tick N' Y c' hY 1 2 1 (g.cells i) (g.axes i 0) rfl y1
  have x1' : (X (-1) i).n 0 = 1 := congrFun (congrFun x1 i) 0
  rw [shift N' Y c' hY (-1) 0 _ rfl, read, read, neg_neg, b1, x1', hX0, mul_zero, mul_zero,
    add_zero, add_zero] at c1
  rw [hX0, mul_one, shift N X c hX (-2) (-1) i rfl] at a1
  rw [hX0] at a2
  rw [read, c0, c2, mul_one, zero_add] at d1
  exact hm _ _ _ a2 a1 c1 d1

end Histories

end D5.S3.ObserverMemory.CellNetworks.Reversal
