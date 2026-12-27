/- GID: D5/S3/ObserverMemory/CellNetworks/Symmetries
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/CellNetworks/Symmetries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relabellings that commute with the tick of a network of coupled Feistel cells. -/

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

/-!
# Symmetries of a network of coupled Feistel cells

A cell holds two public words of `d` bits, a previous one `p` and a present one `n`, and a private
word `u` of `d` digits in `{0, 1, 2, 3}`; the `d` axes are read modulo `d`. In one tick the present
word becomes the previous one, the new present word is `p ⊕ F(n, u) ⊕ E`, where the doors
`F(n, u)` depend on the private word and on the present word, and the private word is turned. In a
network the field `E` of a cell is the sum of the present words of its neighbours, each read
through a permutation of the axes that belongs to the ordered edge.

A relabelling permutes the cells and permutes, at every cell, the axes. The module determines which
relabellings commute with the tick, and shows that isomorphic networks have corresponding ones.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv

namespace D5.S3.ObserverMemory.CellNetworks.Symmetries

/-! ## The cell -/

/-- A public word: one bit on every axis `k ∈ ℤ/d`. Exclusive or is addition. -/
abbrev Bits (d : ℕ) : Type := ZMod d → ZMod 2

/-- A private digit, written in binary as `(m mod 2, m div 2)`: the digits `0, 1, 2, 3` are
`(0, 0), (1, 0), (0, 1), (1, 1)`. Exclusive or is addition. -/
abbrev Digit : Type := ZMod 2 × ZMod 2

/-- A private word: one digit on every axis. -/
abbrev Word (d : ℕ) : Type := ZMod d → Digit

/-- The door of a digit, a function of two bits: the digit `0` gives `0`, `1` gives `1`, `2` gives
`x`, and `3` gives `1 - x y`. -/
def door (m : Digit) (x y : ZMod 2) : ZMod 2 :=
  if m = (0, 0) then 0 else if m = (1, 0) then 1 else if m = (0, 1) then x else 1 - x * y

/-- The turn of one digit, `0 → 1 → 3 → 0` and `2 → 2`. -/
def rot : Perm Digit where
  toFun m := (m.2 + 1, m.1 + m.2)
  invFun m := (m.1 + m.2 + 1, m.1 + 1)
  left_inv := by decide
  right_inv := by decide

variable {d : ℕ}

/-- The door output: axis `k` applies the door of the digit `u k` to the bits `n (k + 1)` and
`n (k + 2)`. -/
def doors (n : Bits d) (u : Word d) : Bits d := fun k => door (u k) (n (k + 1)) (n (k + 2))

/-- The turn of a private word: every digit is turned by `rot`. -/
def turn : Perm (Word d) := Equiv.piCongrRight fun _ => rot

/-- A cell state `(p, n, u)`. -/
@[ext] structure Cell (d : ℕ) where
  /-- the previous public word -/
  p : Bits d
  /-- the present public word -/
  n : Bits d
  /-- the private word -/
  u : Word d

private lemma bits_cancel (a b : Bits d) : a + b + b = a := by
  funext k; exact CharTwo.add_cancel_right (a k) (b k)

private lemma word_cancel (a b : Word d) : a + b + b = a := by
  have h : ∀ x y : Digit, x + y + y = x := by decide
  funext k; exact h (a k) (b k)

/-- The cell map `(p, n, u) ↦ (n, p ⊕ F(n, u) ⊕ E, R (u ⊕ Δ))` for a permutation `R` of the private
words, an external field `E` and a control `Δ`. -/
def cell (R : Perm (Word d)) (E : Bits d) (Δ : Word d) : Perm (Cell d) where
  toFun h := ⟨h.n, h.p + doors h.n h.u + E, R (h.u + Δ)⟩
  invFun h := ⟨h.n + E + doors h.p (R.symm h.u + Δ), h.p, R.symm h.u + Δ⟩
  left_inv h := by simp only [Equiv.symm_apply_apply, word_cancel, bits_cancel]
  right_inv h := by simp only [Equiv.apply_symm_apply, word_cancel, bits_cancel]

/-! ## Axis permutations -/

/-- The axis permutation `τ` moves the entry on axis `k` to axis `τ k`. It acts in this way on
public words and on private words. -/
def permute {α : Type*} (τ : Perm (ZMod d)) (b : ZMod d → α) : ZMod d → α := fun k => b (τ.symm k)

/-- An axis permutation acts on a cell state by acting on its three words. -/
def permuteCell (τ : Perm (ZMod d)) (h : Cell d) : Cell d :=
  ⟨permute τ h.p, permute τ h.n, permute τ h.u⟩

/-- The rotation `k ↦ k + a` of the axes. -/
abbrev rotation (a : ZMod d) : Perm (ZMod d) := Equiv.addRight a

section Permute
variable {α : Type*}

private lemma permute_apply (τ : Perm (ZMod d)) (b : ZMod d → α) (k : ZMod d) :
    permute τ b (τ k) = b k := by simp [permute]

private lemma permute_mul (σ τ : Perm (ZMod d)) (b : ZMod d → α) :
    permute (σ * τ) b = permute σ (permute τ b) := rfl

private lemma permute_add [Add α] (τ : Perm (ZMod d)) (b b' : ZMod d → α) :
    permute τ (b + b') = permute τ b + permute τ b' := rfl

private lemma permute_zero [Zero α] (τ : Perm (ZMod d)) :
    permute τ (0 : ZMod d → α) = 0 := rfl

private lemma permute_sum {β : Type*} [AddCommMonoid α] (τ : Perm (ZMod d)) (s : Finset β)
    (f : β → ZMod d → α) : permute τ (∑ j ∈ s, f j) = ∑ j ∈ s, permute τ (f j) := by
  funext k; simp [permute, Finset.sum_apply]

private lemma permute_single [Zero α] (τ : Perm (ZMod d)) (k : ZMod d) (x : α) :
    permute τ (Pi.single k x) = Pi.single (τ k) x := by
  funext l
  obtain ⟨m, rfl⟩ := τ.surjective l
  rw [permute_apply]
  by_cases h : m = k
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (τ.injective h'))]

end Permute

private lemma doors_permute_rotation (a : ZMod d) (n : Bits d) (u : Word d) :
    doors (permute (rotation a) n) (permute (rotation a) u) = permute (rotation a) (doors n u) := by
  funext k
  simp only [doors, permute, Equiv.addRight_symm, Equiv.coe_addRight]
  congr 2 <;> ring

/-- Only the cyclic rotations of the axes respect the doors. -/
private lemma eq_rotation_of_doors {τ : Perm (ZMod d)}
    (h : ∀ (n : Bits d) (u : Word d), doors (permute τ n) (permute τ u) = permute τ (doors n u)) :
    ∃ a, τ = rotation a := by
  have key : ∀ k, τ (k + 1) = τ k + 1 := by
    intro k
    by_contra hne
    have door_two : ∀ x y : ZMod 2, door (0, 1) x y = x := by decide
    have h1 := congrFun (h (Pi.single (k + 1) 1) (fun _ => (0, 1))) (τ k)
    rw [permute_apply, permute_single] at h1
    change door (0, 1) _ _ = door (0, 1) _ _ at h1
    rw [door_two, door_two, Pi.single_eq_of_ne (Ne.symm hne), Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have hgen : ∀ m : ℤ, τ (m : ZMod d) = τ 0 + (m : ZMod d) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => push_cast at ih ⊢; rw [key, ih, add_assoc]
    | pred i ih =>
      have h2 := key ((-(i : ℤ) - 1 : ℤ) : ZMod d)
      push_cast at ih h2 ⊢
      rw [sub_add_cancel, ih, ← sub_eq_iff_eq_add] at h2
      rw [← h2]; ring
  refine ⟨τ 0, Equiv.ext fun k => ?_⟩
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
  rw [hgen, Equiv.coe_addRight, add_comm]

/-! ## Networks -/

/-- A network of cells: a locally finite simple graph on the set `V` of cells and, for every ordered
pair of neighbours `(i, j)`, an axis permutation `label i j` through which cell `i` reads the public
word of cell `j`. The values of `label` on other pairs are never used. -/
structure Network (d : ℕ) (V : Type*) where
  /-- the adjacency -/
  graph : SimpleGraph V
  /-- every cell has finitely many neighbours -/
  locallyFinite : graph.LocallyFinite
  /-- the couplings -/
  label : V → V → Perm (ZMod d)

attribute [instance] Network.locallyFinite

variable {V : Type*}

namespace Network

/-- The field at cell `i` of a configuration `ν` of public words: the sum of the words of the
neighbours, each read through its coupling. -/
def field (N : Network d V) (ν : V → Bits d) (i : V) : Bits d :=
  ∑ j ∈ N.graph.neighborFinset i, permute (N.label i j) (ν j)

/-- One tick with the permutation `R` of the private words and the controls `c`: every cell makes
its cell map, with the field of the present public words. -/
def tick (N : Network d V) (R : Perm (Word d)) (c : V → Word d) : Perm (V → Cell d) where
  toFun W i := cell R (N.field (fun j => (W j).n) i) (c i) (W i)
  invFun W i := (cell R (N.field (fun j => (W j).p) i) (c i)).symm (W i)
  left_inv _ := funext fun _ => Equiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => Equiv.apply_symm_apply _ _

/-- One tick of the network under the controls `c`. -/
abbrev step (N : Network d V) (c : V → Word d) : Perm (V → Cell d) := N.tick turn c

end Network

/-! ## Relabellings -/

/-- A relabelling: a permutation `cells` of the cells and an axis permutation `axes i` for every
cell `i`. -/
@[ext] structure Relabelling (d : ℕ) (V : Type*) where
  /-- the permutation of the cells -/
  cells : Perm V
  /-- the axis permutation applied at each cell -/
  axes : V → Perm (ZMod d)

namespace Relabelling

/-- The relabelling of worlds: the state of cell `i`, with its axes permuted by `axes i`, is put at
cell `cells i`. -/
def world (g : Relabelling d V) (W : V → Cell d) : V → Cell d :=
  fun j => permuteCell (g.axes (g.cells.symm j)) (W (g.cells.symm j))

/-- The relabelling of configurations of words, in particular of controls. -/
def words {α : Type*} (g : Relabelling d V) (ν : V → ZMod d → α) : V → ZMod d → α :=
  fun j => permute (g.axes (g.cells.symm j)) (ν (g.cells.symm j))

/-- Relabellings form a group; the product `g * h` first applies `h` and then `g`. -/
instance : Group (Relabelling d V) where
  mul g h := ⟨g.cells * h.cells, fun i => g.axes (h.cells i) * h.axes i⟩
  one := ⟨1, fun _ => 1⟩
  inv g := ⟨g.cells⁻¹, fun i => (g.axes (g.cells⁻¹ i))⁻¹⟩
  mul_assoc a b c := Relabelling.ext (mul_assoc _ _ _) (funext fun _ => mul_assoc _ _ _)
  one_mul a := Relabelling.ext (one_mul _) (funext fun _ => one_mul _)
  mul_one a := Relabelling.ext (mul_one _) (funext fun _ => mul_one _)
  inv_mul_cancel a := Relabelling.ext (inv_mul_cancel _) (funext fun i => by
    change (a.axes (a.cells.symm (a.cells i)))⁻¹ * a.axes i = 1
    rw [Equiv.symm_apply_apply, inv_mul_cancel])

private lemma world_cells (g : Relabelling d V) (W : V → Cell d) (i : V) :
    g.world W (g.cells i) = permuteCell (g.axes i) (W i) := by simp [world]

private lemma words_cells {α : Type*} (g : Relabelling d V) (ν : V → ZMod d → α) (i : V) :
    g.words ν (g.cells i) = permute (g.axes i) (ν i) := by simp [words]

private lemma world_mul (g h : Relabelling d V) (W : V → Cell d) :
    (g * h).world W = g.world (h.world W) := by
  funext j
  obtain ⟨i, rfl⟩ := (g * h).cells.surjective j
  rw [world_cells]
  change _ = g.world (h.world W) (g.cells (h.cells i))
  rw [world_cells, world_cells]
  rfl

private lemma words_mul {α : Type*} (g h : Relabelling d V) (ν : V → ZMod d → α) :
    (g * h).words ν = g.words (h.words ν) := by
  funext j
  obtain ⟨i, rfl⟩ := (g * h).cells.surjective j
  rw [words_cells]
  change _ = g.words (h.words ν) (g.cells (h.cells i))
  rw [words_cells, words_cells]
  rfl

private lemma world_injective (g : Relabelling d V) : Function.Injective g.world := by
  intro W W' h
  have := congrArg (g⁻¹).world h
  rwa [← world_mul, ← world_mul, inv_mul_cancel] at this

end Relabelling

/-! ## The criterion -/

namespace Network

variable (N : Network d V)

/-- The symmetries of a network: the relabellings that carry the tick under every control `c` to
the tick under the relabelled control. -/
def symmetries : Subgroup (Relabelling d V) where
  carrier := {g | ∀ (c : V → Word d) W, g.world (N.step c W) = N.step (g.words c) (g.world W)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh c W
    rw [Relabelling.world_mul, hh, hg, Relabelling.world_mul, Relabelling.words_mul]
  inv_mem' := by
    intro g hg c W
    apply g.world_injective
    rw [hg, ← Relabelling.words_mul, ← Relabelling.world_mul, ← Relabelling.world_mul,
      mul_inv_cancel]
    rfl

private lemma field_single [DecidableEq V] (i j : V) (v : Bits d) [Decidable (N.graph.Adj i j)] :
    N.field (Pi.single j v) i = if N.graph.Adj i j then permute (N.label i j) v else 0 := by
  unfold field
  by_cases h : N.graph.Adj i j
  · rw [Finset.sum_eq_single j, Pi.single_eq_same, ite_eq_left h]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, permute_zero]
    · exact fun h' => absurd ((N.graph.mem_neighborFinset i j).2 h) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≠ j := by
      rintro rfl
      exact h ((N.graph.mem_neighborFinset i k).1 hk)
    rw [Pi.single_eq_of_ne hk', permute_zero]

private lemma words_single [DecidableEq V] (g : Relabelling d V) (j : V) (v : Bits d) :
    g.words (Pi.single j v) = Pi.single (g.cells j) (permute (g.axes j) v) := by
  funext l
  obtain ⟨m, rfl⟩ := g.cells.surjective l
  rw [Relabelling.words_cells]
  by_cases h : m = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (g.cells.injective h')), permute_zero]

private lemma intertwine_iff (g : Relabelling d V) (c c' : V → Word d) :
    (∀ W, g.world (N.step c W) = N.step c' (g.world W)) ↔
      c' = g.words c ∧ ∀ (ν : V → Bits d) (i : V) (u : Word d),
        permute (g.axes i) (doors (ν i) u) + permute (g.axes i) (N.field ν i) =
          doors (permute (g.axes i) (ν i)) (permute (g.axes i) u) +
            N.field (g.words ν) (g.cells i) := by
  have hn : ∀ W : V → Cell d, (fun j => (g.world W j).n) = g.words fun j => (W j).n :=
    fun W => rfl
  have key : ∀ (W : V → Cell d) (i : V), g.world (N.step c W) (g.cells i) =
      N.step c' (g.world W) (g.cells i) ↔
      (permute (g.axes i) (doors (W i).n (W i).u) +
          permute (g.axes i) (N.field (fun j => (W j).n) i) =
        doors (permute (g.axes i) (W i).n) (permute (g.axes i) (W i).u) +
          N.field (g.words fun j => (W j).n) (g.cells i)) ∧
      c' (g.cells i) = permute (g.axes i) (c i) := by
    intro W i
    rw [Relabelling.world_cells]
    simp only [step, tick, Equiv.coe_fn_mk, hn, Relabelling.world_cells, cell, permuteCell,
      Cell.mk.injEq, permute_add, true_and, add_assoc, add_right_inj]
    refine and_congr Iff.rfl ?_
    change turn (permute _ (_ + _)) = _ ↔ _
    rw [permute_add, turn.injective.eq_iff, add_right_inj, eq_comm]
  constructor
  · intro h
    have h' := fun W i => (key W i).1 (congrFun (h W) (g.cells i))
    constructor
    · funext j
      obtain ⟨i, rfl⟩ := g.cells.surjective j
      rw [Relabelling.words_cells]
      exact (h' (fun _ => ⟨0, 0, 0⟩) i).2
    · exact fun ν i u => (h' (fun j => ⟨0, ν j, u⟩) i).1
  · rintro ⟨rfl, h⟩ W
    funext j
    obtain ⟨i, rfl⟩ := g.cells.surjective j
    rw [key W i]
    exact ⟨h (fun j => (W j).n) i (W i).u, g.words_cells c i⟩

private lemma field_words (g : Relabelling d V)
    (h1 : ∀ i j, N.graph.Adj (g.cells i) (g.cells j) ↔ N.graph.Adj i j)
    (h2 : ∀ i j, N.graph.Adj i j →
      g.axes i * N.label i j * (g.axes j)⁻¹ = N.label (g.cells i) (g.cells j))
    (ν : V → Bits d) (i : V) :
    N.field (g.words ν) (g.cells i) = permute (g.axes i) (N.field ν i) := by
  unfold field
  rw [permute_sum]
  symm
  refine Finset.sum_equiv g.cells (fun j => ?_) (fun j hj => ?_)
  · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, h1]
  · rw [← h2 i j ((N.graph.mem_neighborFinset i j).1 hj), Relabelling.words_cells, ← permute_mul,
      ← permute_mul, inv_mul_cancel_right]

private lemma criterion_of_intertwine {g : Relabelling d V} {c c' : V → Word d}
    (h : ∀ W, g.world (N.step c W) = N.step c' (g.world W)) :
    (∀ i, ∃ a, g.axes i = rotation a) ∧
      (∀ i j, N.graph.Adj (g.cells i) (g.cells j) ↔ N.graph.Adj i j) ∧
      ∀ i j, N.graph.Adj i j →
        g.axes i * N.label i j * (g.axes j)⁻¹ = N.label (g.cells i) (g.cells j) := by
  classical
  replace h := ((N.intertwine_iff g c c').1 h).2
  have h0 : ∀ i, ∃ a, g.axes i = rotation a := by
    refine fun i => eq_rotation_of_doors fun n u => ?_
    have := h (Pi.single i n) i u
    rw [words_single, field_single, field_single, ite_eq_right (N.graph.loopless.irrefl _),
      ite_eq_right (N.graph.loopless.irrefl _), Pi.single_eq_same, permute_zero, add_zero,
      add_zero] at this
    exact this.symm
  have hL : ∀ i j v, permute (g.axes i) (if N.graph.Adj i j then permute (N.label i j) v else 0) =
      if N.graph.Adj (g.cells i) (g.cells j) then
        permute (N.label (g.cells i) (g.cells j)) (permute (g.axes j) v) else (0 : Bits d) := by
    intro i j v
    have := h (Pi.single j v) i 0
    obtain ⟨a, ha⟩ := h0 i
    rw [ha, doors_permute_rotation, add_right_inj, ← ha, words_single, field_single,
      field_single] at this
    exact this
  have hne : ∀ k : ZMod d, (Pi.single k 1 : Bits d) ≠ 0 := fun k hk =>
    one_ne_zero (by simpa using congrFun hk k : (1 : ZMod 2) = 0)
  have h1 : ∀ i j, N.graph.Adj (g.cells i) (g.cells j) ↔ N.graph.Adj i j := by
    intro i j
    have := hL i j (Pi.single 0 1)
    by_cases hij : N.graph.Adj i j <;> by_cases hij' : N.graph.Adj (g.cells i) (g.cells j)
    · simp [hij, hij']
    · rw [ite_eq_left hij, ite_eq_right hij', permute_single, permute_single] at this
      exact absurd this (hne _)
    · rw [ite_eq_right hij, ite_eq_left hij', permute_single, permute_single,
        permute_zero] at this
      exact absurd this.symm (hne _)
    · simp [hij, hij']
  refine ⟨h0, h1, fun i j hij => ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun k => ?_
  rw [Perm.mul_apply, Perm.mul_apply]
  have := hL i j (Pi.single k 1)
  rw [ite_eq_left hij, ite_eq_left ((h1 i j).2 hij)] at this
  simp only [permute_single] at this
  by_contra hk
  have h3 := congrFun this (g.axes i (N.label i j k))
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hk] at h3
  exact one_ne_zero h3

end Network

/-- **Which relabellings are symmetries.** A relabelling `g` is a symmetry of a network exactly if
it permutes the axes at every cell by a cyclic rotation, permutes the cells by an automorphism of
the graph, and carries every coupling `s_ij` to the coupling of the image edge, that is
`τ_i s_ij τ_j⁻¹ = s_{π i, π j}`. Moreover one pair of controls decides: `g` carries the tick under
`c` to the tick under `c'` exactly if it is a symmetry and `c'` is the relabelled control `c`. -/
theorem mem_symmetries_iff (N : Network d V) (g : Relabelling d V) :
    (g ∈ N.symmetries ↔ (∀ i, ∃ a, g.axes i = rotation a) ∧
      (∀ i j, N.graph.Adj (g.cells i) (g.cells j) ↔ N.graph.Adj i j) ∧
      ∀ i j, N.graph.Adj i j →
        g.axes i * N.label i j * (g.axes j)⁻¹ = N.label (g.cells i) (g.cells j)) ∧
    ∀ c c' : V → Word d, (∀ W, g.world (N.step c W) = N.step c' (g.world W)) ↔
      c' = g.words c ∧ g ∈ N.symmetries := by
  have back : ∀ h : (∀ i, ∃ a, g.axes i = rotation a) ∧
      (∀ i j, N.graph.Adj (g.cells i) (g.cells j) ↔ N.graph.Adj i j) ∧
      ∀ i j, N.graph.Adj i j →
        g.axes i * N.label i j * (g.axes j)⁻¹ = N.label (g.cells i) (g.cells j),
      g ∈ N.symmetries := by
    rintro ⟨h0, h1, h2⟩ c
    rw [Network.intertwine_iff]
    refine ⟨rfl, fun ν i u => ?_⟩
    obtain ⟨a, ha⟩ := h0 i
    rw [N.field_words g h1 h2, ha, doors_permute_rotation]
  refine ⟨⟨fun h => N.criterion_of_intertwine (h 0), back⟩, fun c c' => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨((N.intertwine_iff g c c').1 h).1, back (N.criterion_of_intertwine h)⟩
  · rintro ⟨rfl, h⟩
    exact h c

/-! ## Isomorphic networks -/

/-- A bijection `φ` of the cells carries relabellings to relabellings: the image of `g` moves `φ i`
to `φ (g i)` and permutes the axes at `φ i` as `g` does at `i`. -/
def transport {V' : Type*} (φ : V ≃ V') : Relabelling d V ≃* Relabelling d V' where
  toFun g := ⟨(φ.symm.trans g.cells).trans φ, fun j => g.axes (φ.symm j)⟩
  invFun g := ⟨(φ.trans g.cells).trans φ.symm, fun j => g.axes (φ j)⟩
  left_inv g := Relabelling.ext (Equiv.ext fun x => by simp) (funext fun x => by simp)
  right_inv g := Relabelling.ext (Equiv.ext fun x => by simp) (funext fun x => by simp)
  map_mul' g h := by
    refine Relabelling.ext (Equiv.ext fun x => ?_) (funext fun x => ?_)
    · change φ (g.cells (h.cells (φ.symm x))) = φ (g.cells (φ.symm (φ (h.cells (φ.symm x)))))
      rw [Equiv.symm_apply_apply]
    · change g.axes (h.cells (φ.symm x)) * h.axes (φ.symm x) =
        g.axes (φ.symm (φ (h.cells (φ.symm x)))) * h.axes (φ.symm x)
      rw [Equiv.symm_apply_apply]

/-- **Isomorphic networks have corresponding symmetries.** If a bijection `φ` of the cells preserves
the adjacency and the couplings of neighbours, then a relabelling is a symmetry of the first network
exactly if its image is a symmetry of the second. -/
theorem transport_mem_symmetries_iff {V' : Type*} (N : Network d V) (N' : Network d V')
    (φ : V ≃ V') (hadj : ∀ i j, N'.graph.Adj (φ i) (φ j) ↔ N.graph.Adj i j)
    (hlabel : ∀ i j, N.graph.Adj i j → N'.label (φ i) (φ j) = N.label i j)
    (g : Relabelling d V) : transport φ g ∈ N'.symmetries ↔ g ∈ N.symmetries := by
  have hc : ∀ i, (transport φ g).cells (φ i) = φ (g.cells i) := fun i => by simp [transport]
  have ha : ∀ i, (transport φ g).axes (φ i) = g.axes i := fun i => by simp [transport]
  rw [(mem_symmetries_iff N g).1, (mem_symmetries_iff N' _).1]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h1' : ∀ i j, N.graph.Adj (g.cells i) (g.cells j) ↔ N.graph.Adj i j := fun i j => by
      have := h1 (φ i) (φ j)
      rwa [hc, hc, hadj, hadj] at this
    refine ⟨fun i => by simpa only [ha] using h0 (φ i), h1', fun i j hij => ?_⟩
    have := h2 (φ i) (φ j) ((hadj i j).2 hij)
    rwa [ha, ha, hc, hc, hlabel i j hij, hlabel _ _ ((h1' i j).2 hij)] at this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun x => ?_, fun x y => ?_, fun x y hxy => ?_⟩
    · obtain ⟨i, rfl⟩ := φ.surjective x
      rw [ha]; exact h0 i
    · obtain ⟨i, rfl⟩ := φ.surjective x
      obtain ⟨j, rfl⟩ := φ.surjective y
      rw [hc, hc, hadj, hadj, h1]
    · obtain ⟨i, rfl⟩ := φ.surjective x
      obtain ⟨j, rfl⟩ := φ.surjective y
      have hij := (hadj i j).1 hxy
      rw [ha, ha, hc, hc, hlabel i j hij, hlabel _ _ ((h1 i j).2 hij), h2 i j hij]

end D5.S3.ObserverMemory.CellNetworks.Symmetries
