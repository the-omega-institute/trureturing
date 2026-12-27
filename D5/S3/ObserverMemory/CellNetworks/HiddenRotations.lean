/- GID: D5/S3/ObserverMemory/CellNetworks/HiddenRotations
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/CellNetworks/HiddenRotations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On connected cell networks axes turn in place exactly when closed walks are even. -/

import D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
import D5.S3.ObserverMemory.CellNetworks.Symmetries
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetries that turn the axes in place

A symmetry that moves no cell turns the three axes of every cell by some rotation. Along an edge
with an even coupling the two rotations agree, along an edge whose coupling is a transposition they
are inverse to each other. A connected network therefore has such a symmetry other than the
identity exactly if every closed walk passes an even number of transpositions, and then there are
three of them, the identity included, given by the signs that the walks assign to the cells. One and
the same rotation at all cells works only if there are no transpositions at all.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv SimpleGraph

namespace D5.S3.ObserverMemory.CellNetworks.HiddenRotations

open Symmetries D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion

variable {V : Type*}

/-- A network with three axes is balanced if every closed walk passes an even number of couplings
that are odd permutations of the axes, that is, transpositions. -/
def Balanced (N : Network 3 V) : Prop :=
  ∀ (i : V) (w : N.graph.Walk i i),
    Even (w.darts.countP fun e => Perm.sign (N.label e.fst e.snd) = -1)

/-- The hidden symmetries: the symmetries that move no cell. -/
def hiddenSymmetries (N : Network 3 V) : Subgroup (Relabelling 3 V) :=
  N.symmetries ⊓ (MonoidHom.mk' Relabelling.cells fun _ _ => rfl).ker

/-- The staggered rotation with signs `θ`: no cell moves, and the axes of the cell `i` turn by `a`
if `θ i = 1` and by `-a` if `θ i = -1`. -/
def staggered (θ : V → ℤˣ) (a : ZMod 3) : Relabelling 3 V :=
  ⟨1, fun i => rotation (θ i • a)⟩

section Balance

variable (N : Network 3 V)

/-- The product of the signs of the couplings along a walk. -/
private def walkSign {i j : V} (w : N.graph.Walk i j) : ℤˣ :=
  (w.darts.map fun e => Perm.sign (N.label e.fst e.snd)).prod

private lemma even_countP_iff {i j : V} (w : N.graph.Walk i j) :
    Even (w.darts.countP fun e => Perm.sign (N.label e.fst e.snd) = -1) ↔ walkSign N w = 1 := by
  have h : ∀ l : List N.graph.Dart, (l.map fun e => Perm.sign (N.label e.fst e.snd)).prod =
      (-1) ^ l.countP fun e => Perm.sign (N.label e.fst e.snd) = -1 := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.countP_cons]
      rcases Int.units_eq_one_or (Perm.sign (N.label e.fst e.snd)) with h | h <;>
        simp [h, pow_succ]
  rw [walkSign, h, neg_one_pow_eq_one_iff_even (by decide)]

private lemma walkSign_append {i j k : V} (w : N.graph.Walk i j) (w' : N.graph.Walk j k) :
    walkSign N (w.append w') = walkSign N w * walkSign N w' := by
  simp [walkSign, Walk.darts_append]

private lemma walkSign_cons {i j k : V} (h : N.graph.Adj i j) (w : N.graph.Walk j k) :
    walkSign N (.cons h w) = Perm.sign (N.label i j) * walkSign N w := by
  simp [walkSign]

private lemma walkSign_nil {i : V} : walkSign N (.nil : N.graph.Walk i i) = 1 := rfl

private lemma walkSign_snoc {i j k : V} (w : N.graph.Walk i j) (h : N.graph.Adj j k) :
    walkSign N (w.append (.cons h .nil)) = walkSign N w * Perm.sign (N.label j k) := by
  rw [walkSign_append, walkSign_cons, walkSign_nil, mul_one]

private lemma walkSign_eq {θ : V → ℤˣ}
    (hθ : ∀ i j, N.graph.Adj i j → θ i * θ j = Perm.sign (N.label i j)) {i j : V}
    (w : N.graph.Walk i j) : walkSign N w = θ i * θ j := by
  induction w with
  | nil => rw [walkSign_nil, Int.units_mul_self]
  | @cons i k j h w ih =>
    rw [walkSign_cons, ih, ← hθ _ _ h, mul_assoc, ← mul_assoc (θ k), Int.units_mul_self, one_mul]

/-- **Balance as a sign rule** (Harary). Every closed walk of a network passes an even number of
transpositions exactly if the cells carry signs `θ i` whose products `θ i θ j` are the signs of the
couplings on all ordered edges. The network may be infinite and need not be connected. This is the
case of signs in `exists_potential_iff_closed_zigzag_holonomy_eq_one`, with closed walks in place of
closed zigzags. -/
theorem balanced_iff : Balanced N ↔
    ∃ θ : V → ℤˣ, ∀ i j, N.graph.Adj i j → θ i * θ j = Perm.sign (N.label i j) := by
  simp only [Balanced, even_countP_iff]
  constructor
  · intro hb
    let _ : Quiver.{0} V := ⟨fun i j => PLift (N.graph.Adj i j)⟩
    let gain : ∀ {i j : V}, (i ⟶ j) → ℤˣ := fun {i j} _ => Perm.sign (N.label i j)
    have hsymm : ∀ i j, N.graph.Adj i j →
        Perm.sign (N.label i j) = (Perm.sign (N.label j i))⁻¹ := fun i j h => by
      have := hb i (.cons h (.cons h.symm .nil))
      rw [walkSign_cons, walkSign_cons, walkSign_nil, mul_one] at this
      exact eq_inv_of_mul_eq_one_left this
    -- every zigzag is matched by a walk with the same sign
    have hw : ∀ (r : V) {i : Quiver.Symmetrify V} (p : Quiver.Path (V := Quiver.Symmetrify V) r i),
        ∃ w : N.graph.Walk r i, walkSign N w = p.weight (signedGain gain) := by
      intro r i p
      induction p with
      | nil => exact ⟨.nil, (Quiver.Path.weight_nil _ _).symm⟩
      | cons p e ih =>
        obtain ⟨w, hw⟩ := ih
        have hc := Quiver.Path.weight_cons (signedGain gain) p e
        rcases e with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
        · refine ⟨w.append (.cons h .nil), (walkSign_snoc N w h).trans ?_⟩
          rw [hw]
          exact hc.symm
        · refine ⟨w.append (.cons h.symm .nil), (walkSign_snoc N w h.symm).trans ?_⟩
          rw [hw, hsymm _ _ h.symm]
          exact hc.symm
    obtain ⟨θ, hθ⟩ := (exists_potential_iff_closed_zigzag_holonomy_eq_one gain).2 fun i p => by
      obtain ⟨w, h⟩ := hw i p
      exact h.symm.trans (hb i w)
    exact ⟨θ, fun i j h => by rw [← Int.units_inv_eq_self (θ i)]; exact (hθ ⟨h⟩).symm⟩
  · rintro ⟨θ, hθ⟩ i w
    rw [walkSign_eq N hθ, Int.units_mul_self]

end Balance

section Hidden

variable (N : Network 3 V)

/-- Two rotations keep a coupling exactly if they agree up to the sign of the coupling. -/
private lemma rotation_mul_eq_iff : ∀ (s : Perm (ZMod 3)) (a b : ZMod 3),
    rotation a * s * (rotation b)⁻¹ = s ↔ a = Perm.sign s • b := by
  decide +kernel

/-- **When one rotation serves all cells.** Turning the axes of all cells by the same `b ≠ 0`, and
moving no cell, is a symmetry of a network exactly if every coupling between neighbours is itself a
rotation of the axes, that is, if no two neighbours read each other through a transposition. The
network need not be connected. -/
theorem uniform_rotation_mem_symmetries_iff {b : ZMod 3} (hb : b ≠ 0) :
    (⟨1, fun _ => rotation b⟩ : Relabelling 3 V) ∈ N.symmetries ↔
      ∀ i j, N.graph.Adj i j → Perm.sign (N.label i j) = 1 := by
  have key : ∀ (e : ℤˣ) (b : ZMod 3), b ≠ 0 → (b = e • b ↔ e = 1) := by decide
  rw [(mem_symmetries_iff N _).1]
  constructor
  · rintro ⟨-, -, h⟩ i j hij
    exact (key _ b hb).1 ((rotation_mul_eq_iff _ _ _).1 (h i j hij))
  · intro h
    exact ⟨fun _ => ⟨b, rfl⟩, fun _ _ => Iff.rfl, fun i j hij =>
      (rotation_mul_eq_iff _ _ _).2 ((key _ b hb).2 (h i j hij))⟩

private lemma mem_hidden_iff_exponent (g : Relabelling 3 V) :
    g ∈ hiddenSymmetries N ↔ g.cells = 1 ∧ ∃ α : V → ZMod 3, (∀ i, g.axes i = rotation (α i)) ∧
      ∀ i j, N.graph.Adj i j → α i = Perm.sign (N.label i j) • α j := by
  constructor
  · rintro ⟨hg, h1⟩
    replace h1 : g.cells = 1 := h1
    refine ⟨h1, ?_⟩
    obtain ⟨h2, _, h4⟩ := (mem_symmetries_iff N g).1.1 hg
    choose α hα using h2
    refine ⟨α, hα, fun i j h => (rotation_mul_eq_iff _ _ _).1 ?_⟩
    have := h4 i j h
    rwa [h1, hα, hα] at this
  · rintro ⟨h1, α, hα, h⟩
    refine ⟨(mem_symmetries_iff N g).1.2 ⟨fun i => ⟨α i, hα i⟩, ?_, fun i j hij => ?_⟩, h1⟩
    · simp [h1]
    · rw [h1, hα, hα]
      exact (rotation_mul_eq_iff _ _ _).2 (h i j hij)

private lemma mem_iff_staggered (hc : N.graph.Connected) {θ : V → ℤˣ}
    (hθ : ∀ i j, N.graph.Adj i j → θ i * θ j = Perm.sign (N.label i j)) (g : Relabelling 3 V) :
    g ∈ hiddenSymmetries N ↔ ∃ a, g = staggered θ a := by
  rw [mem_hidden_iff_exponent]
  constructor
  · rintro ⟨h1, α, hα, h⟩
    obtain ⟨r⟩ := hc.nonempty
    have key : ∀ i, α i = θ i • θ r • α r := by
      intro i
      obtain ⟨w⟩ := hc.preconnected i r
      induction w with
      | nil => rw [smul_smul, Int.units_mul_self, one_smul]
      | @cons i k r hik w ih =>
        rw [h i k hik, ih, ← hθ i k hik, smul_smul, mul_assoc, Int.units_mul_self, mul_one]
    exact ⟨θ r • α r, Relabelling.ext h1 (funext fun i => by rw [hα, key]; rfl)⟩
  · rintro ⟨a, rfl⟩
    refine ⟨rfl, fun i => θ i • a, fun i => rfl, fun i j h => ?_⟩
    rw [← hθ i j h, smul_smul, mul_assoc, Int.units_mul_self, mul_one]

private lemma eq_one_of_not_balanced (hc : N.graph.Connected) (hb : ¬ Balanced N)
    {g : Relabelling 3 V} (hg : g ∈ hiddenSymmetries N) : g = 1 := by
  obtain ⟨h1, α, hα, h⟩ := (mem_hidden_iff_exponent N g).1 hg
  have key : ∀ i j, α j = 0 → α i = 0 := by
    intro i j hj
    obtain ⟨w⟩ := hc.preconnected i j
    induction w with
    | nil => exact hj
    | @cons i k r hik w ih => rw [h i k hik, ih hj, smul_zero]
  by_cases h0 : ∃ r, α r = 0
  · obtain ⟨r, hr⟩ := h0
    refine Relabelling.ext h1 (funext fun i => ?_)
    rw [hα, key i r hr]
    exact Equiv.addRight_zero
  · refine absurd ((balanced_iff N).2 ⟨fun i => if α i = 1 then 1 else -1, fun i j hij => ?_⟩) hb
    have fin : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → ∀ e : ℤˣ, x = e • y →
        (if x = 1 then (1 : ℤˣ) else -1) * (if y = 1 then 1 else -1) = e := by decide
    exact fin _ _ (fun h' => h0 ⟨i, h'⟩) (fun h' => h0 ⟨j, h'⟩) _ (h i j hij)

/-- **When the axes can be turned in place.** A connected network has a symmetry other than the
identity that moves no cell exactly if every closed walk passes an even number of transpositions.
If `θ` are signs of the cells whose products are the signs of the couplings, then the symmetries
that move no cell are the staggered rotations with the signs `θ`, and they form a cyclic group of
order `3`. -/
theorem exists_hidden_symmetry_iff (hc : N.graph.Connected) :
    ((∃ g ∈ N.symmetries, g.cells = 1 ∧ g ≠ 1) ↔ Balanced N) ∧
    ∀ θ : V → ℤˣ, (∀ i j, N.graph.Adj i j → θ i * θ j = Perm.sign (N.label i j)) →
      ∃ e : Multiplicative (ZMod 3) ≃* hiddenSymmetries N,
        ∀ a : ZMod 3, (e (.ofAdd a) : Relabelling 3 V) = staggered θ a := by
  have inj : ∀ θ : V → ℤˣ, Function.Injective (staggered θ) := by
    intro θ a b h
    obtain ⟨r⟩ := hc.nonempty
    have h1 := DFunLike.congr_fun (congrFun (congrArg Relabelling.axes h) r) 0
    simp only [staggered, Equiv.coe_addRight, zero_add] at h1
    exact (smul_left_cancel_iff _).1 h1
  refine ⟨⟨?_, fun hb => ?_⟩, fun θ hθ => ?_⟩
  · rintro ⟨g, hg, h1, hne⟩
    by_contra hb
    exact hne (eq_one_of_not_balanced N hc hb ⟨hg, h1⟩)
  · obtain ⟨θ, hθ⟩ := (balanced_iff N).1 hb
    have h1 := (mem_iff_staggered N hc hθ _).2 ⟨1, rfl⟩
    refine ⟨_, h1.1, h1.2, fun h => absurd (inj θ (h.trans ?_)) (by decide : (1 : ZMod 3) ≠ 0)⟩
    refine Relabelling.ext rfl (funext fun i => ?_)
    simp only [staggered, smul_zero]
    exact Equiv.addRight_zero.symm
  · refine ⟨MulEquiv.ofBijective (MonoidHom.mk' (fun a => ⟨staggered θ a.toAdd,
      (mem_iff_staggered N hc hθ _).2 ⟨_, rfl⟩⟩) fun a b => ?_) ⟨fun a b h => ?_, ?_⟩, fun a => rfl⟩
    · refine Subtype.ext (Relabelling.ext rfl (funext fun i => Equiv.ext fun k => ?_))
      change k + θ i • (a.toAdd + b.toAdd) = k + θ i • b.toAdd + θ i • a.toAdd
      rw [smul_add, add_assoc, add_comm (θ i • a.toAdd)]
    · exact Multiplicative.toAdd.injective (inj θ (congrArg Subtype.val h))
    · rintro ⟨g, hg⟩
      obtain ⟨a, rfl⟩ := (mem_iff_staggered N hc hθ g).1 hg
      exact ⟨.ofAdd a, rfl⟩

end Hidden

end D5.S3.ObserverMemory.CellNetworks.HiddenRotations
