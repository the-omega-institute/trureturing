/- GID: D5/S3/ObserverMemory/CellNetworks/DirectionCouplings
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/CellNetworks/DirectionCouplings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Symmetries of networks on products of cycles and lines, one coupling per direction. -/

import D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
import D5.S3.ObserverMemory.CellNetworks.HiddenRotations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int

/-!
# Networks with one coupling per direction

The cells are the points of a product of cycles and lines, and any two neighbours that differ in
the direction `e` read each other through the same permutation `s e` of the three axes. The axes
can be turned in place exactly if every direction whose coupling is a transposition is a line or a
cycle of even length. Unless a direction of length `4` occurs together with another one of length
`2` or `4`, all symmetries are determined: a cell map `x ↦ a + ε P x` combined with rotations of the
axes that depend on the cell through one sign.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv

namespace D5.S3.ObserverMemory.CellNetworks.DirectionCouplings

open Symmetries HiddenRotations
open Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

variable {ι : Type*} [DecidableEq ι]

/-- The network with direction couplings `s` on `∏ ℤ/L_e`: neighbours that differ in the direction
`e` read each other through the axis permutation `s e`. -/
noncomputable def directionNetwork [Finite ι] (L : ι → ℕ) (s : ι → Perm (ZMod 3)) :
    Network 3 (Torus L) where
  graph := torusGraph L
  locallyFinite x := by
    refine (Set.Finite.subset (Set.finite_range
      fun p : ι × Bool => if p.2 then x + unit L p.1 else x - unit L p.1) ?_).fintype
    intro y h
    obtain ⟨_, _, ⟨e, rfl⟩, h | h⟩ := (SimpleGraph.addCayley_adj' _ _ _).1 h
    · exact ⟨(e, true), h⟩
    · exact ⟨(e, false), by rw [h]; exact add_sub_cancel_right _ _⟩
  label x y := open Classical in if h : ∃ e, x e ≠ y e then s h.choose else 1

/-- The sign of the cell `x`: the product of the signs of the couplings along a path from `0` to
`x`. A direction contributes only if its coupling is a transposition. -/
def directionSign {L : ι → ℕ} [Fintype ι] (s : ι → Perm (ZMod 3)) (x : Torus L) : ℤˣ :=
  ∏ e, Perm.sign (s e) ^ (x e).val

omit [DecidableEq ι] in
/-- The permutation `P` of the directions is compatible with the lengths and with the couplings,
with shift `δ`: it preserves the lengths and the even couplings, and it multiplies all
transpositions by the same rotation. -/
structure IsCompatible (L : ι → ℕ) (s : ι → Perm (ZMod 3)) (P : Perm ι) (δ : ZMod 3) : Prop where
  /-- the lengths are preserved -/
  length : ∀ e, L (P e) = L e
  /-- the even couplings are preserved -/
  even : ∀ e, Perm.sign (s e) = 1 → s (P e) = s e
  /-- the transpositions are all multiplied by the rotation `δ` -/
  odd : ∀ e, Perm.sign (s e) = -1 → s (P e) = rotation δ * s e

variable {L : ι → ℕ}

private lemma one_ne_zero_of {n : ℕ} (h : n ≠ 1) : (1 : ZMod n) ≠ 0 := by
  intro h0
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h0
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h1
  exact h h1

private lemma adj_iff (hL : ∀ e, L e ≠ 1) (x y : Torus L) :
    (torusGraph L).Adj x y ↔ ∃ e, y = x + unit L e ∨ x = y + unit L e := by
  simp only [torusGraph, SimpleGraph.addCayley_adj', Set.exists_range_iff, ne_eq,
    and_iff_right_iff_imp, eq_comm (a := y)]
  rintro ⟨e, he⟩ rfl
  have h : unit L e = 0 := by rcases he with h | h <;> simpa using h
  exact one_ne_zero_of (hL e) (by simpa [unit] using congrFun h e)

/-- **The couplings of the network.** If the direction `e` does not have length `1`, neighbours that
differ by a step in this direction read each other, in both orders, through the coupling `s e`. -/
theorem label_step [Finite ι] (s : ι → Perm (ZMod 3)) (x : Torus L) {e : ι} (he : L e ≠ 1) :
    (directionNetwork L s).label x (x + unit L e) = s e ∧
      (directionNetwork L s).label (x + unit L e) x = s e := by
  have h1 : unit L e e ≠ 0 := by simpa [unit] using one_ne_zero_of he
  have hf : ∀ f, f ≠ e → unit L e f = 0 := fun f hf => Pi.single_eq_of_ne hf 1
  have hex : ∃ f, x f ≠ (x + unit L e) f := ⟨e, by simpa using h1⟩
  have hex' : ∃ f, (x + unit L e) f ≠ x f := ⟨e, by simpa using h1⟩
  constructor
  · simp only [directionNetwork]
    rw [dite_eq_left hex]
    congr 1
    by_contra hne
    exact hex.choose_spec (by simp [hf _ hne])
  · simp only [directionNetwork]
    rw [dite_eq_left hex']
    congr 1
    by_contra hne
    exact hex'.choose_spec (by simp [hf _ hne])

/-! ## Turning the axes in place -/

private lemma neg_one_pow_val_succ {n : ℕ} (hn : Even n) (z : ZMod n) :
    (-1 : ℤˣ) ^ (z + 1).val = -(-1) ^ z.val := by
  have key : Even (z + 1).val ↔ ¬ Even z.val := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h : ∀ w : ℤ, Even (w + 1).natAbs ↔ ¬ Even w.natAbs := fun w => by
        rw [Int.natAbs_even, Int.natAbs_even, Int.even_add_one]
      exact h z
    · have : NeZero n := ⟨hpos.ne'⟩
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Even.mod_even_iff hn,
        Nat.even_add_one]
  by_cases h : Even z.val
  · rw [h.neg_one_pow, (Nat.not_even_iff_odd.1 fun h' => key.1 h' h).neg_one_pow]
  · rw [(key.2 h).neg_one_pow, (Nat.not_even_iff_odd.1 h).neg_one_pow, neg_neg]

private lemma directionSign_step [Fintype ι] {s : ι → Perm (ZMod 3)} {e : ι}
    (h : Perm.sign (s e) = -1 → Even (L e)) (x : Torus L) :
    directionSign s (x + unit L e) = Perm.sign (s e) * directionSign s x := by
  have : ∀ f, Perm.sign (s f) ^ ((x + unit L e) f).val =
      (if f = e then Perm.sign (s e) else 1) * Perm.sign (s f) ^ (x f).val := by
    intro f
    by_cases hf : f = e
    · subst hf
      rw [ite_eq_left rfl, Pi.add_apply, unit, Pi.single_eq_same]
      rcases Int.units_eq_one_or (Perm.sign (s f)) with h1 | h1
      · simp [h1]
      · rw [h1, neg_one_pow_val_succ (h h1)]; simp
    · rw [ite_eq_right hf, Pi.add_apply, unit, Pi.single_eq_of_ne hf, add_zero, one_mul]
  simp only [directionSign]
  rw [Finset.prod_congr rfl fun f _ => this f, Finset.prod_mul_distrib]
  simp

private lemma directionSign_edge [Fintype ι] (hL : ∀ e, L e ≠ 1) {s : ι → Perm (ZMod 3)}
    (h : ∀ e, Perm.sign (s e) = -1 → Even (L e)) (x y : Torus L)
    (hxy : (directionNetwork L s).graph.Adj x y) :
    directionSign s x * directionSign s y = Perm.sign ((directionNetwork L s).label x y) := by
  obtain ⟨e, rfl | rfl⟩ := (adj_iff hL x y).1 hxy
  · rw [(label_step s x (hL e)).1, directionSign_step (h e), mul_left_comm, Int.units_mul_self,
      mul_one]
  · rw [(label_step s y (hL e)).2, directionSign_step (h e), mul_assoc, Int.units_mul_self, mul_one]

private lemma even_of_balanced [Finite ι] (hL : ∀ e, L e ≠ 1) {s : ι → Perm (ZMod 3)}
    (hb : Balanced (directionNetwork L s)) (e : ι) (he : Perm.sign (s e) = -1) : Even (L e) := by
  obtain ⟨θ, hθ⟩ := (balanced_iff (directionNetwork L s)).1 hb
  have h1 : ∀ x : Torus L, θ (x + unit L e) = -θ x := by
    intro x
    have h2 := hθ x (x + unit L e) ((adj_iff hL _ _).2 ⟨e, Or.inl rfl⟩)
    rw [(label_step s x (hL e)).1, he] at h2
    rw [← one_mul (θ (x + unit L e)), ← Int.units_mul_self (θ x), mul_assoc, h2, mul_neg_one]
  have h2 : ∀ k : ℕ, θ (k • unit L e) = (-1) ^ k * θ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, h1, ih, pow_succ]; simp
  have h3 : L e • unit L e = 0 := by
    rw [unit, ← Pi.single_smul]; simp
  have h4 := h2 (L e)
  rw [h3, right_eq_mul] at h4
  rwa [neg_one_pow_eq_one_iff_even (by decide)] at h4

/-- **Turning the axes in place on products of cycles and lines.** Let no direction have length `1`.
The symmetries of the network with direction couplings `s` that move no cell are the staggered
rotations with the signs `directionSign s`, by any `a` if every direction whose coupling is a
transposition is a line or has even length, and otherwise only by `a = 0`, the identity. -/
theorem mem_hiddenSymmetries_iff [Fintype ι] (hL : ∀ e, L e ≠ 1) (s : ι → Perm (ZMod 3))
    (g : Relabelling 3 (Torus L)) :
    g ∈ hiddenSymmetries (directionNetwork L s) ↔ ∃ a : ZMod 3,
      g = staggered (directionSign s) a ∧
        (a = 0 ∨ ∀ e, Perm.sign (s e) = -1 → Even (L e)) := by
  have hc : (directionNetwork L s).graph.Connected :=
    have : Nonempty (Torus L) := ⟨0⟩
    SimpleGraph.Connected.mk fun x y => (reachable_iff x y).2 (Set.toFinite _)
  obtain ⟨h1, h2⟩ := exists_hidden_symmetry_iff (directionNetwork L s) hc
  by_cases h : ∀ e, Perm.sign (s e) = -1 → Even (L e)
  · obtain ⟨e, he⟩ := h2 _ (directionSign_edge hL h)
    constructor
    · intro hg
      refine ⟨(e.symm ⟨g, hg⟩).toAdd, ?_, Or.inr h⟩
      rw [← he, ofAdd_toAdd, MulEquiv.apply_symm_apply]
    · rintro ⟨a, rfl, -⟩
      rw [← he]
      exact (e _).2
  · have h3 : staggered (directionSign s) 0 = (1 : Relabelling 3 (Torus L)) :=
      Relabelling.ext rfl (funext fun x => by
        simp only [staggered, smul_zero]; exact Equiv.addRight_zero)
    simp only [h, or_false]
    constructor
    · intro hg
      refine ⟨0, ?_, rfl⟩
      rw [h3]
      by_contra hne
      exact h (even_of_balanced hL (h1.1 ⟨g, hg.1, hg.2, hne⟩))
    · rintro ⟨a, rfl, rfl⟩
      rw [h3]
      exact one_mem _

/-! ## All symmetries -/

private lemma edge_iff : ∀ (t t' : Perm (ZMod 3)) (a b : ZMod 3),
    rotation a * t * (rotation b)⁻¹ = t' ↔ t' = rotation (a - Perm.sign t • b) * t := by
  decide +kernel

private lemma rotation_zero_mul (t : Perm (ZMod 3)) : rotation 0 * t = t :=
  Equiv.ext fun _ => add_zero _

/-- The relabelling with the cell map `x ↦ a + ε P x` and the same rotation at all cells. -/
private def frame {s : ι → Perm (ZMod 3)} {P : Perm ι} {δ : ZMod 3} (hP : IsCompatible L s P δ)
    (ε : ι → ℤˣ) (a : Torus L) : Relabelling 3 (Torus L) :=
  ⟨affine P hP.length ε a, fun _ => rotation (2 * δ)⟩

private lemma label_affine [Finite ι] (hL : ∀ e, L e ≠ 1) (s : ι → Perm (ZMod 3)) (P : Perm ι)
    (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a x : Torus L) (e : ι) :
    (directionNetwork L s).label (affine P hP ε a x) (affine P hP ε a (x + unit L e)) = s (P e) ∧
    (directionNetwork L s).label (affine P hP ε a (x + unit L e)) (affine P hP ε a x) =
      s (P e) := by
  rw [((eq_affine_iff P hP ε a _).1 rfl).2]
  rcases Int.units_eq_one_or (ε e) with h | h
  · simpa [h] using label_step s (affine P hP ε a x) (hL (P e))
  · have := label_step s (affine P hP ε a x - unit L (P e)) (hL (P e))
    rw [sub_add_cancel] at this
    simpa [h, sub_eq_add_neg] using this.symm

private lemma frame_mem [Finite ι] (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4)
    {s : ι → Perm (ZMod 3)} {P : Perm ι} {δ : ZMod 3} (hP : IsCompatible L s P δ) (ε : ι → ℤˣ)
    (a : Torus L) : frame hP ε a ∈ (directionNetwork L s).symmetries := by
  have key : ∀ e, rotation (2 * δ) * s e * (rotation (2 * δ))⁻¹ = s (P e) := by
    intro e
    rw [edge_iff]
    rcases Int.units_eq_one_or (Perm.sign (s e)) with he | he
    · rw [hP.even e he, he, one_smul, sub_self]
      exact (rotation_zero_mul _).symm
    · rw [hP.odd e he, he]
      have : ∀ δ : ZMod 3, 2 * δ - (-1 : ℤˣ) • (2 * δ) = δ := by decide
      rw [this]
  refine (mem_symmetries_iff (directionNetwork L s) _).1.2 ⟨fun _ => ⟨_, rfl⟩,
    (automorphism_iff hL4 _).2 ⟨P, hP.length, ε, a, rfl⟩, fun x y hxy => ?_⟩
  obtain ⟨e, rfl | rfl⟩ := (adj_iff hL _ _).1 hxy
  · rw [(label_step s x (hL e)).1]
    exact (key e).trans (label_affine hL s P hP.length ε a x e).1.symm
  · rw [(label_step s y (hL e)).2]
    exact (key e).trans (label_affine hL s P hP.length ε a y e).2.symm

/-- The cell map of a symmetry comes from a compatible permutation of the directions. -/
private lemma exists_frame [Finite ι] (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4)
    {s : ι → Perm (ZMod 3)} {g : Relabelling 3 (Torus L)}
    (hg : g ∈ (directionNetwork L s).symmetries) :
    ∃ (P : Perm ι) (δ : ZMod 3) (hP : IsCompatible L s P δ) (ε : ι → ℤˣ) (a : Torus L),
      g.cells = affine P hP.length ε a := by
  obtain ⟨h0, h1, h2⟩ := (mem_symmetries_iff (directionNetwork L s) g).1.1 hg
  obtain ⟨P, hP, ε, a, hc⟩ := (automorphism_iff hL4 g.cells).1 h1
  choose α hα using h0
  -- the two orders of an edge in the direction `e`
  have key : ∀ x e, s (P e) = rotation (α x - Perm.sign (s e) • α (x + unit L e)) * s e ∧
      s (P e) = rotation (α (x + unit L e) - Perm.sign (s e) • α x) * s e := by
    intro x e
    have hadj : (directionNetwork L s).graph.Adj x (x + unit L e) :=
      (adj_iff hL _ _).2 ⟨e, Or.inl rfl⟩
    constructor
    · have := h2 _ _ hadj
      rw [hα, hα, hc, (label_affine hL s P hP ε a x e).1, (label_step s x (hL e)).1] at this
      exact (edge_iff _ _ _ _).1 this
    · have := h2 _ _ hadj.symm
      rw [hα, hα, hc, (label_affine hL s P hP ε a x e).2, (label_step s x (hL e)).2] at this
      exact (edge_iff _ _ _ _).1 this
  have inj : ∀ (t : Perm (ZMod 3)) (a b : ZMod 3), rotation a * t = rotation b * t → a = b := by
    decide +kernel
  have hodd : ∀ e, Perm.sign (s e) = -1 → ∀ x,
      s (P e) = rotation (α x + α (x + unit L e)) * s e := by
    intro e he x
    have := (key x e).1
    rwa [he, Units.neg_smul, one_smul, sub_neg_eq_add] at this
  -- the common shift of the transpositions
  obtain ⟨δ, hδ⟩ : ∃ δ : ZMod 3, ∀ e, Perm.sign (s e) = -1 → α 0 + α (0 + unit L e) = δ := by
    by_cases h : ∃ f, Perm.sign (s f) = -1
    · obtain ⟨f, hf⟩ := h
      refine ⟨α 0 + α (0 + unit L f), fun e he => ?_⟩
      have h3 := inj _ _ _ ((hodd e he 0).symm.trans (hodd e he (0 + unit L f)))
      have h4 := inj _ _ _ ((hodd f hf 0).symm.trans (hodd f hf (0 + unit L e)))
      rw [add_right_comm (0 : Torus L) (unit L e) (unit L f)] at h4
      have : ∀ p q r t : ZMod 3, p + q = r + t → p + r = q + t → p + q = p + r := by decide
      exact this _ _ _ _ h3 h4
    · exact ⟨0, fun e he => absurd ⟨e, he⟩ h⟩
  refine ⟨P, δ, ⟨hP, fun e he => ?_, fun e he => ?_⟩, ε, a, hc⟩
  · obtain ⟨h3, h4⟩ := key 0 e
    rw [he, one_smul] at h3 h4
    have h5 : ∀ p q : ZMod 3, p - q = q - p → p - q = 0 := by decide
    rw [h5 _ _ (inj _ _ _ (h3.symm.trans h4))] at h3
    exact h3.trans (rotation_zero_mul _)
  · rw [hodd e he 0, hδ e he]

/-- **The symmetry group of a direction coupling.** Let no direction have length `1`, and let no
direction of length `4` occur together with another direction of length `2` or `4`. The symmetries
of the network with direction couplings `s` on `∏ ℤ/L_e` are exactly the relabellings with a cell
map `x ↦ a + ε P x`, where `P` is compatible with the lengths and with the couplings with some
shift `δ`, and with the axis rotations by `2 δ + θ(x) b`, where `θ = directionSign s` and `b = 0`
unless every direction whose coupling is a transposition is a line or has even length. -/
theorem mem_symmetries_iff_affine [Fintype ι] (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4)
    (s : ι → Perm (ZMod 3)) (g : Relabelling 3 (Torus L)) :
    g ∈ (directionNetwork L s).symmetries ↔
      ∃ (P : Perm ι) (δ : ZMod 3) (hP : IsCompatible L s P δ) (ε : ι → ℤˣ) (a : Torus L)
        (b : ZMod 3), (b = 0 ∨ ∀ e, Perm.sign (s e) = -1 → Even (L e)) ∧
        g.cells = affine P hP.length ε a ∧
        ∀ x, g.axes x = rotation (2 * δ + directionSign s x • b) := by
  have prod : ∀ {P : Perm ι} {δ : ZMod 3} (hP : IsCompatible L s P δ) (ε : ι → ℤˣ) (a x : Torus L)
      (b : ZMod 3), (frame hP ε a * staggered (directionSign s) b).axes x =
        rotation (2 * δ + directionSign s x • b) := fun hP ε a x b => Equiv.ext fun k => by
    change k + directionSign s x • b + 2 * _ = k + (2 * _ + directionSign s x • b)
    rw [add_assoc, add_comm (directionSign s x • b)]
  constructor
  · intro hg
    obtain ⟨P, δ, hP, ε, a, hc⟩ := exists_frame hL hL4 hg
    have hh : (frame hP ε a)⁻¹ * g ∈ hiddenSymmetries (directionNetwork L s) :=
      ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (frame_mem hL hL4 hP ε a)) hg, by
        change (affine P hP.length ε a)⁻¹ * g.cells = 1
        rw [hc, inv_mul_cancel]⟩
    obtain ⟨b, hb, hb'⟩ := (mem_hiddenSymmetries_iff hL s _).1 hh
    refine ⟨P, δ, hP, ε, a, b, hb', hc, fun x => ?_⟩
    rw [← prod hP ε a x b, ← hb, mul_inv_cancel_left]
  · rintro ⟨P, δ, hP, ε, a, b, hb, hc, hα⟩
    have : g = frame hP ε a * staggered (directionSign s) b :=
      Relabelling.ext hc (funext fun x => (hα x).trans (prod hP ε a x b).symm)
    rw [this]
    exact Subgroup.mul_mem _ (frame_mem hL hL4 hP ε a)
      ((mem_hiddenSymmetries_iff hL s _).2 ⟨b, rfl, hb⟩).1

end D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
