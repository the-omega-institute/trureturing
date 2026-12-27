/- GID: D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Automorphisms of finite products of cycles and lines in explicit coordinates. -/

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.Module.Basic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# Automorphisms of products of cycles and lines

The graph on `∏ ℤ/L_e`, in which two points are adjacent if they differ by one step in one
direction, is the Cartesian product of the cycles of lengths `L_e`; a direction of length `0` is
the line `ℤ`. Its obvious automorphisms are the compositions of translations, reflections of single
directions, and permutations of directions of equal length. There are no others, unless a direction
of length `4` occurs together with another direction of length `2` or `4`: a cycle of length `4` is
the product of two edges, and these can be exchanged with the edges of the other direction. The
reason is that automorphisms move parallel steps to parallel steps. This is an instance of the
theorem of Imrich and Miller on the prime factors of a Cartesian product, and it is proved here
directly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv

namespace D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

variable {ι : Type*}

/-- The product of the cycles `ℤ/L_e` over the directions `e`. A direction with `L_e = 0` is the
line `ℤ`. -/
abbrev Torus (L : ι → ℕ) : Type _ := ∀ e, ZMod (L e)

/-- One step in the direction `e`. -/
def unit [DecidableEq ι] (L : ι → ℕ) (e : ι) : Torus L := Pi.single e 1

/-- Two different points are adjacent if one arises from the other by one step in one direction. -/
def torusGraph [DecidableEq ι] (L : ι → ℕ) : SimpleGraph (Torus L) :=
  SimpleGraph.addCayley (Set.range (unit L))

/-- The map `x ↦ a + ε P x`: the coordinate `e` is multiplied by the sign `ε e` and moved to the
direction `P e`, which has the same length, and then `a` is added. -/
def affine {L : ι → ℕ} (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L) :
    Perm (Torus L) :=
  (P.piCongr fun e => (ZMod.ringEquivCongr (hP e).symm).toEquiv.trans
    (MulAction.toPerm (ε e))).trans (Equiv.addLeft a)

variable [DecidableEq ι] {L : ι → ℕ}

/-! ## Steps -/

private lemma unit_same (e : ι) : unit L e e = 1 := Pi.single_eq_same e 1

private lemma unit_of_ne {e f : ι} (h : f ≠ e) : unit L e f = 0 := Pi.single_eq_of_ne h 1

private lemma one_ne_zero_of {n : ℕ} (h : n ≠ 1) : (1 : ZMod n) ≠ 0 := by
  intro h0
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h0
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h1
  exact h h1

private lemma nsmul_unit_eq_zero (e : ι) (k : ℕ) : k • unit L e = 0 ↔ L e ∣ k := by
  rw [← ZMod.natCast_eq_zero_iff, unit, ← Pi.single_smul, nsmul_eq_mul, mul_one,
    Pi.single_eq_zero_iff]

/-- `v` is one of the two steps in the direction `e`. -/
private def IsStep (e : ι) (v : Torus L) : Prop := v = unit L e ∨ v = -unit L e

private lemma IsStep.of_ne {e f : ι} {v : Torus L} (h : IsStep e v) (hf : f ≠ e) : v f = 0 := by
  rcases h with rfl | rfl <;> simp [unit_of_ne hf]

private lemma IsStep.ne_zero {e : ι} {v : Torus L} (hL : L e ≠ 1) (h : IsStep e v) : v e ≠ 0 := by
  rcases h with rfl | rfl <;> simp [unit_same, one_ne_zero_of hL]

private lemma IsStep.neg {e : ι} {v : Torus L} (h : IsStep e v) : IsStep e (-v) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

private lemma IsStep.dir_unique {e f : ι} {v : Torus L} (hL : L e ≠ 1) (h : IsStep e v)
    (h' : IsStep f v) : e = f := by
  by_contra hne
  exact h.ne_zero hL (h'.of_ne hne)

private lemma IsStep.eq_or_neg {e : ι} {v w : Torus L} (h : IsStep e v) (h' : IsStep e w) :
    w = v ∨ w = -v := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

private lemma IsStep.ext {e : ι} {v w : Torus L} (h : IsStep e v) (h' : IsStep e w)
    (he : v e = w e) : v = w := by
  funext f
  by_cases hf : f = e
  · subst hf; exact he
  · rw [h.of_ne hf, h'.of_ne hf]

private lemma isStep_iff (e : ι) (v : Torus L) : IsStep e v ↔ ∃ ε : ℤˣ, v = ε • unit L e := by
  constructor
  · rintro (h | h)
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  · rintro ⟨ε, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

private lemma adj_iff_ne_and_step (x y : Torus L) :
    (torusGraph L).Adj x y ↔ x ≠ y ∧ ∃ e, IsStep e (y - x) := by
  have h : ∀ e, IsStep e (y - x) ↔ x + unit L e = y ∨ x = y + unit L e := fun e => by
    refine or_congr ?_ ?_
    · rw [sub_eq_iff_eq_add', eq_comm]
    · rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero, eq_comm]
  simp only [torusGraph, SimpleGraph.addCayley_adj', Set.exists_range_iff, h]

private lemma adj_iff_step (hL : ∀ e, L e ≠ 1) (x y : Torus L) :
    (torusGraph L).Adj x y ↔ ∃ e, IsStep e (y - x) := by
  rw [adj_iff_ne_and_step, and_iff_right_iff_imp]
  rintro ⟨e, he⟩ rfl
  exact he.ne_zero (hL e) (by simp)

/-! ## Paths -/

/-- **Which points are joined by a path.** Two points are joined by a path exactly if they differ
in finitely many coordinates. In particular, the graph is connected if there are finitely many
directions. -/
theorem reachable_iff (x y : Torus L) :
    (torusGraph L).Reachable x y ↔ {e | x e ≠ y e}.Finite := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => simp
    | @cons x z y hxz w ih =>
      rw [torusGraph, SimpleGraph.addCayley_adj'] at hxz
      obtain ⟨-, -, ⟨e, rfl⟩, h⟩ := hxz
      refine (ih.insert e).subset fun f hf => ?_
      by_cases hfe : f = e
      · exact Set.mem_insert_iff.2 (Or.inl hfe)
      · refine Set.mem_insert_iff.2 (Or.inr fun h' => hf ?_)
        rcases h with rfl | rfl
        · rw [← h', Pi.add_apply, unit_of_ne hfe, add_zero]
        · rw [Pi.add_apply, unit_of_ne hfe, add_zero, h']
  · intro h
    let S : AddSubgroup (Torus L) :=
      { carrier := {v | ∀ x, (torusGraph L).Reachable x (x + v)}
        zero_mem' := fun x => by rw [add_zero]
        add_mem' := fun {a b} ha hb x => by rw [← add_assoc]; exact (ha x).trans (hb _)
        neg_mem' := fun {a} ha x => by simpa using (ha (x + -a)).symm }
    have h1 : ∀ e, unit L e ∈ S := by
      intro e x
      by_cases hx : x = x + unit L e
      · rw [← hx]
      · refine SimpleGraph.Adj.reachable ?_
        rw [torusGraph, SimpleGraph.addCayley_adj']
        exact ⟨hx, _, ⟨e, rfl⟩, Or.inl rfl⟩
    have h2 : y - x = ∑ e ∈ h.toFinset, Pi.single e ((y - x) e) := by
      funext f
      rw [Finset.sum_apply, Finset.sum_pi_single]
      split_ifs with hf
      · rfl
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hf
        rw [Pi.sub_apply, hf, sub_self]
    have h3 : y - x ∈ S := by
      rw [h2]
      refine S.sum_mem fun e _ => ?_
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective ((y - x) e)
      have : (Pi.single e ((y - x) e) : Torus L) = m • unit L e := by
        rw [unit, ← Pi.single_smul, ← hm]; simp
      rw [this]
      exact S.zsmul_mem (h1 e) m
    simpa using h3 x

/-- A function that does not change under any single step is constant. -/
private lemma eq_of_step_invariant [Finite ι] {α : Type*} (f : Torus L → α)
    (h : ∀ x e, f (x + unit L e) = f x) (x y : Torus L) : f x = f y := by
  obtain ⟨w⟩ := (reachable_iff x y).2 (Set.toFinite _)
  induction w with
  | nil => rfl
  | @cons x z y hxz w ih =>
    rw [← ih]
    rw [torusGraph, SimpleGraph.addCayley_adj'] at hxz
    obtain ⟨-, -, ⟨e, rfl⟩, rfl | rfl⟩ := hxz
    · exact (h x e).symm
    · exact h z e

/-! ## The affine maps -/

omit [DecidableEq ι] in
private lemma affine_apply (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a x : Torus L)
    {e f : ι} (h : P e = f) : affine P hP ε a x f =
      a f + ε e • ZMod.ringEquivCongr ((hP e).symm.trans (congrArg L h)) (x e) := by
  subst h
  simp only [affine, Equiv.trans_apply, Equiv.coe_addLeft, Pi.add_apply]
  congr 1
  exact Equiv.piCongr_apply_apply _ _ _ _

omit [DecidableEq ι] in
private lemma affine_zero (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L) :
    affine P hP ε a 0 = a := by
  funext f
  obtain ⟨e, he⟩ := P.surjective f
  rw [affine_apply P hP ε a 0 he]; simp

private lemma affine_add_unit (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a x : Torus L)
    (e : ι) : affine P hP ε a (x + unit L e) = affine P hP ε a x + ε e • unit L (P e) := by
  funext f
  obtain ⟨e', rfl⟩ := P.surjective f
  rw [Pi.add_apply, affine_apply P hP ε a _ rfl, affine_apply P hP ε a _ rfl, Pi.add_apply,
    map_add, smul_add, add_assoc, Pi.smul_apply]
  congr 2
  by_cases h : e' = e
  · subst h
    rw [unit_same, unit_same, map_one]
  · rw [unit_of_ne h, unit_of_ne (fun h' => h (P.injective h')), map_zero, smul_zero, smul_zero]

/-- **The affine maps are the maps with constant increments.** A map from the points to the points
is `x ↦ a + ε P x` exactly if it moves `0` to `a` and every step in a direction `e` to `ε e` times
the step in the direction `P e`. In particular, such a map is a bijection. -/
theorem eq_affine_iff [Finite ι] (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L)
    (f : Torus L → Torus L) : f = affine P hP ε a ↔
      f 0 = a ∧ ∀ x e, f (x + unit L e) = f x + ε e • unit L (P e) := by
  constructor
  · rintro rfl
    exact ⟨affine_zero P hP ε a, affine_add_unit P hP ε a⟩
  · rintro ⟨rfl, h⟩
    funext x
    have := eq_of_step_invariant (fun x => f x - affine P hP ε (f 0) x) (fun x e => by
      simp only [h, affine_add_unit]; abel) x 0
    simp only [affine_zero, sub_self] at this
    exact sub_eq_zero.1 this

omit [DecidableEq ι] in
/-- **The parameters of an affine map.** Two affine maps agree exactly if their translations agree
and, for every direction of length different from `1`, the image directions agree and, unless the
length is `2`, also the signs. No other assumption on the lengths or on the set of directions is
needed. -/
theorem affine_eq_affine_iff {P P' : Perm ι} (hP : ∀ e, L (P e) = L e) (hP' : ∀ e, L (P' e) = L e)
    (ε ε' : ι → ℤˣ) (a a' : Torus L) : affine P hP ε a = affine P' hP' ε' a' ↔
      a = a' ∧ ∀ e, L e ≠ 1 → P e = P' e ∧ (L e ≠ 2 → ε e = ε' e) := by
  classical
  constructor
  · intro h
    obtain rfl : a = a' := by
      have := DFunLike.congr_fun h 0
      rwa [affine_zero, affine_zero] at this
    refine ⟨rfl, fun e he => ?_⟩
    have h1 : ε e • unit L (P e) = ε' e • unit L (P' e) := by
      have := DFunLike.congr_fun h (0 + unit L e)
      rw [affine_add_unit, affine_add_unit, affine_zero, affine_zero] at this
      exact add_left_cancel this
    have h2 : P e = P' e := ((isStep_iff _ _).2 ⟨ε e, rfl⟩).dir_unique ((hP e).trans_ne he)
      ((isStep_iff _ _).2 ⟨ε' e, h1⟩)
    refine ⟨h2, fun he2 => ?_⟩
    have two : ¬ unit L (P e) + unit L (P e) = 0 := by
      rw [← two_nsmul, nsmul_unit_eq_zero, hP e, Nat.dvd_prime Nat.prime_two]
      exact not_or.2 ⟨he, he2⟩
    rw [← h2] at h1
    rcases Int.units_eq_one_or (ε e) with h3 | h3 <;>
      rcases Int.units_eq_one_or (ε' e) with h4 | h4 <;> rw [h3, h4] at h1 ⊢
    · exact absurd (by simpa [eq_neg_iff_add_eq_zero] using h1) two
    · exact absurd (by simpa [neg_eq_iff_add_eq_zero] using h1) two
  · rintro ⟨rfl, h⟩
    refine Equiv.ext fun x => funext fun f => ?_
    obtain ⟨e, rfl⟩ := P.surjective f
    by_cases he : L e = 1
    · have : Subsingleton (ZMod (L (P e))) := by rw [hP e, he]; infer_instance
      exact Subsingleton.elim _ _
    · obtain ⟨h1, h2⟩ := h e he
      rw [affine_apply P hP ε a x rfl, affine_apply P' hP' ε' a x h1.symm]
      by_cases he2 : L e = 2
      · have key : ∀ n, n = 2 → ∀ (z : ZMod n) (η η' : ℤˣ), η • z = η' • z := by
          rintro _ rfl; decide
        rw [key _ ((hP e).trans he2) _ (ε e) (ε' e)]
      · rw [h2 he2]

/-! ## Squares -/

private lemma common_of_ne (hL : ∀ e, L e ≠ 1) {e f e' f' : ι} {v w a b : Torus L}
    (hef : e ≠ f) (hv : IsStep e v) (hw : IsStep f w) (ha : IsStep e' a) (hb : IsStep f' b)
    (h : v + a = w + b) : a = -v ∨ a = w := by
  by_cases h1 : e' = e
  · subst h1
    left
    have h2 := congrFun h f
    rw [Pi.add_apply, Pi.add_apply, hv.of_ne hef.symm, ha.of_ne hef.symm, add_zero] at h2
    have h3 : b f = -w f := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2.symm
    have h4 : f' = f := by
      by_contra hne
      rw [hb.of_ne (Ne.symm hne), eq_comm, neg_eq_zero] at h3
      exact hw.ne_zero (hL f) h3
    subst h4
    have h5 : b = -w := hb.ext hw.neg h3
    rw [h5, add_neg_cancel] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  · right
    have h2 := congrFun h e
    rw [Pi.add_apply, Pi.add_apply, ha.of_ne (Ne.symm h1), hw.of_ne hef, add_zero, zero_add] at h2
    have h4 : f' = e := by
      by_contra hne
      rw [hb.of_ne (Ne.symm hne)] at h2
      exact hv.ne_zero (hL e) h2
    subst h4
    have h5 : b = v := hb.ext hv h2.symm
    rw [h5, add_comm] at h
    exact add_right_cancel h

private lemma four_step (hL : ∀ e, L e ≠ 1) {e : ι} (hL4 : L e ≠ 4) {v : Torus L}
    (hv : IsStep e v) (h : v ≠ -v) : v + v + v ≠ -v := by
  intro h1
  have h2 : (4 : ℕ) • unit L e = 0 := by
    have : v + v + v + v = 0 := by rw [h1, neg_add_cancel]
    have h3 : (4 : ℕ) • v = 0 := by rw [← this]; abel
    rcases hv with rfl | rfl
    · exact h3
    · simpa using h3
  have h5 : L e ≤ 4 := Nat.le_of_dvd (by norm_num) ((nsmul_unit_eq_zero e 4).1 h2)
  have h4 := (nsmul_unit_eq_zero e 4).1 h2
  have h6 : L e = 2 := by
    have h7 := hL e
    have h8 := hL4
    generalize L e = n at *
    interval_cases n <;> omega
  refine h (hv.ext hv.neg ?_)
  have h7 : ∀ z : ZMod (L e), z = -z := by rw [h6]; decide
  exact h7 _

private lemma common_of_eq (hL : ∀ e, L e ≠ 1) {e e' f' : ι} (hL4 : L e ≠ 4)
    {v a b : Torus L} (hv : IsStep e v) (hne : v ≠ -v) (ha : IsStep e' a) (hb : IsStep f' b)
    (h : v + a = -v + b) : a = -v := by
  have hve : v e ≠ -v e := fun h' => hne (hv.ext hv.neg h')
  by_cases h1 : e' = e
  · subst h1
    rcases hv.eq_or_neg ha with rfl | rfl
    · exfalso
      have h2 : b = a + a + a := by rw [add_assoc, h]; abel
      by_cases h3 : f' = e'
      · subst h3
        rcases hv.eq_or_neg hb with h4 | h4
        · apply hne
          have : a + a = 0 := by
            have h5 : a + a + a = 0 + a := by rw [← h2, h4, zero_add]
            exact add_right_cancel h5
          exact eq_neg_of_add_eq_zero_left this
        · exact four_step hL hL4 hv hne (h2.symm.trans h4)
      · refine hb.ne_zero (hL f') ?_
        rw [h2]; simp [hv.of_ne h3]
    · rfl
  · exfalso
    have h2 := congrFun h e
    rw [Pi.add_apply, Pi.add_apply, ha.of_ne (Ne.symm h1), add_zero, Pi.neg_apply] at h2
    have h4 : f' = e := by
      by_contra hne'
      rw [hb.of_ne (Ne.symm hne'), add_zero] at h2
      exact hve h2
    subst h4
    have h3 := congrFun h e'
    rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, hv.of_ne h1, hb.of_ne h1, neg_zero,
      zero_add, zero_add] at h3
    exact ha.ne_zero (hL e') h3

/-! ## Automorphisms -/

private def IsAut (σ : Perm (Torus L)) : Prop :=
  ∀ x y, (torusGraph L).Adj (σ x) (σ y) ↔ (torusGraph L).Adj x y

private lemma IsAut.symm {σ : Perm (Torus L)} (h : IsAut σ) : IsAut σ.symm := fun x y => by
  rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma IsAut.step (hL : ∀ e, L e ≠ 1) {σ : Perm (Torus L)} (h : IsAut σ) (x : Torus L)
    {e : ι} {v : Torus L} (hv : IsStep e v) : ∃ f, IsStep f (σ (x + v) - σ x) := by
  rw [← adj_iff_step hL, h, adj_iff_step hL]
  exact ⟨e, by rwa [add_sub_cancel_left]⟩

/-- Two steps of different directions are not folded onto one direction. -/
private lemma IsAut.no_fold (hL : ∀ e, L e ≠ 1) {σ : Perm (Torus L)} (h : IsAut σ) (x : Torus L)
    {e f e₁ : ι} {v w v' : Torus L} (h2 : L e ≠ 2) (h4 : L e ≠ 4) (hef : e ≠ f) (hv : IsStep e v)
    (hw : IsStep f w) (hv' : IsStep e₁ v') (h1 : σ (x + v) = σ x + v')
    (h1' : σ (x + w) = σ x + -v') : False := by
  have hvv : v ≠ -v := by
    intro h0
    have h3 : (2 : ℕ) • unit L e = 0 := by
      have h5 : (2 : ℕ) • v = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.1 h0
      rcases hv with rfl | rfl
      · exact h5
      · simpa using h5
    rcases (Nat.dvd_prime Nat.prime_two).1 ((nsmul_unit_eq_zero e 2).1 h3) with h5 | h5
    · exact hL e h5
    · exact h2 h5
  obtain ⟨k, hz⟩ := h.step hL x hv.neg
  have hz0 : σ (x + -v) = σ x + (σ (x + -v) - σ x) := (add_sub_cancel _ _).symm
  by_cases hk : e₁ = k
  · subst hk
    rcases hv'.eq_or_neg hz with h3 | h3
    · rw [h3, ← h1] at hz0
      exact hvv (add_left_cancel (σ.injective hz0)).symm
    · rw [h3, ← h1'] at hz0
      have h5 : -v = w := add_left_cancel (σ.injective hz0)
      exact hef (hv.neg.dir_unique (hL e) (h5 ▸ hw))
  · obtain ⟨q, hq⟩ := σ.surjective (σ x + v' + (σ (x + -v) - σ x))
    obtain ⟨i, ha⟩ := (adj_iff_step hL (x + v) q).1 ((h _ _).1 ((adj_iff_step hL _ _).2
      ⟨k, by rw [hq, h1, add_sub_cancel_left]; exact hz⟩))
    obtain ⟨j, hb⟩ := (adj_iff_step hL (x + -v) q).1 ((h _ _).1 ((adj_iff_step hL _ _).2
      ⟨e₁, by
        have : σ q - σ (x + -v) = v' := by rw [hq]; abel
        rw [this]; exact hv'⟩))
    have h5 := common_of_eq hL h4 hv hvv ha hb (by abel)
    have h6 : q = x := by
      rw [sub_eq_iff_eq_add] at h5; rw [h5]; abel
    rw [h6, add_assoc, eq_comm, add_eq_left] at hq
    refine hk (hv'.dir_unique (hL e₁) ?_)
    have h7 := hz.neg
    rwa [neg_eq_of_add_eq_zero_left hq] at h7

private lemma IsAut.square (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4) {σ : Perm (Torus L)}
    (h : IsAut σ) (x : Torus L) {e f e₁ f₁ : ι} {v w : Torus L} (hef : e ≠ f)
    (hv : IsStep e v) (hw : IsStep f w) (hv' : IsStep e₁ (σ (x + v) - σ x))
    (hw' : IsStep f₁ (σ (x + w) - σ x)) :
    e₁ ≠ f₁ ∧ σ (x + v + w) - σ (x + v) = σ (x + w) - σ x := by
  obtain ⟨e₂, ha⟩ := h.step hL (x + v) hw
  obtain ⟨f₂, hb⟩ := h.step hL (x + w) hv
  have hsum : (σ (x + v) - σ x) + (σ (x + v + w) - σ (x + v)) =
      (σ (x + w) - σ x) + (σ (x + w + v) - σ (x + w)) := by
    rw [add_right_comm x w v]; abel
  have hvw : v ≠ w := fun h' => hef (hv.dir_unique (hL e) (h' ▸ hw))
  have hne : σ (x + v + w) - σ (x + v) ≠ -(σ (x + v) - σ x) := by
    intro h'
    have h1 : σ (x + v + w) = σ x := by
      rw [sub_eq_iff_eq_add] at h'
      rw [h']; abel
    have h2 : v + w = 0 := by
      have := σ.injective h1
      rw [add_assoc] at this
      exact add_eq_left.1 this
    exact hef (hv.neg.dir_unique (hL e) (by
      rw [neg_eq_of_add_eq_zero_right h2]; exact hw))
  have hne' : e₁ ≠ f₁ := by
    rintro rfl
    rcases hv'.eq_or_neg hw' with h' | h'
    · exact hvw (add_left_cancel (σ.injective (sub_left_injective h'))).symm
    · by_cases h4 : L e₁ = 4
      · have hv1 : σ (x + v) = σ x + (σ (x + v) - σ x) := (add_sub_cancel _ _).symm
        have hw1 : σ (x + w) = σ x + -(σ (x + v) - σ x) := by rw [← h', add_sub_cancel]
        by_cases he : L e = 4
        · exact h.no_fold hL x (hL4 e f hef he).1 (hL4 e f hef he).2 hef.symm hw hv hv'.neg hw1
            (by rw [neg_neg]; exact hv1)
        · refine h.no_fold hL x (hL4 e₁ e ?_ h4).1 he hef hv hw hv' hv1 hw1
          rintro rfl
          exact he h4
      · refine hne (common_of_eq hL h4 hv' ?_ ha hb (h' ▸ hsum))
        intro h''
        exact hvw (add_left_cancel (σ.injective (sub_left_injective (h'.trans h''.symm)))).symm
  exact ⟨hne', (common_of_ne hL hne' hv' hw' ha hb hsum).resolve_left hne⟩

private lemma IsAut.neg_step (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4) {σ : Perm (Torus L)}
    (h : IsAut σ) (x : Torus L) {e : ι} {v : Torus L} (hv : IsStep e v) :
    σ (x + -v) - σ x = -(σ (x + v) - σ x) := by
  obtain ⟨e₁, hv'⟩ := h.step hL x hv
  by_cases hvv : v = -v
  · rw [← hvv]
    by_contra hne
    obtain ⟨e₂, hu⟩ := h.symm.step hL (σ x) hv'.neg
    set u := σ.symm (σ x + -(σ (x + v) - σ x)) - σ.symm (σ x) with hu_def
    have hu' : σ (x + u) - σ x = -(σ (x + v) - σ x) := by
      rw [hu_def, Equiv.symm_apply_apply, add_sub_cancel, Equiv.apply_symm_apply,
        add_sub_cancel_left]
    by_cases he : e₂ = e
    · subst he
      rcases hv.eq_or_neg hu with h1 | h1
      · rw [h1] at hu'; exact hne hu'
      · rw [h1, ← hvv] at hu'; exact hne hu'
    · exact (h.square hL hL4 x he hu hv (hu' ▸ hv'.neg) hv').1 rfl
  · obtain ⟨f₁, hw'⟩ := h.step hL x hv.neg
    have hback : ∀ z, σ.symm (σ x + (σ (x + z) - σ x)) - σ.symm (σ x) = z := fun z => by
      rw [add_sub_cancel, Equiv.symm_apply_apply, Equiv.symm_apply_apply, add_sub_cancel_left]
    by_cases he : e₁ = f₁
    · subst he
      refine (hv'.eq_or_neg hw').resolve_left fun h' => hvv ?_
      exact (add_left_cancel (σ.injective (sub_left_injective h'))).symm
    · exact absurd rfl (h.symm.square hL hL4 (σ x) he hv' hw' ((hback v).symm ▸ hv)
        ((hback (-v)).symm ▸ hv.neg)).1

private lemma IsAut.step_const (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4) {σ : Perm (Torus L)}
    (h : IsAut σ) (x : Torus L) {e f : ι} {v w : Torus L} (hv : IsStep e v) (hw : IsStep f w) :
    σ (x + v + w) - σ (x + v) = σ (x + w) - σ x := by
  by_cases hef : e = f
  · subst hef
    have h1 : σ (x + v + -v) - σ (x + v) = -(σ (x + v) - σ x) := by
      rw [add_neg_cancel_right, neg_sub]
    rcases hv.eq_or_neg hw with rfl | rfl
    · rw [h.neg_step hL hL4 (x + w) hv, neg_inj] at h1
      exact h1
    · rw [h1, h.neg_step hL hL4 x hv]
  · obtain ⟨e₁, hv'⟩ := h.step hL x hv
    obtain ⟨f₁, hw'⟩ := h.step hL x hw
    exact (h.square hL hL4 x hef hv hw hv' hw').2

/-- Without directions of length `1`, an automorphism is affine: its increments are constant. -/
private lemma eq_affine_of_ne_one [Finite ι] (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4) {σ : Perm (Torus L)} (h : IsAut σ) :
    ∃ (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L),
      σ = affine P hP ε a := by
  have hu : ∀ e, IsStep e (unit L e) := fun e => Or.inl rfl
  choose p hp using fun e => h.step hL 0 (hu e)
  choose ε hε using fun e => (isStep_iff _ _).1 (hp e)
  have hinc : ∀ x e, σ (x + unit L e) - σ x = ε e • unit L (p e) := by
    intro x e
    rw [eq_of_step_invariant (fun x => σ (x + unit L e) - σ x)
      (fun x f => h.step_const hL hL4 x (hu f) (hu e)) x 0]
    exact hε e
  have hinj : Function.Injective p := by
    intro e f hef
    by_contra hne
    exact (h.square hL hL4 0 hne (hu e) (hu f) (hp e) (hp f)).1 hef
  have hlen : ∀ e, L (p e) = L e := by
    intro e
    have hk : ∀ k : ℕ, σ (k • unit L e) = σ 0 + k • ε e • unit L (p e) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, eq_add_of_sub_eq' (hinc _ _), ih, succ_nsmul, add_assoc]
    have hdvd : ∀ k : ℕ, L e ∣ k ↔ L (p e) ∣ k := by
      intro k
      rw [← nsmul_unit_eq_zero, ← nsmul_unit_eq_zero, ← σ.injective.eq_iff, hk, add_eq_left]
      rcases Int.units_eq_one_or (ε e) with h1 | h1 <;> simp [h1]
    exact Nat.dvd_antisymm ((hdvd _).1 dvd_rfl) ((hdvd _).2 dvd_rfl)
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj), hlen, ε, σ 0,
    Equiv.coe_inj.1 ((eq_affine_iff _ _ _ _ _).2
      ⟨rfl, fun x e => sub_eq_iff_eq_add'.1 (hinc x e)⟩)⟩

/-- An automorphism is affine. Directions of length `1` have no steps and are left out. -/
private lemma eq_affine_of_isAut [Finite ι] (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4)
    {σ : Perm (Torus L)} (h : IsAut σ) :
    ∃ (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L),
      σ = affine P hP ε a := by
  let L' : {e // L e ≠ 1} → ℕ := fun e => L e.1
  have triv : ∀ e, ¬ L e ≠ 1 → Subsingleton (ZMod (L e)) := fun e he => by
    rw [not_not.1 he]; infer_instance
  have unit0 : ∀ e, ¬ L e ≠ 1 → unit L e = 0 := fun e he => funext fun f => by
    by_cases hf : f = e
    · subst hf; exact (triv f he).elim _ _
    · exact unit_of_ne hf
  -- the points without the trivial coordinates
  let r : Torus L ≃ Torus L' :=
    { toFun := fun x e => x e.1
      invFun := fun y e => if he : L e ≠ 1 then y ⟨e, he⟩ else 0
      left_inv := fun x => funext fun e => by
        by_cases he : L e ≠ 1
        · exact dite_eq_left he
        · exact (triv e he).elim _ _
      right_inv := fun y => funext fun e => dite_eq_left e.2 }
  have hr : ∀ x (e : {e // L e ≠ 1}) (η : ℤˣ), r (x + η • unit L e.1) = r x + η • unit L' e := by
    intro x e η
    funext f
    change x f.1 + η • unit L e.1 f.1 = x f.1 + η • unit L' e f
    by_cases hf : f = e
    · subst hf; rw [unit_same, unit_same]
    · rw [unit_of_ne hf, unit_of_ne fun h' => hf (Subtype.ext h')]
  have adj : ∀ x y, (torusGraph L').Adj (r x) (r y) ↔ (torusGraph L).Adj x y := by
    intro x y
    have step : ∀ (e : {e // L e ≠ 1}), IsStep e (r y - r x) ↔ IsStep e.1 (y - x) := fun e => by
      simp only [isStep_iff, sub_eq_iff_eq_add', ← hr, r.injective.eq_iff]
    rw [adj_iff_ne_and_step, adj_iff_ne_and_step, r.injective.ne_iff]
    refine and_congr_right fun hne => ⟨fun ⟨e, he⟩ => ⟨e.1, (step e).1 he⟩, fun ⟨e, he⟩ => ?_⟩
    by_cases h1 : L e ≠ 1
    · exact ⟨⟨e, h1⟩, (step ⟨e, h1⟩).2 he⟩
    · obtain ⟨η, hη⟩ := (isStep_iff _ _).1 he
      rw [unit0 e h1, smul_zero, sub_eq_zero] at hη
      exact absurd hη.symm hne
  obtain ⟨P, hP, ε, a, hσ⟩ := eq_affine_of_ne_one (L := L') (σ := (r.symm.trans σ).trans r)
    (fun e => e.2) (fun e f hef => hL4 e.1 f.1 fun h' => hef (Subtype.ext h')) fun x y => by
      change (torusGraph L').Adj (r (σ (r.symm x))) (r (σ (r.symm y))) ↔ _
      rw [adj, h, ← adj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨h0, h1⟩ := (eq_affine_iff P hP ε a _).1 (congrArg DFunLike.coe hσ)
  have hr1 : ∀ x (e : {e // L e ≠ 1}), r (x + unit L e.1) = r x + unit L' e := fun x e => by
    simpa using hr x e 1
  have hPe : ∀ e (he : L e ≠ 1), Perm.ofSubtype P e = P ⟨e, he⟩ := fun e he =>
    Perm.ofSubtype_apply_of_mem P he
  have hPe' : ∀ e, ¬ L e ≠ 1 → Perm.ofSubtype P e = e := fun e he =>
    Perm.ofSubtype_apply_of_not_mem P he
  refine ⟨Perm.ofSubtype P, fun e => ?_, fun e => if he : L e ≠ 1 then ε ⟨e, he⟩ else 1, r.symm a,
    Equiv.coe_inj.1 ((eq_affine_iff _ _ _ _ _).2 ⟨?_, fun x e => ?_⟩)⟩
  · by_cases he : L e ≠ 1
    · rw [hPe e he]; exact hP ⟨e, he⟩
    · rw [hPe' e he]
  · rw [← h0]
    change σ 0 = r.symm (r (σ (r.symm 0)))
    rw [r.symm_apply_apply, show r.symm 0 = 0 from r.symm_apply_eq.2 rfl]
  · by_cases he : L e ≠ 1
    · rw [hPe e he, dite_eq_left he]
      refine r.injective ?_
      have h2 := h1 (r x) ⟨e, he⟩
      rw [← hr1] at h2
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h2
      rw [h2, hr]
    · rw [hPe' e he, unit0 e he, smul_zero, add_zero, add_zero]

private lemma affine_isAut (P : Perm ι) (hP : ∀ e, L (P e) = L e)
    (ε : ι → ℤˣ) (a : Torus L) : IsAut (affine P hP ε a) := by
  have hs := affine_add_unit P hP ε a
  -- a step of either sign in the direction `e` moves to a step in the direction `P e`
  have fwd : ∀ x y e, IsStep e (y - x) → IsStep (P e) (affine P hP ε a y - affine P hP ε a x) := by
    have key : ∀ x e, IsStep (P e) (affine P hP ε a (x + unit L e) - affine P hP ε a x) :=
      fun x e => (isStep_iff _ _).2 ⟨ε e, by rw [hs, add_sub_cancel_left]⟩
    rintro x y e (h | h)
    · rw [eq_add_of_sub_eq' h]; exact key x e
    · have h' : x = y + unit L e := by
        rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero] at h; exact h.symm
      have := (key y e).neg
      rwa [neg_sub, ← h'] at this
  have bwd : ∀ x y e, IsStep (P e) (affine P hP ε a y - affine P hP ε a x) →
      IsStep e (y - x) := by
    intro x y e h
    obtain ⟨η, hη⟩ := (isStep_iff _ _).1 h
    have hz : IsStep e ((x + (η * ε e) • unit L e) - x) :=
      (isStep_iff _ _).2 ⟨η * ε e, add_sub_cancel_left _ _⟩
    have h1 : affine P hP ε a (x + (η * ε e) • unit L e) - affine P hP ε a x =
        η • unit L (P e) := by
      rcases Int.units_eq_one_or (η * ε e) with h2 | h2
      · rw [h2, one_smul, hs, add_sub_cancel_left]
        rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h2
        rw [h2]
      · have h3 := hs (x + (η * ε e) • unit L e) e
        have h4 : x + (η * ε e) • unit L e + unit L e = x := by rw [h2]; simp
        rw [h4] at h3
        have h5 : η = -ε e := by
          rw [← mul_one η, ← Int.units_mul_self (ε e), ← mul_assoc, h2, neg_one_mul]
        rw [h3, h5, Units.neg_smul]; abel
    have : y = x + (η * ε e) • unit L e :=
      (affine P hP ε a).injective (sub_left_injective (hη.trans h1.symm))
    rw [this]; exact hz
  intro x y
  rw [adj_iff_ne_and_step, adj_iff_ne_and_step, (affine P hP ε a).injective.ne_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, rfl⟩ := P.surjective f
    exact ⟨e, bwd x y e hf⟩
  · rintro ⟨e, he⟩
    exact ⟨P e, fwd x y e he⟩

/-- **Automorphisms of products of cycles and lines** (Imrich, Miller). Let there be finitely
many directions, and let no direction of length `4` occur together with another direction of length
`2` or `4`. The automorphisms of the graph on `∏ ℤ/L_e` are exactly the maps `x ↦ a + ε P x`, where
`P` is a permutation of the directions that preserves the lengths, `ε` is a family of signs and `a`
is a point. How far these are determined by the automorphism is the theorem
`affine_eq_affine_iff`. -/
theorem automorphism_iff [Finite ι] (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4)
    (σ : Perm (Torus L)) :
    (∀ x y, (torusGraph L).Adj (σ x) (σ y) ↔ (torusGraph L).Adj x y) ↔
      ∃ (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L),
        σ = affine P hP ε a := by
  refine ⟨fun h => eq_affine_of_isAut hL4 h, ?_⟩
  rintro ⟨P, hP, ε, a, rfl⟩
  exact affine_isAut P hP ε a

end D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
