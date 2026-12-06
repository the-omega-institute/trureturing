/- GID: D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Bound every finite preimage of a separated sum with an image obstruction. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Weight of preimages of separated syndrome blocks

An additive map on finite configurations sends each input term into a set of output
positions of bounded diameter. When a target consists of distant blocks and one block
is outside the image by itself, every preimage contains many input terms.
-/

set_option autoImplicit false

namespace D5.S1.Dynamics.Symbolic.FractalExcitation

open scoped BigOperators

/-- A lower bound for every finite preimage, including arbitrary kernel corrections. -/
theorem separated_preimage_bound {B C I X K : Type*} [AddCommMonoid K]
    (H : (B →₀ K) →+ (C →₀ K)) (position : C → X) (d : X → X → ℕ)
    (self : ∀ x, d x x = 0)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (L gap : ℕ)
    (locality : ∀ b c x y,
      H (Finsupp.single b c) x ≠ 0 → H (Finsupp.single b c) y ≠ 0 →
      d (position x) (position y) ≤ L)
    (s : Finset I) (block : I → C →₀ K) (i : I) (hi : i ∈ s)
    (obstruction : block i ∉ Set.range H)
    (separation : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ x y,
      block j x ≠ 0 → block k y ≠ 0 → gap ≤ d (position x) (position y))
    (hgap : 0 < gap) (Q : B →₀ K) (hQ : H Q = ∑ j ∈ s, block j) :
    gap ≤ L * Q.support.card := by
  classical
  let V := {b // b ∈ Q.support}
  let term (b : V) := Finsupp.single b.1 (Q b.1)
  let image (b : V) := H (term b)
  let G : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ ∃ x, image u x ≠ 0 ∧ image v x ≠ 0
      symm := ⟨fun _ _ h => ⟨h.1.symm, by
        obtain ⟨x, hx, hy⟩ := h.2
        exact ⟨x, hy, hx⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have reach_of_touch (u v : V) (x : C)
      (hu : image u x ≠ 0) (hv : image v x ≠ 0) : G.Reachable u v := by
    by_cases huv : u = v
    · subst v
      exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (G := G) ⟨huv, x, hu, hv⟩
  have walk_cost {u v : V} (w : G.Walk u v) : ∀ x y,
      image u x ≠ 0 → image v y ≠ 0 →
      d (position x) (position y) ≤ L * (w.length + 1) := by
    induction w with
    | nil =>
        intro x y hx hy
        simpa using locality _ _ x y hx hy
    | cons hadj w ih =>
        intro x y hx hy
        obtain ⟨z, hzu, hzv⟩ := hadj.2
        calc
          d (position x) (position y) ≤
              d (position x) (position z) + d (position z) (position y) :=
            triangle _ _ _
          _ ≤ L + L * (w.length + 1) :=
            Nat.add_le_add (locality _ _ x z hx hzu) (ih z y hzv hy)
          _ = L * ((SimpleGraph.Walk.cons hadj w).length + 1) := by
            simp only [SimpleGraph.Walk.length_cons, Nat.mul_succ, Nat.add_comm L]
  have reachable_cost {u v : V} (h : G.Reachable u v) {x y : C}
      (hx : image u x ≠ 0) (hy : image v y ≠ 0) :
      d (position x) (position y) ≤ L * Q.support.card := by
    obtain ⟨w, hw⟩ := h.exists_isPath
    refine (walk_cost w x y hx hy).trans (Nat.mul_le_mul_left _ ?_)
    simpa [V] using Nat.succ_le_of_lt hw.length_lt
  have total : H Q = ∑ b : V, image b := by
    have decompose : (∑ b : V, term b) = Q := by
      change (∑ b ∈ Q.support.attach, Finsupp.single b.1 (Q b.1)) = Q
      exact (Finset.sum_attach Q.support (fun b => Finsupp.single b (Q b))).trans
        Q.sum_single
    exact (congrArg H decompose).symm.trans (map_sum H term Finset.univ)
  by_contra! hshort
  let selected (b : V) : Prop :=
    ∃ v x, G.Reachable b v ∧ block i x ≠ 0 ∧ image v x ≠ 0
  let U : Finset V := Finset.univ.filter selected
  have selected_of_touch {u v : V} {x : C} (hu : image u x ≠ 0)
      (hv : image v x ≠ 0) (hsel : selected v) : selected u := by
    obtain ⟨w, y, hreach, hy, hw⟩ := hsel
    exact ⟨w, y, (reach_of_touch u v x hu hv).trans hreach, hy, hw⟩
  have restricted_eq_total (x : C)
      (hsel : ∀ b : V, image b x ≠ 0 → selected b) :
      ∑ b ∈ U, image b x = H Q x := by
    rw [total, Finsupp.finsetSum_apply]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b _ hb
    by_contra hne
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsel b hne⟩)
  apply obstruction
  refine ⟨∑ b ∈ U, term b, ?_⟩
  rw [map_sum]
  ext x
  change (∑ b ∈ U, image b) x = block i x
  rw [Finsupp.finsetSum_apply]
  by_cases hx : block i x = 0
  · by_cases ht : ∃ b : V, selected b ∧ image b x ≠ 0
    · obtain ⟨b, hb, hbx⟩ := ht
      rw [restricted_eq_total x (fun u hu => selected_of_touch hu hbx hb)]
      obtain ⟨v, y, hreach, hiy, hvy⟩ := hb
      rw [hx, hQ, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      by_contra hjx
      have hji : i ≠ j := by
        rintro rfl
        exact hjx hx
      exact (Nat.not_le_of_lt hshort) <|
        (separation i hi j hj hji y x hiy hjx).trans
          (reachable_cost hreach.symm hvy hbx)
    · rw [hx]
      apply Finset.sum_eq_zero
      intro b hb
      by_contra hbx
      exact ht ⟨b, (Finset.mem_filter.mp hb).2, hbx⟩
  · rw [restricted_eq_total x (fun b hb => ⟨b, x, SimpleGraph.Reachable.rfl, hx, hb⟩)]
    rw [hQ, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_single_of_mem i hi
    intro j hj hji
    by_contra hjx
    have h := separation i hi j hj hji.symm x x hx hjx
    exact (Nat.not_le_of_lt hgap) (by simpa only [self] using h)

end D5.S1.Dynamics.Symbolic.FractalExcitation
