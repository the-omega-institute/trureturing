import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedCodeDuality

/-! A full-coordinate relation on three mixed banks prevents singleton
occurrences. Once one colour has a common three-point mask, the other
colour must share a single common free word across all three banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThreeMixedPlaneSupports

open Finset
open BalancedCriticalSpectrum (Q flip)
open Q9FiveAxisFibreCapacity (cross_distance_four_card_bound)

abbrev Field := Q 5 → ZMod 3

def sites (f : Field) : Finset (Q 5) := univ.filter fun x => f x ≠ 0

private theorem mem_sites {f : Field} {x : Q 5} : x ∈ sites f ↔ f x ≠ 0 := by
  simp [sites]

private theorem third_subset_union {f g h : Field} {a b c : ZMod 3} (hc : c ≠ 0)
    (hrow : ∀ x, a * f x + b * g x + c * h x = 0) :
    sites h ⊆ sites f ∪ sites g := by
  intro x hx
  by_contra hn
  have hz : f x = 0 ∧ g x = 0 := by simpa [mem_union, mem_sites] using hn
  have he : c * h x = 0 := by simpa [hz.1, hz.2] using hrow x
  exact (mem_sites.mp hx) ((mul_eq_zero.mp he).resolve_left hc)

private theorem associated_unions {f g h : Field} {a b c : ZMod 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hrow : ∀ x, a * f x + b * g x + c * h x = 0) :
    sites f ∪ sites h = sites f ∪ sites g ∧ sites g ∪ sites h = sites f ∪ sites g := by
  have h₃ := third_subset_union hc hrow
  have h₂ : sites g ⊆ sites f ∪ sites h :=
    third_subset_union (a := a) (b := c) hb (fun x => by
      rw [add_right_comm]
      exact hrow x)
  have h₁ : sites f ⊆ sites g ∪ sites h :=
    third_subset_union (a := b) (b := c) ha (fun x => by
      rw [add_comm (_ + _) (a * f x), ← add_assoc]
      exact hrow x)
  exact ⟨le_antisymm (union_subset subset_union_left h₃) (union_subset subset_union_left h₂),
    le_antisymm (union_subset subset_union_right h₃) (union_subset h₁ subset_union_left)⟩

/-- The coloured supports on the orthogonal plane have the same union in
each pair. The triple intersection measures the occurrences beyond two
per word. A common opposing mask of at least three words forces singleton
supports in all three banks. -/
theorem two_banks_cover_and_large_forces_singleton {f g h : Field} {a b c : ZMod 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hrow : ∀ x, a * f x + b * g x + c * h x = 0)
    (hfn : (sites f).Nonempty) (hgn : (sites g).Nonempty) (hhn : (sites h).Nonempty)
    (A : Finset (Q 5))
    (hdist : ∀ x ∈ A, ∀ y ∈ sites f ∪ sites g, hammingDist x y = 4) :
    let U := sites f ∪ sites g
    sites f ∪ sites h = U ∧ sites g ∪ sites h = U ∧
    (sites f).card + (sites g).card + (sites h).card =
      2 * U.card + ((sites f ∩ sites g) ∩ sites h).card ∧
    (3 ≤ A.card → ∃ u, sites f = {u} ∧ sites g = {u} ∧ sites h = {u}) := by
  let U := sites f ∪ sites g
  obtain ⟨hU₁, hU₂⟩ := associated_unions ha hb hc hrow
  have hin : (sites f ∩ sites g) ∪ sites h = U := by
    rw [inter_union_distrib_right, hU₁, hU₂, inter_self]
  have hcard₁ := card_union_add_card_inter (sites f) (sites g)
  have hcard₂ := card_union_add_card_inter (sites f ∩ sites g) (sites h)
  change U.card + (sites f ∩ sites g).card = (sites f).card + (sites g).card at hcard₁
  rw [hin] at hcard₂
  refine ⟨hU₁, hU₂, ?_, ?_⟩
  · change _ = 2 * U.card + _
    omega
  intro hlarge
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hUne : U.Nonempty := hfn.mono subset_union_left
  have hbound := (cross_distance_four_card_bound A U hA hUne hdist).2.2.2.2
  have hone : U.card = 1 := by
    have hpos := card_pos.mpr hUne
    by_contra hn
    have := hbound (by omega)
    omega
  obtain ⟨u, hu⟩ := card_eq_one.mp hone
  have eq_of_sub (T : Finset (Q 5)) (hne : T.Nonempty) (hs : T ⊆ U) : T = {u} := by
    rw [hu] at hs
    apply eq_of_subset_of_card_le hs
    simpa using card_pos.mpr hne
  exact ⟨u, eq_of_sub _ hfn subset_union_left, eq_of_sub _ hgn subset_union_right,
    eq_of_sub _ hhn (third_subset_union hc hrow)⟩

#print axioms two_banks_cover_and_large_forces_singleton

end Q9ThreeMixedPlaneSupports
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
