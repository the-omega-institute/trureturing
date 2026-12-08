/- GID: D5/S3/Combinatorics/Graph/CartesianProduct/FiberDegree
   generality: G
   mirror-B: none(waiver:research-frontier-cartesian-fiber-degree)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Prod]
   utility: none
   digest: Induced degree sums and overlap bounds on Cartesian graph fibers. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-!
In a graph box product, the edges between two neighboring fibers match vertices
with the same second coordinate. The degree budget of an induced region therefore
bounds the overlaps of its fibers. For a square factor, a fiber of size three
uses four units of degree internally. Six neighboring fibers of size two force
six further units, which rules out that configuration at maximum degree three.
-/

set_option autoImplicit false
public section

namespace SimpleGraph

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable (G : SimpleGraph α) (H : SimpleGraph β)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The second coordinates occurring in the selected region over a fixed first coordinate. -/
def selectedFiber (S : Finset (α × β)) (a : α) : Finset β :=
  Finset.univ.filter fun b => (a,b) ∈ S

omit [Fintype α] in
@[simp] theorem mem_selectedFiber (S : Finset (α × β)) (a : α) (b : β) :
    b ∈ selectedFiber S a ↔ (a,b) ∈ S := by
  simp [selectedFiber]

private theorem selected_neighbors_split (S : Finset (α × β)) (a : α) (b : β) :
    ((G □ H).neighborFinset (a,b) ∩ S).card =
      (H.neighborFinset b ∩ selectedFiber S a).card +
        ((G.neighborFinset a).filter fun a' => (a',b) ∈ S).card := by
  let V := (H.neighborFinset b ∩ selectedFiber S a).image (fun c => (a,c))
  let A := ((G.neighborFinset a).filter fun c => (c,b) ∈ S).image (fun c => (c,b))
  have hv (c : α) (d : β) : (c,d) ∈ V ↔ c = a ∧ H.Adj b d ∧ (c,d) ∈ S := by
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simpa using hy
    · rintro ⟨rfl, hd, hs⟩
      exact Finset.mem_image.mpr ⟨d, by simp [hd, hs], rfl⟩
  have ha (c : α) (d : β) : (c,d) ∈ A ↔ d = b ∧ G.Adj a c ∧ (c,d) ∈ S := by
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simpa using hy
    · rintro ⟨rfl, hc, hs⟩
      exact Finset.mem_image.mpr ⟨c, by simp [hc, hs], rfl⟩
  have hdis : Disjoint V A := Finset.disjoint_left.mpr <| by
    rintro ⟨c,d⟩ hV hA
    have hh := (hv c d).mp hV
    have hg := (ha c d).mp hA
    exact G.irrefl (hh.1 ▸ hg.2.1)
  have hsplit : (G □ H).neighborFinset (a,b) ∩ S = V ∪ A := by
    ext ⟨c,d⟩
    simp only [Finset.mem_inter, mem_neighborFinset, boxProd_adj, Finset.mem_union, hv, ha]
    constructor
    · rintro ⟨h, hs⟩
      rcases h with ⟨hc, hd⟩ | ⟨hd, hc⟩
      · exact Or.inr ⟨hd.symm, hc, hs⟩
      · exact Or.inl ⟨hc.symm, hd, hs⟩
    · rintro (⟨rfl, hd, hs⟩ | ⟨rfl, hc, hs⟩)
      · exact ⟨Or.inr ⟨hd, rfl⟩, hs⟩
      · exact ⟨Or.inl ⟨hc, rfl⟩, hs⟩
  rw [hsplit, Finset.card_union_of_disjoint hdis]
  unfold V A
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

/-- The degree sum in a selected fiber is its internal degree sum plus one
matching edge for each point shared with each neighboring fiber. -/
theorem sum_card_selected_neighbors_boxProd_fiber (S : Finset (α × β)) (a : α) :
    ∑ b ∈ selectedFiber S a, ((G □ H).neighborFinset (a,b) ∩ S).card =
      (∑ b ∈ selectedFiber S a, (H.neighborFinset b ∩ selectedFiber S a).card) +
      ∑ a' ∈ G.neighborFinset a, (selectedFiber S a ∩ selectedFiber S a').card := by
  simp_rw [selected_neighbors_split G H]
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  have hfilter : ((selectedFiber S a).filter fun b => (a',b) ∈ S) =
      selectedFiber S a ∩ selectedFiber S a' := by
    ext b
    simp
  rw [← hfilter, Finset.card_filter]

/-- Inclusion–exclusion in the factor graph lower-bounds the cross-fiber degree
contribution using just the sizes of the occupied fibers. -/
theorem fiber_overlap_bound_of_degree_le (S : Finset (α × β)) (a : α) (d : ℕ)
    (hdegree : ∀ b ∈ selectedFiber S a, ((G □ H).neighborFinset (a, b) ∩ S).card ≤ d) :
    (∑ b ∈ selectedFiber S a, (H.neighborFinset b ∩ selectedFiber S a).card) +
      (∑ a' ∈ G.neighborFinset a,
        ((selectedFiber S a).card + (selectedFiber S a').card - Fintype.card β)) ≤
      (selectedFiber S a).card * d := by
  calc
    _ ≤ (∑ b ∈ selectedFiber S a, (H.neighborFinset b ∩ selectedFiber S a).card) +
        ∑ a' ∈ G.neighborFinset a, (selectedFiber S a ∩ selectedFiber S a').card := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro a' _
          have hu := Finset.card_le_univ (selectedFiber S a ∪ selectedFiber S a')
          have hc := Finset.card_inter_add_card_union (selectedFiber S a) (selectedFiber S a')
          omega
    _ = ∑ b ∈ selectedFiber S a, ((G □ H).neighborFinset (a,b) ∩ S).card :=
      (sum_card_selected_neighbors_boxProd_fiber G H S a).symm
    _ ≤ ∑ _b ∈ selectedFiber S a, d := Finset.sum_le_sum hdegree
    _ = _ := by simp

/-- A regular selected region with even exterior degrees has an exact fiber
degree budget. An exterior point of odd internal degree forces one external
incidence, with all remaining exterior incidences occurring in pairs. -/
theorem fiber_degree_sum_eq_of_exterior_even (S : Finset (α × β)) (a : α) (d : ℕ)
    (hregular : ∀ b ∈ selectedFiber S a, ((G □ H).neighborFinset (a,b) ∩ S).card = d)
    (heven : ∀ b ∉ selectedFiber S a, ((G □ H).neighborFinset (a,b) ∩ S).card % 2 = 0) :
    let F := selectedFiber S a
    let innerDegree := fun b => (H.neighborFinset b ∩ F).card
    let outerDegree := fun b => ((G.neighborFinset a).filter fun a' => (a',b) ∈ S).card
    let exterior := Finset.univ \ F
    (∑ a' ∈ G.neighborFinset a, (selectedFiber S a').card) + (∑ b ∈ F, innerDegree b) =
      F.card * d + (exterior.filter fun b => innerDegree b % 2 = 1).card +
        2 * ∑ b ∈ exterior, outerDegree b / 2 := by
  dsimp only
  let F := selectedFiber S a
  let innerDegree := fun b => (H.neighborFinset b ∩ F).card
  let outerDegree := fun b => ((G.neighborFinset a).filter fun a' => (a',b) ∈ S).card
  let exterior : Finset β := Finset.univ \ F
  change (∑ a' ∈ G.neighborFinset a, (selectedFiber S a').card) +
      (∑ b ∈ F, innerDegree b) =
    F.card * d + (exterior.filter fun b => innerDegree b % 2 = 1).card +
      2 * ∑ b ∈ exterior, outerDegree b / 2
  have hcross : ∑ a' ∈ G.neighborFinset a, (selectedFiber S a').card =
      ∑ b : β, outerDegree b := by
    simp_rw [selectedFiber, outerDegree, Finset.card_filter]
    rw [Finset.sum_comm]
  have hpart : (∑ b ∈ exterior, outerDegree b) + (∑ b ∈ F, outerDegree b) =
      ∑ b : β, outerDegree b :=
    Finset.sum_sdiff (Finset.subset_univ F)
  have hselected : (∑ b ∈ F, innerDegree b) + (∑ b ∈ F, outerDegree b) =
      F.card * d := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _b ∈ F, d := by
        apply Finset.sum_congr rfl
        intro b hb
        exact (selected_neighbors_split G H S a b).symm.trans (hregular b hb)
      _ = _ := by simp
  have hexterior : ∑ b ∈ exterior, outerDegree b =
      (exterior.filter fun b => innerDegree b % 2 = 1).card +
        2 * ∑ b ∈ exterior, outerDegree b / 2 := by
    rw [Finset.card_filter, two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have hnot : b ∉ F := (Finset.mem_sdiff.mp hb).2
    have hparity : (innerDegree b + outerDegree b) % 2 = 0 := by
      rw [← selected_neighbors_split G H S a b]
      exact heven b hnot
    split_ifs <;> omega
  omega

end SimpleGraph
