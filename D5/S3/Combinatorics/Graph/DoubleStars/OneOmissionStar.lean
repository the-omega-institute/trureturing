/- GID: D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: Three equal parts and one extra vertex give the exact one-omission star threshold. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Three-color Ramsey thresholds for stars with an odd number of leaves

The upper bound is the three-color degree count of Lemma 2.1 in Khamseh
and Safareh, arXiv:2612.18292v1. The lower coloring has three equal parts
and an extra vertex. Each vertex has the same degree in every color.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.DoubleStars

open Finset SimpleGraph

/-- Every labeling of the complete host admits an ordinary copy of the
star with `k` leaves whose edges all avoid a common color. -/
def StarForces (k n : Nat) : Prop :=
  ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), ∃ (c : Fin 3) (f : (Unit ⊕ Fin k) ↪ Fin n),
    (starGraph (.inl ())).map f ≤ (χ.labelGraph c)ᶜ

private theorem star_map_iff {k : Nat} {V : Type} (G : SimpleGraph V)
    (f : (Unit ⊕ Fin k) ↪ V) :
    (starGraph (.inl ())).map f ≤ G ↔ ∀ i, G.Adj (f (.inl ())) (f (.inr i)) := by
  rw [map_le_iff_le_comap]
  constructor
  · intro h i
    exact h (starGraph_center_adj (by simp))
  · intro h u v huv
    rcases u with (⟨⟩ | i) <;> rcases v with (⟨⟩ | j)
    · exact (huv.ne rfl).elim
    · exact h j
    · exact (h i).symm
    · simp at huv

private theorem star_of_degree {k : Nat} {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (h : k ≤ G.degree x) :
    ∃ f : (Unit ⊕ Fin k) ↪ V, (starGraph (.inl ())).map f ≤ G := by
  have hcard : k ≤ Fintype.card (G.neighborSet x) := by
    rwa [card_neighborSet_eq_degree]
  let e := (Fin.castLEEmb hcard).trans (Fintype.equivFin (G.neighborSet x)).symm.toEmbedding
  let g := e.trans (Function.Embedding.subtype (fun y => G.Adj x y))
  let center : Unit ↪ V := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  let f : (Unit ⊕ Fin k) ↪ V :=
    ⟨Sum.elim center g, center.injective.sumElim g.injective
      (fun _ i he => (e i).property.ne he)⟩
  exact ⟨f, (star_map_iff G f).mpr (fun i => (e i).property)⟩

private theorem degree_of_star {k : Nat} {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : (Unit ⊕ Fin k) ↪ V)
    (hf : (starGraph (.inl ())).map f ≤ G) : k ≤ G.degree (f (.inl ())) := by
  let g (i : Fin k) : G.neighborSet (f (.inl ())) :=
    ⟨f (.inr i), (star_map_iff G f).mp hf i⟩
  have h := Fintype.card_le_of_injective g (fun i j he =>
    Sum.inr.inj (f.injective (congrArg Subtype.val he)))
  rwa [Fintype.card_fin, card_neighborSet_eq_degree] at h

private theorem sum_color_degrees {n : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    (x : Fin n) : (∑ c : Fin 3, (χ.labelGraph c).degree x) = n - 1 := by
  let edgeColor (y : Fin n) : Fin 3 := if h : x ≠ y then χ.get x y h else 0
  have hfiber (c : Fin 3) :
      (χ.labelGraph c).neighborFinset x = (univ.erase x).filter (fun y => edgeColor y = c) := by
    ext y
    by_cases h : x = y
    · subst y
      simp
    · simp [edgeColor, h, Ne.symm h]
  simp_rw [← card_neighborFinset_eq_degree, hfiber]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

private theorem force_star (m : Nat) : StarForces (2 * m + 1) (3 * m + 2) := by
  intro χ
  let x : Fin (3 * m + 2) := ⟨0, by omega⟩
  have hsum := sum_color_degrees χ x
  have hsmall : ∃ c : Fin 3, (χ.labelGraph c).degree x ≤ m := by
    by_contra! h
    rw [Fin.sum_univ_three] at hsum
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    omega
  obtain ⟨c, hc⟩ := hsmall
  have hd : 2 * m + 1 ≤ ((χ.labelGraph c)ᶜ).degree x := by
    rw [degree_compl, Fintype.card_fin]
    omega
  obtain ⟨f, hf⟩ := star_of_degree _ x hd
  exact ⟨c, f, hf⟩

private abbrev Parts (m : Nat) := Unit ⊕ (Fin 3 × Fin m)

private def partColor (i j : Fin 3) : Fin 3 :=
  ⟨(6 - (i.val + j.val)) % 3, Nat.mod_lt _ (by decide)⟩

private theorem part_color_symm (i j : Fin 3) : partColor i j = partColor j i := by
  simp [partColor, Nat.add_comm]

private theorem part_color_fiber :
    ∀ i j c : Fin 3, partColor i j = c ↔ j = partColor i c := by decide

private theorem part_color_self : ∀ i : Fin 3, partColor i i = i := by decide

private def regularColor {m : Nat} : Parts m → Parts m → Fin 3
  | .inl _, .inl _ => 0
  | .inl _, .inr y => y.1
  | .inr x, .inl _ => x.1
  | .inr x, .inr y => partColor x.1 y.1

private def regularLabeling (m : Nat) : TopEdgeLabeling (Parts m) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => regularColor x y) (by
    rintro (x | x) (y | y) _
    · rfl
    · rfl
    · rfl
    · exact part_color_symm _ _)

private theorem regular_adj {m : Nat} {x y : Parts m} {c : Fin 3} :
    ((regularLabeling m).labelGraph c).Adj x y ↔ x ≠ y ∧ regularColor x y = c := by
  simp [regularLabeling, EdgeLabeling.get_mk]

private def part (m : Nat) (i : Fin 3) : Fin m ↪ Parts m :=
  ⟨fun j => .inr (i, j), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

@[simp] private theorem part_apply (m : Nat) (i : Fin 3) (j : Fin m) :
    part m i j = .inr (i, j) := rfl

private theorem regular_degree (m : Nat) (x : Parts m) (c : Fin 3) :
    ((regularLabeling m).labelGraph c).degree x = m := by
  let G := (regularLabeling m).labelGraph c
  change G.degree x = m
  rw [← card_neighborFinset_eq_degree]
  rcases x with (⟨⟩ | ⟨i, j⟩)
  · have he : G.neighborFinset (.inl ()) = univ.map (part m c) := by
      ext u
      rcases u with (⟨⟩ | ⟨s, t⟩)
      · simp only [mem_neighborFinset, G, regular_adj]
        simp
      · simp only [mem_neighborFinset, G, regular_adj]
        simp [regularColor, eq_comm]
    simp [he]
  · by_cases hc : c = i
    · subst c
      have he : G.neighborFinset (.inr (i, j)) =
          insert (.inl ()) ((univ.erase j).map (part m i)) := by
        ext u
        rcases u with (⟨⟩ | ⟨s, t⟩)
        · simp only [mem_neighborFinset, G, regular_adj]
          simp [regularColor]
        · simp only [mem_neighborFinset, G, regular_adj]
          simp only [regularColor, part_color_fiber, part_color_self]
          by_cases hs : s = i
          · subst s
            simp [eq_comm]
          · simp [hs, Ne.symm hs]
      have hn : (.inl () : Parts m) ∉ (univ.erase j).map (part m i) := by simp
      rw [he, card_insert_of_notMem hn, card_map, card_erase_of_mem (mem_univ _)]
      simp only [card_univ, Fintype.card_fin]
      have := j.isLt
      omega
    · have hi : partColor i c ≠ i := by
        intro h
        exact hc (((part_color_fiber i i c).mpr h.symm).symm.trans (part_color_self i))
      have he : G.neighborFinset (.inr (i, j)) = univ.map (part m (partColor i c)) := by
        ext u
        rcases u with (⟨⟩ | ⟨s, t⟩)
        · simp only [mem_neighborFinset, G, regular_adj]
          simp [regularColor, Ne.symm hc]
        · simp only [mem_neighborFinset, G, regular_adj]
          simp only [regularColor, part_color_fiber]
          by_cases hs : s = i
          · subst s
            simp [hi, Ne.symm hi]
          · simp [Ne.symm hs, eq_comm]
      simp [he]

private theorem avoids_at_most (m n : Nat) (hn : n ≤ 3 * m + 1) :
    ¬ StarForces (2 * m + 1) n := by
  have hcard : n ≤ Fintype.card (Parts m) := by simpa [Nat.add_comm] using hn
  let e := (Fin.castLEEmb hcard).trans (Fintype.equivFin (Parts m)).symm.toEmbedding
  let χ := regularLabeling m
  intro h
  obtain ⟨c, f, hf⟩ := h (χ.pullback e)
  let g := f.trans e
  have hg : (starGraph (.inl ())).map g ≤ (χ.labelGraph c)ᶜ := by
    apply (star_map_iff _ g).mpr
    intro i
    have hi := (star_map_iff _ f).mp hf i
    obtain ⟨hne, hno⟩ := (SimpleGraph.compl_adj _ _ _).mp hi
    refine (SimpleGraph.compl_adj _ _ _).mpr ⟨e.injective.ne hne, ?_⟩
    intro hadj
    obtain ⟨_, hcolor⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp hadj
    exact hno ((TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hne, hcolor⟩)
  have hd := degree_of_star _ g hg
  rw [degree_compl, regular_degree] at hd
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin] at hd
  omega

/-- The three-color Ramsey threshold with one omitted color for a star
with `2*m+1` leaves is `3*m+2`. -/
theorem star_threshold (m : Nat) : IsLeast {n | StarForces (2 * m + 1) n} (3 * m + 2) := by
  refine ⟨force_star m, ?_⟩
  intro n hn
  by_contra! h
  exact avoids_at_most m n (by omega) hn

end D5.S3.Combinatorics.Graph.DoubleStars
