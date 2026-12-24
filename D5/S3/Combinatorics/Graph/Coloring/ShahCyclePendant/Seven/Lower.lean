/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Lower
   generality: I
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two ten-clique lower coloring for an octagon with seven leaves. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph

/-! The two ten-clique lower coloring for an octagon with seven leaves. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
open D5.S3.Combinatorics.Graph.Coloring
open SimpleGraph YoshidaTargetRamsey

private def edges : Fin 15 → Fin 15 × Fin 15 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0),
    (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)]

/-- An eight-cycle on vertices 0 through 7, with seven leaves attached to vertex 0. -/
def target : SimpleGraph (Fin 15) where
  Adj x y := ∃ i, s((edges i).1, (edges i).2) = s(x, y)
  symm.symm _ _ := fun ⟨i, h⟩ => ⟨i, h.trans (Sym2.eq_swap)⟩
  loopless.irrefl _ := by
    rintro ⟨i, h⟩
    have hne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    all_goals exact hne i (h₁.trans h₂.symm)

private theorem edge_adj (i : Fin 15) : target.Adj (edges i).1 (edges i).2 := ⟨i, rfl⟩

private def half (v : Fin 20) : Bool := decide (v.val < 10)

private def lowerColoring : SimpleGraph (Fin 20) where
  Adj x y := x ≠ y ∧ half x = half y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private theorem half_card (b : Bool) : Fintype.card {v : Fin 20 // half v = b} = 10 := by
  cases b <;> decide

private theorem no_copy_lower (b : Bool) : ¬ target ⊑ colorGraph lowerColoring b := by
  rintro ⟨f⟩
  cases b with
  | true =>
    have he (i : Fin 15) : half (f (edges i).1) = half (f (edges i).2) :=
      (f.toHom.map_adj (edge_adj i)).2
    have h01 : half (f 0) = half (f 1) := he 0
    have h02 := h01.trans (show half (f 1) = half (f 2) from he 1)
    have h03 := h02.trans (show half (f 2) = half (f 3) from he 2)
    have h04 := h03.trans (show half (f 3) = half (f 4) from he 3)
    have h05 := h04.trans (show half (f 4) = half (f 5) from he 4)
    have h06 := h05.trans (show half (f 5) = half (f 6) from he 5)
    have h07 := h06.trans (show half (f 6) = half (f 7) from he 6)
    have hs (i : Fin 15) : half (f i) = half (f 0) := by
      fin_cases i
      exacts [rfl, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h07.symm,
        (he 8).symm, (he 9).symm, (he 10).symm, (he 11).symm, (he 12).symm, (he 13).symm, (he 14).symm]
    have hc := Fintype.card_le_of_injective (fun i => (⟨f i, hs i⟩ : {v // half v = half (f 0)}))
      (fun _ _ h => f.injective (congrArg Subtype.val h))
    rw [Fintype.card_fin, half_card] at hc
    omega
  | false =>
    have he (i : Fin 15) : half (f (edges i).1) ≠ half (f (edges i).2) := by
      have h := f.toHom.map_adj (edge_adj i)
      exact fun hh => h.2 ⟨h.1, hh⟩
    have h12 : half (f 1) ≠ half (f 2) := he 1
    have h23 : half (f 2) ≠ half (f 3) := he 2
    have h34 : half (f 3) ≠ half (f 4) := he 3
    have h45 : half (f 4) ≠ half (f 5) := he 4
    have h56 : half (f 5) ≠ half (f 6) := he 5
    have h67 : half (f 6) ≠ half (f 7) := he 6
    have h01 : half (f 0) ≠ half (f 1) := he 0
    let opposite : Fin 11 → Fin 15 := ![1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14]
    have hopposite : Function.Injective opposite := by decide
    have hs (i : Fin 11) : half (f (opposite i)) = !half (f 0) := by
      have h1 : half (f 1) = !half (f 0) := by grind
      have h3 : half (f 3) = !half (f 0) := by grind
      have h5 : half (f 5) = !half (f 0) := by grind
      have h7 : half (f 7) = !half (f 0) := by grind
      have hl (i : Fin 15) (h : half (f 0) ≠ half (f i)) :
          half (f i) = !half (f 0) := by grind
      fin_cases i
      exacts [h1, h3, h5, h7, hl 8 (he 8), hl 9 (he 9), hl 10 (he 10),
        hl 11 (he 11), hl 12 (he 12), hl 13 (he 13), hl 14 (he 14)]
    have hc := Fintype.card_le_of_injective
      (fun i => (⟨f (opposite i), hs i⟩ : {v // half v = !half (f 0)}))
      (fun _ _ h => hopposite (f.injective (congrArg Subtype.val h)))
    rw [Fintype.card_fin, half_card] at hc
    omega

/-- Two red ten-cliques with blue cross edges avoid the target, as do their restrictions. -/
theorem not_ordinaryForces_fixed_le_twenty {n : ℕ} (hn : n ≤ 20) : ¬ OrdinaryForces target n := by
  intro h
  let e := Fin.castLEEmb hn
  obtain ⟨b, ⟨f⟩⟩ := h (lowerColoring.comap e)
  apply no_copy_lower b
  refine ⟨⟨⟨fun i => e (f i), ?_⟩, e.injective.comp f.injective⟩⟩
  intro i j hij
  have h' := f.toHom.map_adj hij
  cases b
  · exact ⟨e.injective.ne h'.1, h'.2⟩
  · exact h'


private instance : DecidableRel (octagonPendant 7).Adj := by
  intro x y
  cases x <;> cases y <;> unfold octagonPendant <;> dsimp <;> infer_instance

private instance : DecidableRel target.Adj := by
  intro x y
  change Decidable (∃ i : Fin 15, s((edges i).1, (edges i).2) = s(x, y))
  infer_instance

private def targetIso : octagonPendant 7 ≃g target where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    have h : ∀ (a b : Fin 8 ⊕ Fin 7),
        target.Adj (finSumFinEquiv a) (finSumFinEquiv b) ↔ (octagonPendant 7).Adj a b := by decide
    exact fun {a b} => h a b

theorem not_forces_at_most_twenty {n : ℕ} (hn : n ≤ 20) :
    ¬ OrdinaryForces (octagonPendant 7) n := fun h =>
  not_ordinaryForces_fixed_le_twenty hn ((forces_congr targetIso n).1.mp h)

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
