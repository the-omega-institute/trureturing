/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/DiagonalLower
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Count completions of each special matching on the centered diagonal. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalChoices

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators Nat

set_option autoImplicit false

open private IsSpecialPlacement.of_rookPlacement matchingOf_onSpecialLines card_completion rookCount_univ from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SparseRooks

open private card_freeRows_assemble card_freeCols_assemble rookCount_eq_sum_mixedChoices from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MixedChoices

open private mem_diagonal ordinaryRow_diagonal ordinaryCol_diagonal mem_band card_band card_ordinary_diagonal sameAcross_diagonal_iff card_matching_le card_acrossChoice_diagonal card_acrossChoice_cells_diagonal from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalChoices

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n l k : ℕ}

/-- Transpose a set of cells. -/
def flipSet (S : Finset (Cell n)) : Finset (Cell n) :=
  S.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

@[simp] private theorem mem_flipSet {S : Finset (Cell n)} {c : Cell n} :
    c ∈ flipSet S ↔ c.swap ∈ S := by
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp h
    exact hd
  · intro h
    exact Finset.mem_map.mpr ⟨c.swap, h, by cases c; rfl⟩

@[simp] private theorem flipSet_flipSet (S : Finset (Cell n)) : flipSet (flipSet S) = S := by
  ext c
  simp

@[simp] private theorem card_flipSet (S : Finset (Cell n)) : (flipSet S).card = S.card :=
  Finset.card_map _

private theorem white_swap {c : Cell n} :
    c.swap ∈ diagonal n l k ↔ c ∈ diagonal n l k := by
  simp only [mem_diagonal, Prod.fst_swap, Prod.snd_swap]
  constructor <;> intro h hc
  · exact h ⟨hc.1.symm, hc.1 ▸ hc.2⟩
  · exact h ⟨hc.1.symm, hc.1 ▸ hc.2⟩

private theorem across_swap {c d : Cell n} :
    SameAcross (diagonal n l k) c.swap d.swap ↔ SameDown (diagonal n l k) c d := by
  unfold SameAcross SameDown
  refine and_congr_right fun _ => ?_
  exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ =>
    white_swap (c := (j,c.2))

private theorem down_swap {c d : Cell n} :
    SameDown (diagonal n l k) c.swap d.swap ↔ SameAcross (diagonal n l k) c d :=
  (across_swap (c := c.swap) (d := d.swap)).symm

private theorem sameDown_diagonal_iff {c d : Cell n} (hs : InBand l k c.2)
    (hc : c ∈ diagonal n l k) (hd : d ∈ diagonal n l k) :
    SameDown (diagonal n l k) c d ↔ acrossLabel c.swap = acrossLabel d.swap :=
  across_swap.symm.trans (sameAcross_diagonal_iff hs (white_swap.mpr hc) (white_swap.mpr hd))

private theorem ordinary_swap (i : Fin n) :
    OrdinaryRow (diagonal n l k) i ↔ OrdinaryCol (diagonal n l k) i :=
  (ordinaryRow_diagonal i).trans (ordinaryCol_diagonal i).symm

noncomputable def flipMatching (E : SpecialMatchings (diagonal n l k)) :
    SpecialMatchings (diagonal n l k) := by
  refine ⟨flipSet E.val, ⟨?_, ?_, ?_⟩⟩
  · intro c hc
    exact white_swap.mp (E.property.white (mem_flipSet.mp hc))
  · intro c hc d hd ne
    have h := E.property.nonattacking c.swap (mem_flipSet.mp hc) d.swap (mem_flipSet.mp hd)
      (fun eq => ne (congrArg Prod.swap eq))
    exact ⟨fun hw => h.2 (down_swap.mpr hw), fun hw => h.1 (across_swap.mpr hw)⟩
  · intro c hc
    have h := E.property.special c.swap (mem_flipSet.mp hc)
    exact ⟨fun ho => h.2 ((ordinary_swap _).mp ho), fun ho => h.1 ((ordinary_swap _).mpr ho)⟩

private theorem flip_down_choice {E Y : Finset (Cell n)}
    (h : IsDownChoice (diagonal n l k) E Y) :
    IsAcrossChoice (diagonal n l k) (flipSet E) (flipSet Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact white_swap.mp (h.white (mem_flipSet.mp hc))
  · intro c hc
    have hs := h.lines c.swap (mem_flipSet.mp hc)
    exact ⟨fun ho => hs.2 ((ordinary_swap _).mp ho), (ordinary_swap _).mp hs.1⟩
  · intro c hc d hd eq
    exact congrArg Prod.swap (h.injectiveRow c.swap (mem_flipSet.mp hc)
      d.swap (mem_flipSet.mp hd) eq)
  · intro c hc d hd ne hw
    simp only [Finset.mem_union, mem_flipSet] at hc hd
    exact h.nonattacking c.swap (Finset.mem_union.mpr hc) d.swap (Finset.mem_union.mpr hd)
      (fun eq => ne (congrArg Prod.swap eq)) (down_swap.mpr hw)
  · intro c hc hs
    obtain ⟨d, hd, hw⟩ := h.covers c.swap (white_swap.mpr hc)
      (fun ho => hs ((ordinary_swap _).mpr ho))
    refine ⟨d.swap, ?_, (across_swap (c := c.swap)).mpr hw⟩
    simpa only [Finset.mem_union, mem_flipSet, Prod.swap_swap] using Finset.mem_union.mp hd

private theorem flip_across_choice {E X : Finset (Cell n)}
    (h : IsAcrossChoice (diagonal n l k) E X) :
    IsDownChoice (diagonal n l k) (flipSet E) (flipSet X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact white_swap.mp (h.white (mem_flipSet.mp hc))
  · intro c hc
    have hs := h.lines c.swap (mem_flipSet.mp hc)
    exact ⟨(ordinary_swap _).mpr hs.2, fun ho => hs.1 ((ordinary_swap _).mpr ho)⟩
  · intro c hc d hd eq
    exact congrArg Prod.swap (h.injectiveCol c.swap (mem_flipSet.mp hc)
      d.swap (mem_flipSet.mp hd) eq)
  · intro c hc d hd ne hw
    simp only [Finset.mem_union, mem_flipSet] at hc hd
    exact h.nonattacking c.swap (Finset.mem_union.mpr hc) d.swap (Finset.mem_union.mpr hd)
      (fun eq => ne (congrArg Prod.swap eq)) (across_swap.mpr hw)
  · intro c hc hs
    obtain ⟨d, hd, hw⟩ := h.covers c.swap (white_swap.mpr hc)
      (fun ho => hs ((ordinary_swap _).mp ho))
    refine ⟨d.swap, ?_, (down_swap (c := c.swap)).mpr hw⟩
    simpa only [Finset.mem_union, mem_flipSet, Prod.swap_swap] using Finset.mem_union.mp hd

private noncomputable def flipChoices (E : SpecialMatchings (diagonal n l k)) :
    DownChoices E ≃ AcrossChoices (flipMatching E) where
  toFun Y := ⟨flipSet Y.val, flip_down_choice Y.property⟩
  invFun X := ⟨flipSet X.val, by
    have h := flip_across_choice X.property
    change IsDownChoice (diagonal n l k) (flipSet (flipSet E.val)) (flipSet X.val) at h
    simpa only [flipSet_flipSet] using h⟩
  left_inv Y := Subtype.ext (flipSet_flipSet Y.val)
  right_inv X := Subtype.ext (flipSet_flipSet X.val)

variable {E : SpecialMatchings (diagonal n l k)}

private theorem card_downChoice_diagonal (hl : k ≤ l) (hr : l + 2 * k ≤ n) :
    Fintype.card (DownChoices E) =
      l.descFactorial (unmatched (flipMatching E) false).card *
        (n - (l + k)).descFactorial (unmatched (flipMatching E) true).card := by
  rw [Fintype.card_congr (flipChoices E), card_acrossChoice_diagonal hl hr]

private theorem card_downChoice_cells_diagonal (hl : k ≤ l) (hr : l + 2 * k ≤ n)
    (Y : DownChoices E) : Y.val.card = 2 * k - E.val.card := by
  have eq := card_acrossChoice_cells_diagonal hl hr (flipChoices E Y)
  change (flipSet Y.val).card = 2 * k - (flipSet E.val).card at eq
  simpa using eq

/-- A complete placement whose special-intersection rooks are exactly `E`. -/
abbrev MatchingPlacements {W : Finset (Cell n)} (E : SpecialMatchings W) :=
  {P : Placements W // specialIntersections W P.val = E.val}

noncomputable instance {W : Finset (Cell n)} (E : SpecialMatchings W) :
    Fintype (MatchingPlacements E) := Fintype.ofFinite _

private noncomputable def matchingPlacementEquiv {W : Finset (Cell n)}
    (E : SpecialMatchings W) :
    MatchingPlacements E ≃ (Σ U : SpecialChoices E, PlacementFiber W U.val.val) where
  toFun P :=
    let U : SpecialPlacements W :=
      ⟨onSpecialLines W P.val.val, IsSpecialPlacement.of_rookPlacement P.val.property⟩
    ⟨⟨U, Subtype.ext ((matchingOf_onSpecialLines P.val.property).trans P.property)⟩,
      ⟨P.val, rfl⟩⟩
  invFun p := ⟨p.2.val, by
    have h := congrArg Subtype.val p.1.property
    change specialIntersections W p.1.val.val = E.val at h
    rw [← p.2.property] at h
    exact (matchingOf_onSpecialLines p.2.val.property).symm.trans h⟩
  left_inv _ := rfl
  right_inv p := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact Subtype.ext p.2.property
    · rfl

/-- On the diagonal the residual block size depends only on the matching size. -/
private theorem card_matchingPlacements_diagonal (hl : k ≤ l) (hr : l + 2 * k ≤ n) :
    Fintype.card (MatchingPlacements E) =
      Fintype.card (AcrossChoices E) * Fintype.card (DownChoices E) *
        (n - 3 * k + E.val.card)! := by
  classical
  rw [Fintype.card_congr (matchingPlacementEquiv E), Fintype.card_sigma,
    ← Equiv.sum_comp specialChoicesEquiv.symm, Fintype.sum_prod_type]
  have hb : l + k ≤ n := by omega
  have hcard : ∀ (X : AcrossChoices E) (Y : DownChoices E),
      Fintype.card (PlacementFiber (diagonal n l k) (specialChoicesEquiv.symm (X,Y)).val.val) =
        (n - 3 * k + E.val.card)! := by
    intro X Y
    have hrows : Fintype.card (FreeRows (diagonal n l k)
        (specialChoicesEquiv.symm (X,Y)).val.val) =
        (ordinaryRows (diagonal n l k)).card - Y.val.card := card_freeRows_assemble X Y
    have hcols : Fintype.card (FreeCols (diagonal n l k)
        (specialChoicesEquiv.symm (X,Y)).val.val) =
        (ordinaryCols (diagonal n l k)).card - X.val.card := card_freeCols_assemble X Y
    rw [Fintype.card_congr (completionEquiv (specialChoicesEquiv.symm (X,Y)).val.property),
      card_completion, completionCount,
      hrows, hcols,
      (card_ordinary_diagonal hb).1, (card_ordinary_diagonal hb).2,
      card_acrossChoice_cells_diagonal hl hr, card_downChoice_cells_diagonal hl hr]
    have ht := card_matching_le (E := E) hb
    split
    · congr 1
      omega
    · contradiction
  simp_rw [hcard]
  simp [mul_assoc]

/-- The mixed-choice factorization specialized to the diagonal. -/
private theorem rookCount_eq_sum_matchingPlacements_diagonal (hl : k ≤ l) (hr : l + 2 * k ≤ n) :
    rookCount (diagonal n l k) =
      ∑ E : SpecialMatchings (diagonal n l k), Fintype.card (MatchingPlacements E) := by
  classical
  rw [rookCount_eq_sum_mixedChoices]
  apply Finset.sum_congr rfl
  intro E _
  rw [card_matchingPlacements_diagonal hl hr]
  have hb : l + k ≤ n := by omega
  simp_rw [(card_ordinary_diagonal hb).1, (card_ordinary_diagonal hb).2,
    card_downChoice_cells_diagonal hl hr, card_acrossChoice_cells_diagonal hl hr, ite_true]
  have ht := card_matching_le (E := E) hb
  have eq : n - k - (2 * k - E.val.card) = n - 3 * k + E.val.card := by omega
  simp [eq, mul_assoc]

/-- The empty special-intersection matching. -/
def emptyMatching (W : Finset (Cell n)) : SpecialMatchings W :=
  ⟨∅, ⟨Finset.empty_subset _, by simp, by simp⟩⟩

private theorem centralLeft_le (h : 3 * k ≤ n) : k ≤ centralLeft n k := by
  unfold centralLeft
  omega

private theorem centralRight_room (h : 3 * k ≤ n) : centralLeft n k + 2 * k ≤ n := by
  unfold centralLeft
  omega

private theorem centralRight_eq_ceil (h : k ≤ n) :
    centralRight n k = (n - k + 1) / 2 := by
  unfold centralRight centralLeft
  omega

private theorem centralLeft_le_right (h : k ≤ n) : centralLeft n k ≤ centralRight n k := by
  rw [centralRight_eq_ceil h]
  unfold centralLeft
  omega

private theorem card_centered_black (h : k ≤ n) :
    ((Finset.univ : Finset (Cell n)) \ centeredDiagonal n k).card = k := by
  let l := centralLeft n k
  let diag : Fin n ↪ Cell n := ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩
  have eq : (Finset.univ : Finset (Cell n)) \ centeredDiagonal n k =
      (band n l k).map diag := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, centeredDiagonal, mem_diagonal,
      not_not, Finset.mem_map, mem_band]
    constructor
    · rintro ⟨he, hi⟩
      exact ⟨c.1, hi, Prod.ext rfl he⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨rfl, hi⟩
  rw [eq, Finset.card_map, card_band]
  dsimp [l, centralLeft]
  omega

def diagonalBase (n k : ℕ) : ℕ :=
  ((centralLeft n k).descFactorial k * (centralRight n k).descFactorial k)^2 *
    (n - 3 * k)!

private theorem diagonalBase_pos (h : 3 * k ≤ n) : 0 < diagonalBase n k := by
  have hl := centralLeft_le h
  have hr := hl.trans (centralLeft_le_right (show k ≤ n by omega))
  exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr hl)
    (Nat.descFactorial_pos.mpr hr))) (Nat.factorial_pos _)

private theorem card_centered_no_special (h : 3 * k ≤ n) :
    Fintype.card (MatchingPlacements (emptyMatching (centeredDiagonal n k))) =
      diagonalBase n k := by
  classical
  let l := centralLeft n k
  let E := emptyMatching (diagonal n l k)
  change Fintype.card (MatchingPlacements E) = _
  have hb : l + k ≤ n := by
    have := centralRight_room h
    dsimp [l]
    omega
  have h₁ (b : Bool) : unmatched E b = band n l k := by
    simp [unmatched, E, emptyMatching, l]
  have h₂ (b : Bool) : unmatched (flipMatching E) b = band n l k := by
    simp [unmatched, E, emptyMatching, flipMatching, flipSet, l]
  rw [card_matchingPlacements_diagonal (centralLeft_le h) (centralRight_room h),
    card_acrossChoice_diagonal (centralLeft_le h) (centralRight_room h),
    card_downChoice_diagonal (centralLeft_le h) (centralRight_room h)]
  rw [h₁ false, h₁ true, h₂ false, h₂ true, card_band hb]
  simp [diagonalBase, centralRight, E, emptyMatching, pow_two, l]

private theorem rookCount_centered_zero (n : ℕ) : rookCount (centeredDiagonal n 0) = n ! := by
  have hw : centeredDiagonal n 0 = Finset.univ := by
    ext c
    simp only [centeredDiagonal, mem_diagonal, InBand, Nat.add_zero, Finset.mem_univ, iff_true]
    omega
  rw [hw, rookCount_univ]

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
