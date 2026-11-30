/- GID: D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/AtlasThickness/DimensionLower
   mirror-E: none(waiver:symbolic-order-dimension-lower-bound-proof)
   anchors: []
   utility: none
   digest: Every realizer of a positive-length word order requires at least three ranks. -/

import D5.S3.Combinatorics.Poset.AtlasThickness.WordOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Poset.AtlasThickness

/-- With a common tail, the three diagonal lower-upper pairs of first letters
each need a reversing rank. The off-diagonal comparabilities force these
ranks to be distinct. -/
theorem no_small_realizer {m d : ℕ} (hm : 0 < m) (hd : d < 3) : ¬ HasRealizer m d := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m =>
    rintro ⟨rank, -, realizes⟩
    let tail : Word m := Nat.rec (motive := Word) () (fun _ rest => ((0, false), rest)) m
    let lower (i : Fin 3) : Word (m + 1) := ((i, false), tail)
    let upper (i : Fin 3) : Word (m + 1) := ((i, true), tail)
    have diagonal (i : Fin 3) : ¬ wordLE (m + 1) (lower i) (upper i) := by
      simp [wordLE, lower, upper]
    have offDiagonal {i j : Fin 3} (hij : i ≠ j) :
        wordLE (m + 1) (lower i) (upper j) :=
      Or.inl ⟨rfl, rfl, hij⟩
    have hasReversal (i : Fin 3) : ∃ k, rank k (upper i) < rank k (lower i) := by
      by_contra h
      exact diagonal i ((realizes _ _).2 fun k => Nat.le_of_not_gt fun hk => h ⟨k, hk⟩)
    let reversingRank (i : Fin 3) : Fin d := Classical.choose (hasReversal i)
    have reverses (i : Fin 3) :
        rank (reversingRank i) (upper i) < rank (reversingRank i) (lower i) :=
      Classical.choose_spec (hasReversal i)
    have injectiveReversingRank : Function.Injective reversingRank := by
      intro i j sameRank
      by_contra hij
      have crossIJ := (realizes _ _).1 (offDiagonal hij) (reversingRank i)
      have crossJI := (realizes _ _).1 (offDiagonal (Ne.symm hij)) (reversingRank i)
      have reverseJ := reverses j
      rw [← sameRank] at reverseJ
      exact Nat.not_lt_of_ge (crossIJ.trans (reverseJ.le.trans crossJI)) (reverses i)
    have cardBound : 3 ≤ d := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective reversingRank injectiveReversingRank
    exact (Nat.not_lt_of_ge cardBound) hd

end D5.S3.Combinatorics.Poset.AtlasThickness
