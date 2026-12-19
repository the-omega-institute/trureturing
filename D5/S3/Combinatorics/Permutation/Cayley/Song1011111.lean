/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1011111
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1011111
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The block-size characterization of scattered 1111 avoidance. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1011111

open MaximumAvoidanceRefutation Finset
set_option autoImplicit false

@[expose] public def pattern1111 : CayleyWord 4 := ⟨1, fun _ => 0, by
  intro a
  exact ⟨0, Subsingleton.elim _ _⟩⟩

/-- The exact condition on the blocks in the 1111 species of Song, Proposition 3.1. -/
public theorem avoids_1111_iff_block_card_le_three {n k : ℕ} (w : Fin n → Fin k) :
    ¬ Contains pattern1111.2.1 w ↔
      ∀ a : Fin k, ((univ : Finset (Fin n)).filter fun i => w i = a).card ≤ 3 := by
  constructor
  · intro hw a
    by_contra hn
    let S := (univ : Finset (Fin n)).filter fun i => w i = a
    have hS : 4 ≤ S.card := by
      change ¬ S.card ≤ 3 at hn
      omega
    let e : Fin 4 ↪o Fin n :=
      (Fin.castLEOrderEmb hS).trans (S.orderEmbOfFin rfl)
    have hval (i : Fin 4) : w (e i) = a :=
      (mem_filter.mp (S.orderEmbOfFin_mem rfl (Fin.castLE hS i))).2
    apply hw
    refine ⟨e, e.strictMono, fun i j _ => ?_⟩
    rw [hval i, hval j]
    simp [pattern1111]
  · rintro hs ⟨e, he, hp⟩
    let a := w (e 0)
    let S := (univ : Finset (Fin n)).filter fun i => w i = a
    have hm (i : Fin 4) : e i ∈ S := by
      change e i ∈ (univ : Finset (Fin n)).filter (fun j => w j = a)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases eq_or_ne i 0 with rfl | hi
      · rfl
      · exact ((hp 0 i (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hi))).2.mpr rfl).symm
    let f : Fin 4 → S := fun i => ⟨e i, hm i⟩
    have hf : Function.Injective f := fun _ _ h => he.injective (congrArg Subtype.val h)
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, Fintype.card_coe] at hc
    have h := hs a
    change S.card ≤ 3 at h
    omega

end D5.S3.Combinatorics.Permutation.Cayley.Song1011111
