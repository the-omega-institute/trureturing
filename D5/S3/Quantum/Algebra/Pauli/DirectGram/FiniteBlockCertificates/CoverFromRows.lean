/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/CoverFromRows
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_cover_of_rows_and_dimension_sum consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/CoverFromRows.holo_cover_of_rows_and_dimension_sum
   digest: Exact holo_cover_of_rows_and_dimension_sum prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverQueries
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-! Source-only composition proposal. Kernel acceptance has not been checked.
The conclusions retain the original exact inverse-map Boolean checks. -/

noncomputable section

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteBlockCertificates.CoverFromRows

open Quartic DirectBlockAssembly

/-- The two recorded forward inverses distinguish every actual dependent row. -/
theorem rowIndex_injective {α : Type*} {B : BlockCoordinates α}
    (hcode : ∀ k i, B.code (B.row k i) = k.val)
    (hposition : ∀ k i, (B.location (B.row k i)).localIndex = i.val) :
    Function.Injective B.rowIndex := by
  rintro ⟨k,i⟩ ⟨l,j⟩ he
  have hk : k = l := by
    apply Fin.ext
    have hc := congrArg B.code he
    simpa only [BlockCoordinates.rowIndex,hcode] using hc
  subst l
  have hi : i = j := by
    apply Fin.ext
    have hp := congrArg (fun a => (B.location a).localIndex) he
    simpa only [BlockCoordinates.rowIndex,hposition] using hp
  subst j
  rfl

/-- The carrier is the actual sigma type of representative rows. -/
theorem rowIndex_surjective_of_dimension_sum {α : Type*} [Fintype α]
    {B : BlockCoordinates α}
    (hcode : ∀ k i, B.code (B.row k i) = k.val)
    (hposition : ∀ k i, (B.location (B.row k i)).localIndex = i.val)
    (hsum : (∑ k : Fin 256, (B.gram k.val).dimension) = Fintype.card α) :
    Function.Surjective B.rowIndex := by
  classical
  have hcard : Fintype.card B.Rows = Fintype.card α := by
    simpa only [BlockCoordinates.Rows,Fintype.card_sigma,Fintype.card_fin] using hsum
  exact ((Fintype.bijective_iff_injective_and_card B.rowIndex).2
    ⟨rowIndex_injective hcode hposition,hcard⟩).2

/-- Sorted pairs are exactly the lower-triangular dependent finite carrier. -/
def pairEquivLowerTriangle : Pair ≃ (Σ c : Fin 67, Fin (c.val + 1)) where
  toFun p := ⟨p.val.2,⟨p.val.1.val,Nat.lt_succ_of_le p.property⟩⟩
  invFun q :=
    ⟨(⟨q.2.val,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.2.isLt) q.1.isLt⟩,q.1),
      Nat.le_of_lt_succ q.2.isLt⟩
  left_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl
  right_inv := by
    rintro ⟨c,a⟩
    rfl

/-- This check sums 67 small dimensions, without decoding a literal array. -/
theorem pair_card : Fintype.card Pair = 2278 := by
  calc
    Fintype.card Pair = Fintype.card (Σ c : Fin 67, Fin (c.val + 1)) :=
      Fintype.card_congr pairEquivLowerTriangle
    _ = (∑ c : Fin 67, (c.val + 1)) := by
      simp only [Fintype.card_sigma,Fintype.card_fin]
    _ = 2278 := by decide +kernel

theorem ordered_pair_card : Fintype.card (CoeffIndex × CoeffIndex) = 4489 := by
  simp only [Fintype.card_prod,Fintype.card_fin]

/-- Sixteen-code subtotals keep the concrete dimension calculation small. -/
theorem sum_fin256_blocks16 (f : Fin 256 → Nat) :
    (∑ k : Fin 256, f k) =
      ∑ a : Fin 16, ∑ b : Fin 16, f ((@finProdFinEquiv 16 16) (a,b)) := by
  let e : (Fin 16 × Fin 16) ≃ Fin 256 := finProdFinEquiv
  rw [← e.sum_comp f,Fintype.sum_prod_type]

/-- Reuse the accepted generic query composition with the row's existing facts. -/
theorem holo_cover_of_sound_row (D : DirectQuarticRaw) (k : Fin 256)
    (i : Fin ((holoCoordinates D).gram k.val).dimension)
    (h : HoloRowSound D k i) :
    checkHoloCover D ((holoCoordinates D).row k i) = true := by
  have hn : D.holoMaps[k.val]!.pairNumbers[i.val]! < 2278 := by
    rw [← h.2.1]
    exact h.2.2.1
  exact holo_cover_of_queries D ((holoCoordinates D).row k i) k.val
    D.holoMaps[k.val]!.representative i.val
    ((holoCoordinates D).gram k.val).dimension
    D.holoMaps[k.val]!.pairNumbers[i.val]!
    h.2.2.2.1 h.2.2.2.2.1 rfl rfl rfl h.2.1 h.1 k.isLt i.isLt hn

theorem mixed_cover_of_sound_row (D : DirectQuarticRaw) (k : Fin 256)
    (i : Fin ((mixedCoordinates D).gram k.val).dimension)
    (h : MixedRowSound D k i) :
    checkMixedCover D ((mixedCoordinates D).row k i) = true := by
  exact mixed_cover_of_queries D ((mixedCoordinates D).row k i) k.val
    D.mixedMaps[k.val]!.representative i.val
    ((mixedCoordinates D).gram k.val).dimension
    D.mixedMaps[k.val]!.pairNumbers[i.val]!
    h.2.2.1 h.2.2.2.1 rfl rfl rfl k.isLt i.isLt h.2.1 rfl

/-- No literal coverage query is needed once all original forward rows and
the exact total dimension have been checked. -/
theorem holo_cover_of_rows_and_dimension_sum (D : DirectQuarticRaw)
    (hh : ∀ k i, HoloRowSound D k i)
    (hsum : (∑ k : Fin 256, ((holoCoordinates D).gram k.val).dimension) = 2278)
    (p : Pair) : checkHoloCover D p = true := by
  have hsurj : Function.Surjective (holoCoordinates D).rowIndex :=
    rowIndex_surjective_of_dimension_sum
      (fun k i => (hh k i).2.2.2.1)
      (fun k i => (hh k i).2.2.2.2.1)
      (hsum.trans pair_card.symm)
  obtain ⟨⟨k,i⟩,hp⟩ := hsurj p
  change (holoCoordinates D).row k i = p at hp
  rw [← hp]
  exact holo_cover_of_sound_row D k i (hh k i)

theorem mixed_cover_of_rows_and_dimension_sum (D : DirectQuarticRaw)
    (hm : ∀ k i, MixedRowSound D k i)
    (hsum : (∑ k : Fin 256, ((mixedCoordinates D).gram k.val).dimension) = 4489)
    (p : CoeffIndex × CoeffIndex) : checkMixedCover D p = true := by
  have hsurj : Function.Surjective (mixedCoordinates D).rowIndex :=
    rowIndex_surjective_of_dimension_sum
      (fun k i => (hm k i).2.2.1)
      (fun k i => (hm k i).2.2.2.1)
      (hsum.trans ordered_pair_card.symm)
  obtain ⟨⟨k,i⟩,hp⟩ := hsurj p
  change (mixedCoordinates D).row k i = p at hp
  rw [← hp]
  exact mixed_cover_of_sound_row D k i (hm k i)

/-- The original five-class Boolean certificate is retained verbatim. -/
theorem checkBlockMaps_of_rows_and_dimension_sums (D : DirectQuarticRaw)
    (hs : RawShape D)
    (hh : ∀ k i, HoloRowSound D k i) (hm : ∀ k i, MixedRowSound D k i)
    (hhol : (∑ k : Fin 256, ((holoCoordinates D).gram k.val).dimension) = 2278)
    (hmix : (∑ k : Fin 256, ((mixedCoordinates D).gram k.val).dimension) = 4489) :
    checkBlockMaps D = true :=
  checkBlockMaps_of_shards D hs hh hm
    (holo_cover_of_rows_and_dimension_sum D hh hhol)
    (mixed_cover_of_rows_and_dimension_sum D hm hmix)

end PauliDirectGramDraft.FiniteBlockCertificates.CoverFromRows
