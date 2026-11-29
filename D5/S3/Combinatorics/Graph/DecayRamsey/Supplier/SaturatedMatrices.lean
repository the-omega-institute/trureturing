/- GID: D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Saturated matrices and stage Ramsey lower bounds. -/

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

/-
Adapted from LeanPool/MulticolorTriangleRamsey.lean at
2c977d55c4bff8cde334058fee22200999d67a8b, lines 1618–2309.
Original source: openai/ten-proofs at 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6.
The port separates declarations into modules and keeps their proof bodies.
The full licenses and NOTICE are in docs/reports/licenses under
openai-multicolor-triangle-ramsey-LICENSE.txt,
lean-pool-multicolor-triangle-ramsey-LICENSE.txt, and
lean-pool-multicolor-triangle-ramsey-NOTICE.txt.
Use the equivalent declaration directly when it is present in this
repository's pinned Lean dependency closure.
-/

module

public import D5.S3.Combinatorics.Graph.DecayRamsey.Supplier.RecursiveColoring
public import OmegaBuild.Commands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Pigeonhole

compile_only_with_mathlib

/-! # Saturated matrices and stage Ramsey lower bounds -/

@[expose] public section

namespace ErdosProblems.MulticolourTriangleRamsey

open Filter Finset SimpleGraph
open scoped Topology

/-- Every word is matched in some coordinate by at least `s` rows of a matrix. -/
def IsSaturated {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H) : Prop :=
  ∀ T : Finset (Fin m → Fin H), T.card = m + 1 →
    ∃ row : Fin s, ∀ symbol : Fin H,
      ∃ column ∈ T, A row column = symbol

/-- A matrix row agrees with a word in at least one coordinate. -/
def RowCovers {H m : ℕ}
    (T : Finset (Fin m → Fin H))
    (row : (Fin m → Fin H) → Fin H) : Prop :=
  ∀ symbol : Fin H, ∃ column ∈ T, row column = symbol

/-- Rows that fail to cover a fixed word. -/
noncomputable def badSaturationRows (H m : ℕ)
    (T : Finset (Fin m → Fin H)) :
    Finset ((Fin m → Fin H) → Fin H) := by
  classical
  exact Finset.univ.filter (fun row => ¬ RowCovers T row)

/-- Rows omitting a chosen symbol from all coordinates. -/
noncomputable def missingSymbolRows (H m : ℕ)
    (T : Finset (Fin m → Fin H)) (symbol : Fin H) :
    Finset ((Fin m → Fin H) → Fin H) := by
  classical
  exact Fintype.piFinset fun column =>
    if column ∈ T then (Finset.univ : Finset (Fin H)).erase symbol
    else Finset.univ

theorem mem_missingSymbolRows (H m : ℕ)
    (T : Finset (Fin m → Fin H)) (symbol : Fin H)
    (row : (Fin m → Fin H) → Fin H) :
    row ∈ missingSymbolRows H m T symbol ↔
      ∀ column ∈ T, row column ≠ symbol := by
  classical
  rw [missingSymbolRows, Fintype.mem_piFinset]
  constructor
  · intro hrow column hcolumn
    simpa [hcolumn] using hrow column
  · intro hrow column
    by_cases hcolumn : column ∈ T
    · simpa [hcolumn] using hrow column hcolumn
    · simp [hcolumn]

theorem card_missingSymbolRows (H m : ℕ)
    (T : Finset (Fin m → Fin H)) (symbol : Fin H) :
    (missingSymbolRows H m T symbol).card =
      (H - 1) ^ T.card * H ^ (H ^ m - T.card) := by
  classical
  calc
    (missingSymbolRows H m T symbol).card =
        ∏ column : Fin m → Fin H,
          if column ∈ T then H - 1 else H := by
      rw [missingSymbolRows, Fintype.card_piFinset]
      apply Finset.prod_congr rfl
      intro column _
      split_ifs <;> simp
    _ = (H - 1) ^ T.card * H ^ (H ^ m - T.card) := by
      rw [Finset.prod_ite]
      simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset]

theorem card_badSaturationRows_le (H m : ℕ)
    (T : Finset (Fin m → Fin H)) :
    (badSaturationRows H m T).card ≤
      H * ((H - 1) ^ T.card * H ^ (H ^ m - T.card)) := by
  classical
  have hsubset : badSaturationRows H m T ⊆
      (Finset.univ : Finset (Fin H)).biUnion
        (fun symbol => missingSymbolRows H m T symbol) := by
    intro row hrow
    have hbad : ¬ RowCovers T row := by
      simpa [badSaturationRows] using hrow
    unfold RowCovers at hbad
    push Not at hbad
    obtain ⟨symbol, hsymbol⟩ := hbad
    exact Finset.mem_biUnion.mpr
      ⟨symbol, Finset.mem_univ symbol,
        (mem_missingSymbolRows H m T symbol row).mpr hsymbol⟩
  calc
    (badSaturationRows H m T).card ≤
        ((Finset.univ : Finset (Fin H)).biUnion
          (fun symbol => missingSymbolRows H m T symbol)).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ symbol : Fin H, (missingSymbolRows H m T symbol).card :=
      Finset.card_biUnion_le
    _ = H * ((H - 1) ^ T.card * H ^ (H ^ m - T.card)) := by
      simp [card_missingSymbolRows]

theorem missing_symbol_power_bound (H m : ℕ) (hH : 2 ≤ H)
    (hm : 2 * (H : ℝ) * Real.log (H : ℝ) ≤ (m : ℝ)) :
    (H : ℝ) ^ 2 * ((H : ℝ) - 1) ^ (m + 1) <
      (H : ℝ) ^ (m + 1) := by
  have hHpos : 0 < (H : ℝ) := by
    exact_mod_cast (show 0 < H by omega)
  have hfrac_nonneg : 0 ≤ 1 - 1 / (H : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hHpos).mpr
    norm_num
    exact_mod_cast (show 1 ≤ H by omega)
  have hfrac_exp : 1 - 1 / (H : ℝ) ≤
      Real.exp (-(1 / (H : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (H : ℝ)))]
  have hfrac_strict :
      (1 - 1 / (H : ℝ)) ^ (m + 1) < ((H : ℝ) ^ 2)⁻¹ := by
    calc
      (1 - 1 / (H : ℝ)) ^ (m + 1) ≤
          Real.exp (-(1 / (H : ℝ))) ^ (m + 1) :=
        pow_le_pow_left₀ hfrac_nonneg hfrac_exp _
      _ = Real.exp (-((m + 1 : ℕ) : ℝ) / (H : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ < Real.exp (-2 * Real.log (H : ℝ)) := by
        apply Real.exp_strictMono
        apply (div_lt_iff₀ hHpos).mpr
        push_cast
        nlinarith
      _ = ((H : ℝ) ^ 2)⁻¹ := by
        rw [show -2 * Real.log (H : ℝ) =
          -(Real.log (H : ℝ) + Real.log (H : ℝ)) by ring]
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hHpos, ← pow_two]
  have hidentity : 1 - 1 / (H : ℝ) = ((H : ℝ) - 1) / H := by
    field_simp
  rw [hidentity, div_pow] at hfrac_strict
  have hcross := (div_lt_div_iff₀
    (pow_pos hHpos (m + 1)) (pow_pos hHpos 2)).mp
      (show ((H : ℝ) - 1) ^ (m + 1) / (H : ℝ) ^ (m + 1) <
        1 / (H : ℝ) ^ 2 by simpa [one_div] using hfrac_strict)
  simpa [mul_comm] using hcross

theorem missing_symbol_power_bound_nat (H m : ℕ) (hH : 2 ≤ H)
    (hm : 2 * (H : ℝ) * Real.log (H : ℝ) ≤ (m : ℝ)) :
    H ^ 2 * (H - 1) ^ (m + 1) < H ^ (m + 1) := by
  have hreal := missing_symbol_power_bound H m hH hm
  have hcast :
      ((H ^ 2 * (H - 1) ^ (m + 1) : ℕ) : ℝ) <
        ((H ^ (m + 1) : ℕ) : ℝ) := by
    simpa [Nat.cast_sub (show 1 ≤ H by omega)] using hreal
  exact_mod_cast hcast

theorem card_badSaturationRows_mul_lt (H m : ℕ) (hH : 2 ≤ H)
    (hm : 2 * (H : ℝ) * Real.log (H : ℝ) ≤ (m : ℝ))
    (T : Finset (Fin m → Fin H)) (hT : T.card = m + 1) :
    (badSaturationRows H m T).card * H < H ^ (H ^ m) := by
  have hcolumns : m + 1 ≤ H ^ m := by
    calc
      m + 1 = T.card := hT.symm
      _ ≤ Fintype.card (Fin m → Fin H) := Finset.card_le_univ T
      _ = H ^ m := by simp
  have hremaining : 0 < H ^ (H ^ m - (m + 1)) := by
    exact pow_pos (show 0 < H by omega) _
  calc
    (badSaturationRows H m T).card * H ≤
        (H * ((H - 1) ^ T.card * H ^ (H ^ m - T.card))) * H :=
      Nat.mul_le_mul_right H (card_badSaturationRows_le H m T)
    _ = (H ^ 2 * (H - 1) ^ (m + 1)) *
          H ^ (H ^ m - (m + 1)) := by rw [hT]; ring
    _ < H ^ (m + 1) * H ^ (H ^ m - (m + 1)) :=
      Nat.mul_lt_mul_of_pos_right
        (missing_symbol_power_bound_nat H m hH hm) hremaining
    _ = H ^ (H ^ m) := by
      rw [← pow_add]
      congr 1
      omega

theorem card_badSaturationRows_lt_pow (H m : ℕ) (hH : 2 ≤ H)
    (hm : 2 * (H : ℝ) * Real.log (H : ℝ) ≤ (m : ℝ))
    (T : Finset (Fin m → Fin H)) (hT : T.card = m + 1) :
    (badSaturationRows H m T).card < H ^ (H ^ m - 1) := by
  have hpositive : 0 < H ^ m := pow_pos (show 0 < H by omega) _
  have hpower : H ^ (H ^ m) = H ^ (H ^ m - 1) * H := by
    rw [← pow_succ]
    congr 1
    omega
  have hrows := card_badSaturationRows_mul_lt H m hH hm T hT
  rw [hpower] at hrows
  exact (Nat.mul_lt_mul_right (show 0 < H by omega)).mp hrows

/-- Matrices for which some word is covered by fewer than `s` rows. -/
noncomputable def badSaturationMatrices (H m s : ℕ)
    (T : Finset (Fin m → Fin H)) :
    Finset (Fin s → (Fin m → Fin H) → Fin H) :=
  Fintype.piFinset fun _ : Fin s => badSaturationRows H m T

theorem card_badSaturationMatrices (H m s : ℕ)
    (T : Finset (Fin m → Fin H)) :
    (badSaturationMatrices H m s T).card =
      (badSaturationRows H m T).card ^ s := by
  classical
  simp [badSaturationMatrices, Fintype.card_piFinset]

theorem exists_saturated_of_bad_row_union_bound (H m s : ℕ)
    (hbound :
      (∑ T ∈
          (Finset.univ : Finset (Fin m → Fin H)).powersetCard (m + 1),
        (badSaturationRows H m T).card ^ s) <
          Fintype.card (Fin s → (Fin m → Fin H) → Fin H)) :
    ∃ A : Fin s → (Fin m → Fin H) → Fin H, IsSaturated A := by
  classical
  by_contra hno
  push Not at hno
  let columnSets : Finset (Finset (Fin m → Fin H)) :=
    (Finset.univ : Finset (Fin m → Fin H)).powersetCard (m + 1)
  have hcover :
      (Finset.univ : Finset (Fin s → (Fin m → Fin H) → Fin H)) ⊆
        columnSets.biUnion (fun T => badSaturationMatrices H m s T) := by
    intro A _
    have hA := hno A
    unfold IsSaturated at hA
    push Not at hA
    obtain ⟨T, hTcard, hrows⟩ := hA
    apply Finset.mem_biUnion.mpr
    refine ⟨T, ?_, ?_⟩
    · simp [columnSets, hTcard]
    · simp only [badSaturationMatrices, Fintype.mem_piFinset,
        badSaturationRows, Finset.mem_filter, Finset.mem_univ, true_and]
      intro row
      unfold RowCovers
      intro hcover_row
      obtain ⟨symbol, hmissing⟩ := hrows row
      obtain ⟨column, hcolumn, heq⟩ := hcover_row symbol
      exact hmissing column hcolumn heq
  have hcard :
      Fintype.card (Fin s → (Fin m → Fin H) → Fin H) ≤
        ∑ T ∈ columnSets, (badSaturationMatrices H m s T).card := by
    calc
      Fintype.card (Fin s → (Fin m → Fin H) → Fin H) =
          (Finset.univ : Finset (Fin s → (Fin m → Fin H) → Fin H)).card := by
            simp
      _ ≤ (columnSets.biUnion
        (fun T => badSaturationMatrices H m s T)).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ T ∈ columnSets, (badSaturationMatrices H m s T).card :=
        Finset.card_biUnion_le
  simp_rw [card_badSaturationMatrices] at hcard
  change
    Fintype.card (Fin s → (Fin m → Fin H) → Fin H) ≤
      ∑ T ∈
        (Finset.univ : Finset (Fin m → Fin H)).powersetCard (m + 1),
          (badSaturationRows H m T).card ^ s at hcard
  exact (Nat.not_lt_of_ge hcard) hbound

theorem exists_saturated_matrix (H m : ℕ) (hH : 2 ≤ H)
    (hm : 2 * (H : ℝ) * Real.log (H : ℝ) ≤ (m : ℝ)) :
    ∃ A : Fin (m * (m + 1) + 1) → (Fin m → Fin H) → Fin H,
      IsSaturated A := by
  classical
  let s := m * (m + 1) + 1
  let columnSets : Finset (Finset (Fin m → Fin H)) :=
    (Finset.univ : Finset (Fin m → Fin H)).powersetCard (m + 1)
  apply exists_saturated_of_bad_row_union_bound H m s
  have hterms : ∀ T ∈ columnSets,
      (badSaturationRows H m T).card ^ s ≤
        (H ^ (H ^ m - 1)) ^ s := by
    intro T hT
    have hcard : T.card = m + 1 :=
      (Finset.mem_powersetCard.mp hT).2
    exact Nat.pow_le_pow_left
      (card_badSaturationRows_lt_pow H m hH hm T hcard).le s
  have hnumber : columnSets.card ≤ (H ^ m) ^ (m + 1) := by
    dsimp [columnSets]
    simpa using Nat.choose_le_pow (H ^ m) (m + 1)
  have hpositive : 0 < H ^ m := pow_pos (show 0 < H by omega) _
  change
    (∑ T ∈ columnSets, (badSaturationRows H m T).card ^ s) <
      Fintype.card (Fin s → (Fin m → Fin H) → Fin H)
  calc
    (∑ T ∈ columnSets, (badSaturationRows H m T).card ^ s) ≤
        columnSets.card * (H ^ (H ^ m - 1)) ^ s := by
      calc
        (∑ T ∈ columnSets, (badSaturationRows H m T).card ^ s) ≤
            ∑ _T ∈ columnSets, (H ^ (H ^ m - 1)) ^ s := by
          exact Finset.sum_le_sum fun T hT => hterms T hT
        _ = columnSets.card * (H ^ (H ^ m - 1)) ^ s := by simp
    _ ≤ (H ^ m) ^ (m + 1) * (H ^ (H ^ m - 1)) ^ s :=
      Nat.mul_le_mul_right _ hnumber
    _ = H ^ (m * (m + 1) + (H ^ m - 1) * s) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
    _ < H ^ (H ^ m * s) := by
      apply Nat.pow_lt_pow_right (show 1 < H by omega)
      calc
        m * (m + 1) + (H ^ m - 1) * s <
            s + (H ^ m - 1) * s := by
          apply Nat.add_lt_add_right
          dsimp [s]
          omega
        _ = 1 * s + (H ^ m - 1) * s := by simp
        _ = (1 + (H ^ m - 1)) * s := by rw [Nat.add_mul]
        _ = H ^ m * s := by
          congr 1
          omega
    _ = Fintype.card (Fin s → (Fin m → Fin H) → Fin H) := by
      simp [← pow_mul]

/-- The width parameter used for the saturated-matrix construction. -/
noncomputable def saturatedMatrixWidth (H : ℕ) : ℕ :=
  ⌈2 * (H : ℝ) * Real.log (H : ℝ)⌉₊

/-- The row-count parameter used for the saturated-matrix construction. -/
noncomputable def saturatedMatrixRows (H : ℕ) : ℕ :=
  saturatedMatrixWidth H * (saturatedMatrixWidth H + 1) + 1

theorem exists_saturated_matrix_ceil (H : ℕ) (hH : 2 ≤ H) :
    ∃ A : Fin (saturatedMatrixRows H) →
        (Fin (saturatedMatrixWidth H) → Fin H) → Fin H,
      IsSaturated A := by
  have hwidth :
      2 * (H : ℝ) * Real.log (H : ℝ) ≤
        (saturatedMatrixWidth H : ℝ) := by
    exact Nat.le_ceil _
  simpa [saturatedMatrixRows] using
    exists_saturated_matrix H (saturatedMatrixWidth H) hH hwidth

/-- Columns on which a matrix row differs from a prescribed word. -/
noncomputable def exceptionalColumns {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H)
    (y : Fin s → Fin H) : Finset (Fin m → Fin H) := by
  classical
  exact Finset.univ.filter (fun z => ∀ row : Fin s, A row z ≠ y row)

theorem mem_exceptionalColumns {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H)
    (y : Fin s → Fin H) (z : Fin m → Fin H) :
    z ∈ exceptionalColumns A y ↔
      ∀ row : Fin s, A row z ≠ y row := by
  classical
  simp [exceptionalColumns]

theorem card_exceptionalColumns_le {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H)
    (hA : IsSaturated A) (y : Fin s → Fin H) :
    (exceptionalColumns A y).card ≤ m := by
  classical
  by_contra hnot
  have hcard : m + 1 ≤ (exceptionalColumns A y).card := by
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨row, hrow⟩ := hA T hTcard
  obtain ⟨z, hzT, hz⟩ := hrow (y row)
  have hzexception : z ∈ exceptionalColumns A y := hTsub hzT
  exact (mem_exceptionalColumns A y z).mp hzexception row hz

/-- An enumeration of the exceptional columns for one row. -/
noncomputable def exceptionalColumnIndex {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H)
    (hA : IsSaturated A) (y : Fin s → Fin H) :
    (exceptionalColumns A y) ↪ Fin m :=
  (Finset.equivFin (exceptionalColumns A y)).toEmbedding.trans
    (Fin.castLEEmb (card_exceptionalColumns_le A hA y))

/-- A word obtained by reading one selected matrix row. -/
def backwardGuess {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H)
    (hms : m ≤ s) (x : Fin s → Fin H) : Fin s → Fin H :=
  fun row => A row (fun coordinate => x (Fin.castLE hms coordinate))

/-- A word chosen to disagree with a target on its exceptional columns. -/
noncomputable def forwardGuess {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H)
    (hA : IsSaturated A) (hH : 0 < H) (hms : m ≤ s)
    (y : Fin s → Fin H) (row : Fin s) : Fin H := by
  classical
  let index := exceptionalColumnIndex A hA y
  exact
    if h : ∃ z : exceptionalColumns A y,
        Fin.castLE hms (index z) = row then
      (Classical.choose h).val (index (Classical.choose h))
    else
      ⟨0, hH⟩

theorem saturated_coordinate_covering {H m s : ℕ}
    (A : Fin s → (Fin m → Fin H) → Fin H)
    (hA : IsSaturated A) (hH : 0 < H) (hms : m ≤ s) :
    ∃ f g : (Fin s → Fin H) → (Fin s → Fin H),
      ∀ x y : Fin s → Fin H,
        (∃ row : Fin s, x row = f y row) ∨
        (∃ row : Fin s, y row = g x row) := by
  classical
  refine ⟨forwardGuess A hA hH hms, backwardGuess A hms, ?_⟩
  intro x y
  by_cases hback : ∃ row : Fin s, y row = backwardGuess A hms x row
  · exact Or.inr hback
  · left
    let z : Fin m → Fin H := fun coordinate => x (Fin.castLE hms coordinate)
    have hz : z ∈ exceptionalColumns A y := by
      apply (mem_exceptionalColumns A y z).mpr
      intro row heq
      apply hback
      refine ⟨row, ?_⟩
      simpa [backwardGuess, z] using heq.symm
    let ez : exceptionalColumns A y := ⟨z, hz⟩
    let index := exceptionalColumnIndex A hA y
    let row : Fin s := Fin.castLE hms (index ez)
    refine ⟨row, ?_⟩
    have hexists : ∃ w : exceptionalColumns A y,
        Fin.castLE hms (index w) = row := ⟨ez, rfl⟩
    have hindex : index (Classical.choose hexists) = index ez :=
      Fin.castLE_injective hms (Classical.choose_spec hexists)
    have hchosen : Classical.choose hexists = ez := index.injective hindex
    change x row =
      if h : ∃ w : exceptionalColumns A y,
          Fin.castLE hms (index w) = row then
        (Classical.choose h).val (index (Classical.choose h))
      else
        ⟨0, hH⟩
    rw [dite_eq_left hexists, hchosen]

theorem exists_coordinate_covering (H : ℕ) (hH : 2 ≤ H) :
    ∃ f g : (Fin (saturatedMatrixRows H) → Fin H) →
        (Fin (saturatedMatrixRows H) → Fin H),
      IsCoordinateCovering f g := by
  obtain ⟨A, hA⟩ := exists_saturated_matrix_ceil H hH
  have hwidth : saturatedMatrixWidth H ≤ saturatedMatrixRows H := by
    dsimp [saturatedMatrixRows]
    nlinarith [sq_nonneg (saturatedMatrixWidth H : ℤ)]
  exact saturated_coordinate_covering A hA (by omega) hwidth

theorem exists_recursivePaletteColouring_fin
    {n N t j H : ℕ}
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin (N - t)))
    (htriangle : ∀ colour : Fin (N - t),
      (C.labelGraph colour).CliqueFree 3)
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hH : 2 ≤ H) (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated (saturatedMatrixRows H) family) :
    ∃ C' : SimpleGraph.TopEdgeLabeling
        (Fin (family.card * n)) (Fin N),
      TriangleFree C' ∧
        (∀ colour : Fin N, (C'.labelGraph colour).Colorable (j + 1)) := by
  classical
  obtain ⟨f, g, hcover⟩ := exists_coordinate_covering H hH
  let C' := recursivePaletteColouring C hC hj family hcard hseparated
    f g hcover
  let certificate := recursivePaletteCertificate C htriangle hC hj family
    hcard hseparated f g hcover
  have hproduct : Fintype.card (↥family × Fin n) = family.card * n := by
    simp
  let embedding : Fin (family.card * n) ↪ (↥family × Fin n) :=
    (Fintype.equivFinOfCardEq hproduct).symm.toEmbedding
  refine ⟨C'.pullback embedding, ?_, ?_⟩
  · exact cliqueFree_pullback_embedding C' embedding
      certificate.noMonochromaticTriangle
  · intro colour
    exact colorable_pullback_embedding C' embedding colour
      (certificate.colourGraph_colorable colour)

/-- The unique edge coloring of a singleton vertex set with color zero. -/
def singletonZeroColouring :
    SimpleGraph.TopEdgeLabeling (Fin 1) (Fin 0) := by
  intro edge
  exfalso
  obtain ⟨edge, hedge⟩ := edge
  induction edge using Sym2.inductionOn with
  | _ u v =>
      exact hedge (Subsingleton.elim u v)

/-- A stagewise lower bound on the size of a recursively constructed coloring. -/
def PaletteGrowthBound (a s j n : ℕ) : Prop :=
  (j.factorial : ℝ) ^ (a * s) ≤
    (n : ℝ) * (s : ℝ) ^ j *
      (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^ (s * j) *
      (j.factorial : ℝ) ^ s

theorem paletteGrowthBound_succ {a s j n B : ℕ}
    (hstage : ((j + 1 : ℕ) : ℝ) ^ (a * s) ≤
      (B : ℝ) * (s : ℝ) *
        (Real.exp 1 ^ 2 * (a : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ)) ^ s)
    (hprevious : PaletteGrowthBound a s j n) :
    PaletteGrowthBound a s (j + 1) (B * n) := by
  unfold PaletteGrowthBound at hprevious ⊢
  calc
    (((j + 1).factorial : ℕ) : ℝ) ^ (a * s) =
        ((j + 1 : ℕ) : ℝ) ^ (a * s) *
          (j.factorial : ℝ) ^ (a * s) := by
      simp [Nat.factorial_succ, mul_pow]
    _ ≤
        ((B : ℝ) * (s : ℝ) *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2 *
            ((j + 1 : ℕ) : ℝ)) ^ s) *
        ((n : ℝ) * (s : ℝ) ^ j *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^ (s * j) *
          (j.factorial : ℝ) ^ s) := by
      exact mul_le_mul hstage hprevious (by positivity) (by positivity)
    _ =
        ((B * n : ℕ) : ℝ) * (s : ℝ) ^ (j + 1) *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^ (s * (j + 1)) *
          (((j + 1).factorial : ℕ) : ℝ) ^ s := by
      push_cast
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.mul_succ, pow_add, pow_succ, mul_pow]
      ring

theorem exists_recursivePaletteStage (H a j : ℕ)
    (hH : 2 ≤ H) (ha : 2 ≤ a) (hj : j ≤ H) :
    ∃ (n : ℕ)
      (C : SimpleGraph.TopEdgeLabeling (Fin n)
        (Fin (j * (a * saturatedMatrixRows H)))),
      TriangleFree C ∧
        (∀ colour : Fin (j * (a * saturatedMatrixRows H)),
          (C.labelGraph colour).Colorable (j + 1)) ∧
        PaletteGrowthBound a (saturatedMatrixRows H) j n := by
  classical
  have hs : 0 < saturatedMatrixRows H := by
    simp [saturatedMatrixRows]
  induction j with
  | zero =>
      refine ⟨1, (by simpa using singletonZeroColouring), ?_, ?_, ?_⟩
      · intro colour
        exact Fin.elim0 (by simpa using colour)
      · intro colour
        exact Fin.elim0 (by simpa using colour)
      · simp [PaletteGrowthBound]
  | succ j ih =>
      obtain ⟨n, C, htriangle, hcolour, hgrowth⟩ := ih (by omega)
      obtain ⟨family, hfamily, hseparated, hstage⟩ :=
        exists_stage_palette_packing_exp (j + 1) a
          (saturatedMatrixRows H) (by omega) ha hs
      have hcard :
          ∀ P ∈ family, P.card = a * saturatedMatrixRows H := by
        intro P hP
        exact (Finset.mem_powersetCard.mp (hfamily hP)).2
      have hsubtract :
          (j + 1) * (a * saturatedMatrixRows H) -
            a * saturatedMatrixRows H =
              j * (a * saturatedMatrixRows H) := by
        simp [Nat.succ_mul]
      have hstep := @exists_recursivePaletteColouring_fin
        n ((j + 1) * (a * saturatedMatrixRows H))
        (a * saturatedMatrixRows H) (j + 1) H
      rw [hsubtract] at hstep
      obtain ⟨C', htriangle', hcolour'⟩ :=
        hstep C htriangle hcolour hH hj family hcard hseparated
      exact ⟨family.card * n, C', htriangle', hcolour',
        paletteGrowthBound_succ hstage hgrowth⟩

theorem palette_exp_loss_bound (H a s : ℕ)
    (hH : 2 ≤ H) (ha : 2 ≤ a) (hs : 0 < s)
    (hlogH : Real.log (H : ℝ) ≤ (a : ℝ)) :
    ((H : ℝ) / Real.exp 4) ^ (H * (a * s)) ≤
      ((H : ℝ) / Real.exp 1) ^ (H * ((a - 1) * s)) /
        ((s : ℝ) ^ H *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^ (s * H)) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hepos : 0 < Real.exp 1 ^ 2 * (a : ℝ) ^ 2 := by positivity
  have hbasepos : 0 < (H : ℝ) / Real.exp 1 := by positivity
  have htargetpos :
      0 < ((H : ℝ) / Real.exp 4) ^ (H * (a * s)) := by positivity
  have hsourcepos :
      0 < ((H : ℝ) / Real.exp 1) ^ (H * ((a - 1) * s)) /
        ((s : ℝ) ^ H *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^ (s * H)) := by
    positivity
  have hloga : Real.log (a : ℝ) ≤ (a : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hapos
  have hlogs : Real.log (s : ℝ) ≤ (s : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hspos
  have hweightedH :
      (s : ℝ) * Real.log (H : ℝ) ≤ (s : ℝ) * (a : ℝ) :=
    mul_le_mul_of_nonneg_left hlogH hspos.le
  have hweightedA :
      2 * (s : ℝ) * Real.log (a : ℝ) ≤
        2 * (s : ℝ) * ((a : ℝ) - 1) := by
    gcongr
  have hcore :
      (a : ℝ) * (s : ℝ) * (Real.log (H : ℝ) - 4) +
          Real.log (s : ℝ) +
          (s : ℝ) * (2 + 2 * Real.log (a : ℝ)) ≤
        ((a : ℝ) - 1) * (s : ℝ) *
          (Real.log (H : ℝ) - 1) := by
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hcore hHpos.le
  have htargetlog :
      Real.log (((H : ℝ) / Real.exp 4) ^ (H * (a * s))) =
        (H : ℝ) * (a : ℝ) * (s : ℝ) *
          (Real.log (H : ℝ) - 4) := by
    rw [Real.log_pow,
      Real.log_div hHpos.ne' (Real.exp_ne_zero 4), Real.log_exp]
    push_cast
    ring
  have hsourcelog :
      Real.log
          (((H : ℝ) / Real.exp 1) ^ (H * ((a - 1) * s)) /
            ((s : ℝ) ^ H *
              (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^ (s * H))) =
        (H : ℝ) * ((a : ℝ) - 1) * (s : ℝ) *
            (Real.log (H : ℝ) - 1) -
          ((H : ℝ) * Real.log (s : ℝ) +
            (s : ℝ) * (H : ℝ) *
              (2 + 2 * Real.log (a : ℝ))) := by
    rw [Real.log_div
      (pow_ne_zero _ hbasepos.ne')
      (mul_ne_zero (pow_ne_zero _ hspos.ne') (pow_ne_zero _ hepos.ne'))]
    rw [Real.log_pow,
      Real.log_div hHpos.ne' (Real.exp_ne_zero 1), Real.log_exp]
    rw [Real.log_mul (pow_ne_zero _ hspos.ne') (pow_ne_zero _ hepos.ne'),
      Real.log_pow, Real.log_pow]
    rw [Real.log_mul (pow_ne_zero _ (Real.exp_ne_zero 1))
      (pow_ne_zero _ hapos.ne'), Real.log_pow, Real.log_exp, Real.log_pow]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ a)]
    ring
  apply (Real.log_le_log_iff htargetpos hsourcepos).mp
  rw [htargetlog, hsourcelog]
  nlinarith

theorem recursivePaletteRamsey_exponential_bound (H a : ℕ)
    (hH : 2 ≤ H) (ha : 2 ≤ a)
    (hloga : Real.log (H : ℝ) ≤ (a : ℝ)) :
    ((H : ℝ) / Real.exp 4) ^
        (H * (a * saturatedMatrixRows H)) ≤
      (triangleRamseyNumber
        (H * (a * saturatedMatrixRows H)) : ℝ) := by
  obtain ⟨n, C, htriangle, _, hgrowth⟩ :=
    exists_recursivePaletteStage H a H hH ha le_rfl
  have hramsey := triangleFree_lt_triangleRamseyNumber C htriangle
  have hs : 0 < saturatedMatrixRows H := by
    simp [saturatedMatrixRows]
  have hden :
      0 < (saturatedMatrixRows H : ℝ) ^ H *
        (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^
          (saturatedMatrixRows H * H) := by
    positivity
  have hsplit :
      a * saturatedMatrixRows H =
        (a - 1) * saturatedMatrixRows H + saturatedMatrixRows H := by
    calc
      a * saturatedMatrixRows H =
          ((a - 1) + 1) * saturatedMatrixRows H := by
        rw [Nat.sub_add_cancel (by omega)]
      _ = (a - 1) * saturatedMatrixRows H + saturatedMatrixRows H := by
        simp [Nat.add_mul]
  unfold PaletteGrowthBound at hgrowth
  nth_rewrite 1 [hsplit] at hgrowth
  rw [pow_add] at hgrowth
  have hfactor : 0 < (H.factorial : ℝ) ^ saturatedMatrixRows H := by
    positivity
  have hcancel :
      (H.factorial : ℝ) ^ ((a - 1) * saturatedMatrixRows H) ≤
        (triangleRamseyNumber (H * (a * saturatedMatrixRows H)) : ℝ) *
          (saturatedMatrixRows H : ℝ) ^ H *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^
            (saturatedMatrixRows H * H) := by
    apply le_of_mul_le_mul_right ?_ hfactor
    calc
      (H.factorial : ℝ) ^ ((a - 1) * saturatedMatrixRows H) *
          (H.factorial : ℝ) ^ saturatedMatrixRows H ≤
        (n : ℝ) * (saturatedMatrixRows H : ℝ) ^ H *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^
            (saturatedMatrixRows H * H) *
          (H.factorial : ℝ) ^ saturatedMatrixRows H := hgrowth
      _ ≤ (triangleRamseyNumber
            (H * (a * saturatedMatrixRows H)) : ℝ) *
          (saturatedMatrixRows H : ℝ) ^ H *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^
            (saturatedMatrixRows H * H) *
          (H.factorial : ℝ) ^ saturatedMatrixRows H := by
        gcongr
  calc
    ((H : ℝ) / Real.exp 4) ^
        (H * (a * saturatedMatrixRows H)) ≤
      ((H : ℝ) / Real.exp 1) ^
          (H * ((a - 1) * saturatedMatrixRows H)) /
        ((saturatedMatrixRows H : ℝ) ^ H *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^
            (saturatedMatrixRows H * H)) :=
      palette_exp_loss_bound H a (saturatedMatrixRows H)
        hH ha hs hloga
    _ ≤ (triangleRamseyNumber
        (H * (a * saturatedMatrixRows H)) : ℝ) := by
      apply (div_le_iff₀ hden).mpr
      calc
        ((H : ℝ) / Real.exp 1) ^
            (H * ((a - 1) * saturatedMatrixRows H)) =
          (((H : ℝ) / Real.exp 1) ^ H) ^
            ((a - 1) * saturatedMatrixRows H) := by
          rw [pow_mul]
        _ ≤ (H.factorial : ℝ) ^
            ((a - 1) * saturatedMatrixRows H) := by
          gcongr
          exact factorial_exp_lower H (by omega)
        _ ≤ (triangleRamseyNumber
              (H * (a * saturatedMatrixRows H)) : ℝ) *
            ((saturatedMatrixRows H : ℝ) ^ H *
              (Real.exp 1 ^ 2 * (a : ℝ) ^ 2) ^
                (saturatedMatrixRows H * H)) := by
          simpa [mul_assoc] using hcancel


end ErdosProblems.MulticolourTriangleRamsey
