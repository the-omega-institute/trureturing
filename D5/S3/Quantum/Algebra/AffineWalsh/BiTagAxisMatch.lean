/- GID: D5/S3/Quantum/Algebra/AffineWalsh/BiTagAxisMatch
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/BiTagAxisMatch
   mirror-E: none(waiver:raw-bitag-instruction-match)
   anchors: []
   utility: none
   digest: Eight of the twenty-four original two-word bi-tag instructions can match in one fixed axis-local circuit. -/

import D5.S0.Computability.WordNetwork.Simulation
import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
import Mathlib.Data.Finset.Card

namespace D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch

open D5.S0.Computability.WordNetwork
open FiniteAffine AxisTermLocality

set_option autoImplicit false

abbrev Row := Fin 6 × Fin 4
abbrev Circuit := WordTerm (Fin 2) × WordTerm (Fin 2)

private abbrev Mode := Fin 4 × Fin 4

/-- Use the original compiled instruction table, including the canonical halt pair. -/
def reference (r : Row) : Word × Word :=
  (((compile biTagReference (by decide)).wordTable).get r.1).get r.2

private def input (r : Row) : Fin 2 → Affine :=
  ![affineCode.symm (Fin.castLE (by decide : 6 ≤ 4096) r.1),
    affineCode.symm (Fin.castLE (by decide : 4 ≤ 4096) r.2)]

private def outputs (c : Circuit) (r : Row) : Affine × Affine :=
  (c.1.eval (input r), c.2.eval (input r))

private def matchingRows (c : Circuit) : Finset Row :=
  Finset.univ.filter fun r =>
    (affineCode (outputs c r).1, affineCode (outputs c r).2) = reference r

/-- A row contributes one only when both entire words agree. -/
def score (c : Circuit) : Nat :=
  (matchingRows c).card

private def axisShifts (i : Fin 3) (out : Affine × Affine) : Mode :=
  ((axisPair i out.1).2, (axisPair i out.2).2)

private def referenceAxis (i : Fin 3) (r : Row) : Mode :=
  axisShifts i (affineCode.symm (reference r).1, affineCode.symm (reference r).2)

private def lowKey (r : Row) : Fin 4 × Fin 4 :=
  ((axisPair 0 (input r 0)).2, r.2)

private def lowBand (r : Row) : Bool :=
  decide (r.1.val < 4)

private def representative (b : Bool) : Row :=
  (if b then 0 else 4, 0)

private def bucket (b : Bool) (m : Mode) : Finset Row :=
  Finset.univ.filter fun r => lowBand r = b ∧ referenceAxis 1 r = m

private theorem match_axis {c : Circuit} {r : Row} (hr : r ∈ matchingRows c) (i : Fin 3) :
    axisShifts i (outputs c r) = referenceAxis i r := by
  unfold matchingRows at hr
  have h := (Finset.mem_filter.mp hr).2
  have h₀ : affineCode (outputs c r).1 = (reference r).1 :=
    congrArg (fun w : Word × Word => w.1) h
  have h₁ : affineCode (outputs c r).2 = (reference r).2 :=
    congrArg (fun w : Word × Word => w.2) h
  simp only [referenceAxis, ← h₀, ← h₁, affineCode.symm_apply_apply]

private theorem output_axis_congr (c : Circuit) (i : Fin 3) (r s : Row)
    (h : ∀ v, axisPair i (input r v) = axisPair i (input s v)) :
    axisShifts i (outputs c r) = axisShifts i (outputs c s) := by
  have h₀ := c.1.eval_axis_congr i (input r) (input s) h
  have h₁ := c.2.eval_axis_congr i (input r) (input s) h
  change ((axisPair i (c.1.eval (input r))).2, (axisPair i (c.2.eval (input r))).2) =
    ((axisPair i (c.1.eval (input s))).2, (axisPair i (c.2.eval (input s))).2)
  rw [h₀, h₁]

private theorem band_agrees (r : Row) :
    ∀ v, axisPair 1 (input r v) = axisPair 1 (input (representative (lowBand r)) v) := by
  rcases r with ⟨q, s⟩
  revert q s
  decide +kernel

private theorem state_scale_zero (r : Row) : (axisPair 0 (input r 0)).1 = 0 := by
  rcases r with ⟨q, s⟩
  revert q s
  decide +kernel

private theorem key_agrees (r s : Row) (h : lowKey r = lowKey s) :
    ∀ v, axisPair 0 (input r v) = axisPair 0 (input s v) := by
  have stateDigit : (axisPair 0 (input r 0)).2 = (axisPair 0 (input s 0)).2 :=
    congrArg (fun k : Mode => k.1) h
  have symbol : r.2 = s.2 := congrArg (fun k : Mode => k.2) h
  intro v
  fin_cases v
  · change axisPair 0 (input r 0) = axisPair 0 (input s 0)
    exact Prod.ext ((state_scale_zero r).trans (state_scale_zero s).symm) stateDigit
  · change axisPair 0 (affineCode.symm (Fin.castLE (by decide : 4 ≤ 4096) r.2)) =
      axisPair 0 (affineCode.symm (Fin.castLE (by decide : 4 ≤ 4096) s.2))
    rw [symbol]

/-- The two rows in each repeated low key require distinct axis-zero outputs. -/
private theorem key_separates_matches (r s : Row) (h : lowKey r = lowKey s)
    (out : referenceAxis 0 r = referenceAxis 0 s) : r = s := by
  rcases r with ⟨q, x⟩
  rcases s with ⟨q', y⟩
  have hxy : x = y := congrArg (fun k : Mode => k.2) h
  subst y
  revert q q' x
  decide +kernel

private theorem low_bucket_of_other_mode (m : Mode) :
    m ≠ (0, 2) → (bucket true m).card ≤ 5 := by
  obtain ⟨a, b⟩ := m
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem high_bucket (m : Mode) : (bucket false m).card ≤ 3 := by
  obtain ⟨a, b⟩ := m
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem big_bucket_with_high (m : Mode) :
    ((bucket true (0, 2) ∪ bucket false m).image lowKey).card ≤ 8 := by
  obtain ⟨a, b⟩ := m
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem selected_keys (a b : Mode) :
    ((bucket true a ∪ bucket false b).image lowKey).card ≤ 8 := by
  by_cases h : a = (0, 2)
  · subst a
    exact big_bucket_with_high b
  · exact le_trans Finset.card_image_le
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (low_bucket_of_other_mode a h) (high_bucket b)))

/-- Every pair of fixed terms matches at most eight of the original instruction pairs. -/
theorem score_le_eight (c : Circuit) : score c ≤ 8 := by
  let m (b : Bool) := axisShifts 1 (outputs c (representative b))
  have inside (r : Row) (hr : r ∈ matchingRows c) :
      r ∈ bucket true (m true) ∪ bucket false (m false) := by
    have same : referenceAxis 1 r = m (lowBand r) :=
      (match_axis hr 1).symm.trans (output_axis_congr c 1 r _ (band_agrees r))
    cases hb : lowBand r with
    | false =>
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, by simpa only [hb] using same⟩)
    | true =>
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, by simpa only [hb] using same⟩)
  have injective : Set.InjOn lowKey (matchingRows c : Set Row) := by
    intro r hr s hs hkey
    exact key_separates_matches r s hkey
      ((match_axis hr 0).symm.trans
        ((output_axis_congr c 0 r s (key_agrees r s hkey)).trans (match_axis hs 0)))
  have count : (matchingRows c).card ≤
      ((bucket true (m true) ∪ bucket false (m false)).image lowKey).card :=
    Finset.card_le_card_of_injOn lowKey
      (fun r hr => Finset.mem_image_of_mem _ (inside r hr)) injective
  exact count.trans (selected_keys (m true) (m false))

private def chosenRows : List Row :=
  [(0, 3), (1, 1), (1, 2), (1, 3), (3, 1), (3, 2), (3, 3), (4, 1)]

private def product (t u : WordTerm (Fin 2)) : WordTerm (Fin 2) :=
  .comp (.swap t) u

private def indicator (t : WordTerm (Fin 2)) (a : Fin 4) : WordTerm (Fin 2) :=
  let z := WordTerm.xor t (.constant (constant (a, a, a)))
  .xor (.constant (constant (1, 1, 1))) (product z (product z z))

private def point (r : Row) : WordTerm (Fin 2) :=
  product (indicator (.variable 0) (lowKey r).1) (indicator (.variable 1) r.2)

private def interpolate (opcode : Bool) (base : WordTerm (Fin 2)) : WordTerm (Fin 2) :=
  chosenRows.foldl (fun t r =>
    let digits := referenceAxis 0 r
    let a := if opcode then digits.2 else digits.1
    .xor t (.comp (.constant ⟨(a, 0, 0), (0, 0, 0)⟩) (point r))) base

/-- An explicit fixed two-output circuit with interpolation on axis zero. -/
def witness : Circuit :=
  (interpolate false (.comp (.constant ⟨(0, 1, 0), (0, 0, 0)⟩) (.variable 0)),
   interpolate true (.constant (constant (0, 2, 0))))

private theorem chosen_rows_match : chosenRows.toFinset ⊆ matchingRows witness := by
  intro r hr
  simp only [List.mem_toFinset, chosenRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [matchingRows, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The original upper bound is attained by a fixed circuit. -/
theorem exists_score_eq_eight : ∃ c : Circuit, score c = 8 := by
  refine ⟨witness, ?_⟩
  apply Nat.le_antisymm (score_le_eight witness)
  calc
    8 = chosenRows.toFinset.card := by decide +kernel
    _ ≤ score witness := Finset.card_le_card chosen_rows_match

end D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch
