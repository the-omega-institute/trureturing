import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
/-! Successor lists depend on the source row at each residual budget. -/
namespace Reg.D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data

open _root_.D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects)
open scoped BigOperators

private def transitionCost {q : ℕ} (prev : Option (Fin q)) (w : Fin q → ℕ) (c : Fin q) : ℕ :=
  w c + if prev = some c then 1 else 0

private def rowCost {q : ℕ} :
    (n : ℕ) → Option (Fin q) → (Fin n → Fin q → ℕ) → (Fin n → Fin q) → ℕ
  | 0, _, _, _ => 0
  | n + 1, prev, w, r =>
    transitionCost prev (w 0) (r 0) + rowCost n (some (r 0)) (Fin.tail w) (Fin.tail r)

/-- Count suffixes whose column and adjacency costs fit in the remaining budget. -/
private def countRows {q : ℕ} :
    (n : ℕ) → Option (Fin q) → (Fin n → Fin q → ℕ) → ℕ → ℕ
  | 0, _, _, _ => 1
  | n + 1, prev, w, d =>
    ∑ c : Fin q, let cost := transitionCost prev (w 0) c
      if cost ≤ d then countRows n (some c) (Fin.tail w) (d - cost) else 0

private theorem countRows_eq_sum {q : ℕ} (n : ℕ) (prev : Option (Fin q))
    (w : Fin n → Fin q → ℕ) (d : ℕ) :
    countRows n prev w d = ∑ r : Fin n → Fin q, if rowCost n prev w r ≤ d then 1 else 0 := by
  induction n generalizing prev d with
  | zero =>
    simp [countRows, rowCost]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin q)).sum_comp, Fintype.sum_prod_type]
    simp only [countRows]
    apply Finset.sum_congr rfl
    intro c _
    let cost := transitionCost prev (w 0) c
    change (if cost ≤ d then countRows n (some c) (Fin.tail w) (d - cost) else 0) =
      ∑ r : Fin n → Fin q, if rowCost (n + 1) prev w (Fin.cons c r) ≤ d then 1 else 0
    simp only [rowCost, Fin.cons_zero, Fin.tail_cons]
    by_cases h : cost ≤ d
    · rw [ite_eq_left h, ih]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      apply propext
      change rowCost n (some c) (Fin.tail w) r ≤ d - cost ↔
        cost + rowCost n (some c) (Fin.tail w) r ≤ d
      omega
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro r _
      apply ite_eq_right
      change ¬cost + rowCost n (some c) (Fin.tail w) r ≤ d
      omega

private theorem countRows_mono {q : ℕ} (n : ℕ) (prev : Option (Fin q))
    (w : Fin n → Fin q → ℕ) : Monotone (countRows n prev w) := by
  intro a b hab
  rw [countRows_eq_sum, countRows_eq_sum]
  apply Finset.sum_le_sum
  intro r _
  by_cases h : rowCost n prev w r ≤ a
  · rw [ite_eq_left h, ite_eq_left (h.trans hab)]
  · rw [ite_eq_right h]
    exact Nat.zero_le _

private theorem rowCost_eq_sums {q : ℕ} (n : ℕ) (prev : Option (Fin q))
    (w : Fin (n + 1) → Fin q → ℕ) (r : Fin (n + 1) → Fin q) :
    rowCost (n + 1) prev w r =
      (∑ j : Fin (n + 1), w j (r j)) +
      (∑ j : Fin n, if r j.castSucc = r j.succ then 1 else 0) +
      (if prev = some (r 0) then 1 else 0) := by
  induction n generalizing prev with
  | zero =>
    simp [rowCost, transitionCost]
  | succ n ih =>
    rw [rowCost, ih (some (r 0)) (Fin.tail w) (Fin.tail r)]
    rw [Fin.sum_univ_succ (f := fun j : Fin (n + 2) => w j (r j)),
        Fin.sum_univ_succ (f := fun j : Fin (n + 1) =>
          if r j.castSucc = r j.succ then 1 else 0)]
    simp only [transitionCost, Fin.tail, Fin.castSucc_zero, Fin.castSucc_succ, Option.some.injEq]
    ac_rfl

private theorem bondDefects_eq_sum_columns {q k : ℕ}
    (edges : Finset (Fin k × Fin k))
    (source target : _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer.Row q k) :
    bondDefects edges source target =
      ∑ column : Fin k,
        (edges.filter fun e => e.2 = column ∧ source e.1 = target column).card := by
  classical
  unfold bondDefects
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Prod.snd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro column _
  congr 1
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro e _
  by_cases h : e.2 = column <;> simp [h, and_comm]

private theorem horizontal_sum (r : Row) :
    bondDefects horizontal r r = ∑ j : Fin 5, if r j.castSucc = r j.succ then 1 else 0 := by
  unfold bondDefects
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold horizontal
    _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData.horizontal
  rw [Finset.sum_image]
  intro i _ j _ h
  exact Fin.castSucc_injective _ (congrArg Prod.fst h)

private theorem sum_eq_countP (p : Row → Prop) [DecidablePred p] :
    (∑ r : Row, if p r then (1 : ℕ) else 0) =
      (List.ofFn (fun i : Fin (4 ^ 6) => finFunctionFinEquiv.symm i)).countP
        (fun r => decide (p r)) := by
  simp only [List.ofFn_eq_map, List.countP_map]
  rw [← (finFunctionFinEquiv (m := 4) (n := 6)).symm.sum_comp,
    Finset.sum_boole, ← List.toFinset_finRange (4 ^ 6),
    List.Nodup.card_eq_countP (List.nodup_finRange _)]
  simp only [Nat.cast_id, Function.comp_def]

private theorem length_successors_eq_countRows {p : Row} {w : Fin 6 → Fin 4 → ℕ} {d : ℕ}
    (ordinary : ¬ (d = 0 ∧ bondDefects horizontal p p = 0))
    (weights : ∀ (j : Fin 6) (c : Fin 4),
      (between.filter fun e => e.2 = j ∧ p e.1 = c).card = w j c) :
    (successors p d).length = countRows 6 none w d := by
  rw [successors, ite_eq_right ordinary, List.length_insertionSort, List.length_filterMap_eq_countP,
    countRows_eq_sum, sum_eq_countP]
  congr 1
  funext r
  have cross : bondDefects between p r = ∑ j : Fin 6, w j (r j) := by
    rw [bondDefects_eq_sum_columns]
    exact Finset.sum_congr rfl (fun j _ => weights j (r j))
  rw [rowCost_eq_sums 5, ← horizontal_sum, ← cross]
  dsimp only
  split <;> simp_all

private def alternating : Row := ![0, 1, 0, 1, 0, 1]

/-- All incoming edges have color zero. Boundary columns have only two incoming edges. -/
private def constantWeight (j : Fin 6) (c : Fin 4) : ℕ :=
  if c = 0 then if j = 0 ∨ j = 5 then 2 else 3 else 0

/-- An interior column sees its own color once and the opposite color twice.
Each boundary column sees both colors once. -/
private def alternatingWeight (j : Fin 6) (c : Fin 4) : ℕ :=
  if c = 0 ∨ c = 1 then
    if j = 0 ∨ j = 5 then 1 else if c = alternating j then 1 else 2
  else 0

private theorem constant_column_weight : ∀ (j : Fin 6) (c : Fin 4),
    (between.filter fun e => e.2 = j ∧ (0 : Fin 4) = c).card = constantWeight j c := by
  decide +kernel

private theorem alternating_column_weight : ∀ (j : Fin 6) (c : Fin 4),
    (between.filter fun e => e.2 = j ∧ alternating e.1 = c).card =
      alternatingWeight j c := by
  decide +kernel

private theorem alternating_zero_length_le : (successors alternating 0).length ≤ 4 := by
  rw [successors, ite_eq_left (by decide +kernel), properSuccessors, List.length_insertionSort,
    List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem successors_vary : ∀ d : Fin 3,
    successors (fun _ => 0) d.val ≠ successors ![0,1,0,1,0,1] d.val := by
  intro d
  apply mt (congrArg List.length)
  change (successors (fun _ => 0) d.val).length ≠ (successors alternating d.val).length
  have constant_not_proper :
      bondDefects horizontal (fun _ : Fin 6 => (0 : Fin 4)) (fun _ => 0) ≠ 0 := by
    decide +kernel
  rw [length_successors_eq_countRows (fun h => constant_not_proper h.2) constant_column_weight]
  by_cases hd : d.val = 0
  · rw [hd]
    have gap : 4 < countRows 6 none constantWeight 0 := by decide +kernel
    exact ne_of_gt (alternating_zero_length_le.trans_lt gap)
  · rw [length_successors_eq_countRows (fun h => hd h.1) alternating_column_weight]
    have lower : 1 ≤ d.val := Nat.pos_of_ne_zero hd
    have upper : d.val ≤ 2 := Nat.le_of_lt_succ d.isLt
    apply ne_of_gt
    calc
      countRows 6 none alternatingWeight d.val ≤ countRows 6 none alternatingWeight 2 :=
        countRows_mono 6 none alternatingWeight upper
      _ < countRows 6 none constantWeight 1 := by decide +kernel
      _ ≤ countRows 6 none constantWeight d.val := countRows_mono 6 none constantWeight lower

end Reg.D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
