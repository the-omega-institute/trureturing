/- GID: D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Proves Lee--Liu Conjecture 3.7 for every width n >= 49. -/

import D5.S3.Combinatorics.Graph.Domination.LeeLiuThreeRowIntegerDomination
import D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate

/-!
For four rows, the padded-column equivalence for Cartesian grids identifies the
original dominating functions with legal column words of the same weight.
The two path bounds therefore give the exact minimum in Conjecture 3.7.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination

open D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate

private theorem digit_le_two (c : Col) (i : Fin 4) : digit c i ≤ 2 := by
  unfold digit
  split
  · have h : c.val / 27 < 3 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 27)).2 c.isLt
    omega
  · split
    · have h := Nat.mod_lt (c.val / 9) (by decide : 0 < 3)
      omega
    · split
      · have h := Nat.mod_lt (c.val / 3) (by decide : 0 < 3)
        omega
      · have h := Nat.mod_lt c.val (by decide : 0 < 3)
        omega

private theorem digit_pack (x : Fin 4 → ℕ) (hx : ∀ i, x i ≤ 2) (i : Fin 4) :
    digit (pack x hx) i = x i := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  fin_cases i <;> simp [digit, pack] <;> omega

private theorem digit_zero (i : Fin 4) : digit 0 i = 0 := by
  fin_cases i <;> decide

private theorem legal_iff (a b c : Col) :
    Legal a b c ↔ ∀ i, 2 ≤ digit a i + vertical b i + digit c i := by
  change Covers (need a b) c ↔ _
  unfold Covers
  simp only [need, digit_pack, Nat.sub_le_iff_le_add]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    have h0' : 2 ≤ digit a 0 + vertical b 0 + digit c 0 := by omega
    have h1' : 2 ≤ digit a 1 + vertical b 1 + digit c 1 := by omega
    have h2' : 2 ≤ digit a 2 + vertical b 2 + digit c 2 := by omega
    have h3' : 2 ≤ digit a 3 + vertical b 3 + digit c 3 := by omega
    fin_cases i <;> first | exact h0' | exact h1' | exact h2' | exact h3'
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := h 0; omega
    · have := h 1; omega
    · have := h 2; omega
    · have := h 3; omega

/-- Consecutive triples of a word generate the path with exactly the prescribed endpoints. -/
private theorem path_of_columns (x : ℕ → Col) (k n : ℕ)
    (h : ∀ j < n, Legal (x (k+j)) (x (k+j+1)) (x (k+j+2))) :
    Path (x k) (x (k+1)) (List.ofFn fun j : Fin n => x (k+j.val+2))
      (x (k+n)) (x (k+n+1)) := by
  induction n generalizing k with
  | zero => simpa using Path.nil (x k) (x (k+1))
  | succ n ih =>
    rw [List.ofFn_succ]
    have first : Legal (x k) (x (k+1)) (x (k+2)) := by simpa using h 0 (by omega)
    have rest := ih (k+1) (fun j hj => by
      have h' := h (j+1) (by omega)
      simpa only [← Nat.add_assoc, Nat.add_right_comm k 1 j] using h')
    simpa only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_right_comm k 1,
      Nat.add_assoc] using Path.cons first rest

/-- Read any indexed triple of a path, including its first triple. -/
private theorem Path.triple {a b u v : Col} {cs : List Col} (h : Path a b cs u v)
    (j : ℕ) (hj : j < cs.length) :
    Legal ((a :: b :: cs)[j]'(by simp only [List.length_cons]; omega))
      ((a :: b :: cs)[j+1]'(by simp only [List.length_cons]; omega))
      ((a :: b :: cs)[j+2]'(by simp only [List.length_cons]; omega)) := by
  induction h generalizing j with
  | nil => simp at hj
  | cons hleg _ ih =>
    cases j with
    | zero => exact hleg
    | succ j => exact ih j (by simpa using hj)

/-- The last two entries in the list of columns including its left boundary are the path endpoint. -/
private theorem Path.lastPair {a b u v : Col} {cs : List Col} (h : Path a b cs u v) :
    ((a :: b :: cs)[cs.length], (a :: b :: cs)[cs.length+1]) = (u,v) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

private def WordLegal (n : ℕ) (x : ℕ → Col) : Prop :=
  x 0 = 0 ∧ x (n+1) = 0 ∧ ∀ j < n, Legal (x j) (x (j+1)) (x (j+2))

private def columnCost (n : ℕ) (x : ℕ → Col) : ℕ :=
  ∑ j : Fin n, weight (x (j.val+1))

private theorem cost_ofFn {n : ℕ} (f : Fin n → Col) :
    cost (List.ofFn f) = ∑ i, weight (f i) := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change weight (f 0) + cost (List.ofFn (f ∘ Fin.succ)) = _
    rw [ih]
    rfl

private theorem complete_of_columns {n : ℕ} (hn : 0 < n) {x : ℕ → Col} (hx : WordLegal n x) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = n ∧
      cost (first :: tail) = columnCost n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨x 1, List.ofFn (fun j : Fin m => x (j.val+2)), ?_, by simp, ?_⟩
  · refine ⟨x m, x (m+1), ?_, ?_⟩
    · have hp := path_of_columns x 0 m (fun j hj => by
        simpa using hx.2.2 j (by omega))
      simpa only [Nat.zero_add, hx.1] using hp
    · have he := hx.2.2 m (by omega)
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, hx.2.1] using he
  · unfold columnCost
    rw [← cost_ofFn, List.ofFn_succ]
    rfl

private def getCol (cs : List Col) (k : ℕ) : Col := cs[k]?.getD 0

private theorem getCol_eq {cs : List Col} {k : ℕ} (h : k < cs.length) :
    getCol cs k = cs[k] := by
  simp [getCol, List.getElem?_eq_getElem h]

private theorem getCol_outside {cs : List Col} {k : ℕ} (h : cs.length ≤ k) :
    getCol cs k = 0 := by
  simp [getCol, List.getElem?_eq_none h]

private theorem sum_getCol (cs : List Col) :
    (∑ j : Fin cs.length, weight (getCol cs j.val)) = cost cs := by
  rw [← cost_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get cs]
  congr 1
  funext i
  exact getCol_eq i.isLt

private theorem columns_of_complete {first : Col} {tail : List Col} (h : Complete first tail) :
    ∃ x : ℕ → Col, WordLegal (tail.length+1) x ∧
      columnCost (tail.length+1) x = cost (first :: tail) := by
  rcases h with ⟨a, b, hp, he⟩
  let padded := 0 :: first :: tail
  refine ⟨getCol padded, ⟨rfl, ?_, ?_⟩, ?_⟩
  · exact getCol_outside (by simp [padded, Nat.add_assoc])
  · intro j hj
    by_cases hlt : j < tail.length
    · have h0 : j < padded.length := by simp only [padded, List.length_cons]; omega
      have h1 : j+1 < padded.length := by simp only [padded, List.length_cons]; omega
      have h2 : j+2 < padded.length := by simp only [padded, List.length_cons]; omega
      rw [getCol_eq h0, getCol_eq h1, getCol_eq h2]
      exact Path.triple hp j hlt
    · have je : j = tail.length := by omega
      subst j
      have h0 : tail.length < padded.length := by simp only [padded, List.length_cons]; omega
      have h1 : tail.length+1 < padded.length := by simp [padded]
      rw [getCol_eq h0, getCol_eq h1, getCol_outside (by simp [padded, Nat.add_assoc])]
      change Legal ((0 :: first :: tail)[tail.length]'h0)
        ((0 :: first :: tail)[tail.length+1]'h1) 0
      have hend := Path.lastPair hp
      rw [show ((0 :: first :: tail)[tail.length]'h0) = a from congrArg Prod.fst hend,
        show ((0 :: first :: tail)[tail.length+1]'h1) = b from congrArg Prod.snd hend]
      exact he
  · change (∑ j : Fin (first :: tail).length, weight (getCol padded (j.val+1))) = _
    simpa only [padded, getCol, List.getElem?_cons_succ] using sum_getCol (first :: tail)

open D5.S3.Combinatorics.Graph.Domination.LeeLiuThreeRowIntegerDomination
open SimpleGraph

private theorem pad_at {n : ℕ} (f : Fin 4 × Fin n → ℕ) (k : ℕ) (i : Fin 4) :
    pad f k i = if h : 0 < k ∧ k ≤ n then f (i, ⟨k-1, by omega⟩) else 0 := by
  classical
  unfold pad
  by_cases hk : 0 < k ∧ k ≤ n
  · rw [dite_eq_left hk]
    have hi : Function.Injective (fun j : Fin n => j.val + 1) :=
      Nat.succ_injective.comp Fin.val_injective
    have he := hi.extend_apply (fun j => f (i,j)) (fun _ => 0) ⟨k-1, by omega⟩
    simpa only [Nat.sub_add_cancel hk.1] using he
  · rw [dite_eq_right hk]
    apply Function.extend_apply'
    rintro ⟨j, rfl⟩
    exact hk ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt j.isLt⟩

private theorem pad_middle {n : ℕ} (f : Fin 4 × Fin n → ℕ) (j : Fin n) (i : Fin 4) :
    pad f (j.val+1) i = f (i,j) := by
  simp [pad_at, j.isLt]

private theorem vertical_matches (b : Col) (i : Fin 4) :
    vertical b i = digit b i + ∑ k ∈ (pathGraph 4).neighborFinset i, digit b k := by
  rw [path_neighbor_sum]
  fin_cases i <;> simp [vertical, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega

private theorem legal_matches (a b c : Col) :
    Legal a b c ↔ ColumnA 4 (digit a) (digit b) (digit c) := by
  rw [legal_iff]
  unfold ColumnA
  constructor
  · intro h i
    have hi := h i
    rw [vertical_matches] at hi
    omega
  · intro h i
    have hi := h i
    rw [vertical_matches]
    omega

private theorem sum_digits (c : Col) : ∑ i : Fin 4, digit c i = weight c := by
  simp [Fin.sum_univ_succ, weight, Nat.add_assoc]

private theorem grid_weight {n : ℕ} (f : Fin 4 × Fin n → ℕ) (x : ℕ → Col)
    (hx : ∀ (i : Fin 4) (j : Fin n), digit (x (j.val+1)) i = f (i,j)) :
    (∑ v, f v) = columnCost n x := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← hx, sum_digits]
  rfl

private theorem grid_to_columns {n : ℕ} (f : Fin 4 × Fin n → ℕ)
    (hf : IsTwoDominating 4 n f) :
    ∃ x, WordLegal n x ∧ columnCost n x = ∑ v, f v := by
  have hb (k : ℕ) (i : Fin 4) : pad f k i ≤ 2 := by
    rw [pad_at]
    split
    · exact hf.1 _
    · decide
  let x (k : ℕ) : Col := pack (pad f k) (hb k)
  have hd (k : ℕ) : digit (x k) = pad f k := funext (digit_pack _ _)
  have hz (k : ℕ) (hk : ¬ (0 < k ∧ k ≤ n)) : x k = 0 := by
    apply Fin.ext
    unfold x pack
    simp [pad_at, hk]
  refine ⟨x, ⟨hz 0 (by omega), hz (n+1) (by omega), ?_⟩, ?_⟩
  · intro j hj
    apply (legal_matches _ _ _).2
    simp only [hd]
    exact ((column_reduction f hf.1).1 hf) ⟨j,hj⟩
  · symm
    apply grid_weight
    intro i j
    rw [hd, pad_middle]

private theorem columns_to_grid {n : ℕ} {x : ℕ → Col} (hx : WordLegal n x) :
    ∃ f, IsTwoDominating 4 n f ∧ ∑ v, f v = columnCost n x := by
  let f (v : Fin 4 × Fin n) : ℕ := digit (x (v.2.val+1)) v.1
  have hpad (k : ℕ) (hk : k ≤ n+1) : pad f k = digit (x k) := by
    funext i
    rw [pad_at]
    split
    next h => simp [f, Nat.sub_add_cancel h.1]
    next h =>
      have hboundary : k = 0 ∨ k = n+1 := by omega
      rcases hboundary with rfl | rfl
      · simp [hx.1, digit_zero]
      · simp [hx.2.1, digit_zero]
  refine ⟨f, (column_reduction f (fun v => digit_le_two _ _)).2 ?_,
    grid_weight f x (fun _ _ => rfl)⟩
  intro j
  rw [hpad j.val (by omega), hpad (j.val+1) (by omega), hpad (j.val+2) (by omega)]
  exact (legal_matches _ _ _).1 (hx.2.2 j.val j.isLt)

/-- Lee–Liu, Conjecture 3.7, for every natural width at least 49. -/
theorem result (n : ℕ) (hn : 49 ≤ n) :
    gamma2 4 n = 2 * n - (n - 9) / 10 := by
  obtain ⟨first, tail, hcomplete, hlen, hcost⟩ := upper_word n hn
  obtain ⟨x, hx, hxCost⟩ := columns_of_complete hcomplete
  rw [hlen] at hx hxCost
  obtain ⟨f, hf, hfCost⟩ := columns_to_grid hx
  have hmem : 2*n - (n-9)/10 ∈ {w | ∃ f, IsTwoDominating 4 n f ∧ ∑ v, f v = w} :=
    ⟨f, hf, hfCost.trans (hxCost.trans hcost)⟩
  unfold gamma2
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro w ⟨g, hg, rfl⟩
  obtain ⟨y, hy, hyCost⟩ := grid_to_columns g hg
  obtain ⟨first', tail', hcomplete', hlen', hcost'⟩ := complete_of_columns (by omega) hy
  have hlower := lower_word hcomplete' (by omega)
  rw [hlen', hcost', hyCost] at hlower
  exact hlower

end D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination
