/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/HorizontalSaturation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common horizontal translation and the exact signed factors at length three. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowWitness

set_option autoImplicit false

namespace IntegralU5

theorem neutral_forced_by_horiz {Z : U5}
    (hA : HasWordLenLe 3 (A * Z)) (hB : HasWordLenLe 3 (B * Z))
    (hC : HasWordLenLe 3 (C * Z)) : horizontal Z = 0 := by
  have ha : |Z.a12| + |Z.a23 - 1| + |Z.a34| + |Z.a45 + 2| ≤ 3 := by
    simpa [horizontalNorm, Fin.sum_univ_succ, horizontal, A, U5.mul_def, U5.product,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using horiz_l1_le_wordLen hA
  have hb : |Z.a12| + |Z.a23 + 1| + |Z.a34| + |Z.a45 - 2| ≤ 3 := by
    simpa [horizontalNorm, Fin.sum_univ_succ, horizontal, B, U5.mul_def, U5.product,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using horiz_l1_le_wordLen hB
  have hc : |Z.a12| + |Z.a23| + |Z.a34 + 3| + |Z.a45| ≤ 3 := by
    simpa [horizontalNorm, Fin.sum_univ_succ, horizontal, C, U5.mul_def, U5.product,
      add_comm, add_left_comm, add_assoc] using horiz_l1_le_wordLen hC
  have h23lo := neg_le_abs (Z.a23 - 1)
  have h23hi := le_abs_self (Z.a23 + 1)
  have h45lo := neg_le_abs (Z.a45 - 2)
  have h45hi := le_abs_self (Z.a45 + 2)
  have h12nonneg := abs_nonneg Z.a12
  have h34nonneg := abs_nonneg Z.a34
  have hx : Z.a12 = 0 := abs_eq_zero.mp (by omega)
  have hy : Z.a34 = 0 := abs_eq_zero.mp (by omega)
  have h23nonneg := abs_nonneg Z.a23
  have h45nonneg := abs_nonneg Z.a45
  rw [hx, hy] at hc
  norm_num at hc
  have hz : Z.a23 = 0 := abs_eq_zero.mp (by omega)
  have ht : Z.a45 = 0 := abs_eq_zero.mp (by omega)
  funext i
  fin_cases i <;> first | exact hx | exact hz | exact hy | exact ht

private theorem three_factors {w : List U5} (hw : w.length ≤ 3)
    (hletters : ∀ L ∈ w, IsConjElem L) (hnorm : horizontalNorm w.prod = 3) :
    ∃ x y z : U5, w = [x, y, z] ∧ IsConjElem x ∧ IsConjElem y ∧ IsConjElem z := by
  have hl := horiz_l1_le_wordLen (show HasWordLenLe w.length w.prod from
    ⟨w, le_rfl, hletters, rfl⟩)
  have hlen : w.length = 3 := by omega
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z : U5, w = [x, y, z] := by
    cases w with
    | nil => simp at hlen
    | cons x w =>
      cases w with
      | nil => simp at hlen
      | cons y w =>
        cases w with
        | nil => simp at hlen
        | cons z w =>
          have hw' : w = [] := by simpa using hlen
          exact ⟨x, y, z, by rw [hw']⟩
  exact ⟨x, y, z, rfl, hletters x (by simp), hletters y (by simp), hletters z (by simp)⟩

/-- The three possible orders of one signed axis-two and two oppositely signed axis-four letters. -/
def AxisTwoFourOrders (ε : Bool) (x y z : U5) : Prop :=
  (IsLetterOn 1 ε x ∧ IsLetterOn 3 (!ε) y ∧ IsLetterOn 3 (!ε) z) ∨
  (IsLetterOn 3 (!ε) x ∧ IsLetterOn 1 ε y ∧ IsLetterOn 3 (!ε) z) ∨
  (IsLetterOn 3 (!ε) x ∧ IsLetterOn 3 (!ε) y ∧ IsLetterOn 1 ε z)

private def score (ε : Bool) (X : U5) : ℤ := sign ε * (X.a23 - X.a45)

private theorem score_mul (ε : Bool) (X Y : U5) : score ε (X * Y) = score ε X + score ε Y := by
  simp only [score, U5.mul_def, U5.product]
  ring

private theorem score_le {L : U5} (h : IsConjElem L) (ε : Bool) : score ε L ≤ 1 := by
  obtain ⟨i, e, a, b, c, rfl⟩ := (isConjElem_iff_rankOneLetter _).1 h
  fin_cases i <;> cases e <;> cases ε <;> norm_num [score, sign, rectangle]

private theorem score_eq {L : U5} (h : IsConjElem L) (ε : Bool) (he : score ε L = 1) :
    IsLetterOn 1 ε L ∨ IsLetterOn 3 (!ε) L := by
  obtain ⟨i, e, a, b, c, rfl⟩ := (isConjElem_iff_rankOneLetter _).1 h
  fin_cases i <;> cases e <;> cases ε <;> norm_num [score, sign, rectangle] at he
  all_goals
    first
    | exact Or.inl ((isLetterOn_iff_rectangle _ _ _).2 ⟨a, b, c, rfl⟩)
    | exact Or.inr ((isLetterOn_iff_rectangle _ _ _).2 ⟨a, b, c, rfl⟩)

private theorem axis23_of_letter {L : U5} {ε : Bool} :
    (IsLetterOn 1 ε L → L.a23 = sign ε) ∧ (IsLetterOn 3 (!ε) L → L.a23 = 0) := by
  constructor <;> intro h
  · obtain ⟨a, b, c, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 h
    rfl
  · obtain ⟨a, b, c, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 h
    rfl

set_option maxHeartbeats 600000 in
private theorem axis_two_four_orders {w : List U5} (ε : Bool)
    (hw : w.length ≤ 3) (hletters : ∀ L ∈ w, IsConjElem L)
    (hnorm : horizontalNorm w.prod = 3) (hscore : score ε w.prod = 3)
    (h23 : w.prod.a23 = sign ε) :
    ∃ x y z : U5, w = [x, y, z] ∧ AxisTwoFourOrders ε x y z := by
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := three_factors hw hletters hnorm
  simp only [List.prod_cons, List.prod_nil, mul_one, score_mul] at hscore
  simp only [List.prod_cons, List.prod_nil, mul_one, U5.mul_def, U5.product] at h23
  have hxs := score_le hx ε
  have hys := score_le hy ε
  have hzs := score_le hz ε
  have hx' := score_eq hx ε (by omega)
  have hy' := score_eq hy ε (by omega)
  have hz' := score_eq hz ε (by omega)
  refine ⟨x, y, z, rfl, ?_⟩
  have hsign : sign ε ≠ 0 := by cases ε <;> decide
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz'
  · have ax := (axis23_of_letter (ε := ε)).1 hx'
    have ay := (axis23_of_letter (ε := ε)).1 hy'
    have az := (axis23_of_letter (ε := ε)).1 hz'
    omega
  · have ax := (axis23_of_letter (ε := ε)).1 hx'
    have ay := (axis23_of_letter (ε := ε)).1 hy'
    have az := (axis23_of_letter (ε := ε)).2 hz'
    omega
  · have ax := (axis23_of_letter (ε := ε)).1 hx'
    have ay := (axis23_of_letter (ε := ε)).2 hy'
    have az := (axis23_of_letter (ε := ε)).1 hz'
    omega
  · exact Or.inl ⟨hx', hy', hz'⟩
  · have ax := (axis23_of_letter (ε := ε)).2 hx'
    have ay := (axis23_of_letter (ε := ε)).1 hy'
    have az := (axis23_of_letter (ε := ε)).1 hz'
    omega
  · exact Or.inr (Or.inl ⟨hx', hy', hz'⟩)
  · exact Or.inr (Or.inr ⟨hx', hy', hz'⟩)
  · have ax := (axis23_of_letter (ε := ε)).2 hx'
    have ay := (axis23_of_letter (ε := ε)).2 hy'
    have az := (axis23_of_letter (ε := ε)).2 hz'
    omega

private theorem axis34_le {L : U5} (h : IsConjElem L) : L.a34 ≤ 1 := by
  obtain ⟨i, e, a, b, c, rfl⟩ := (isConjElem_iff_rankOneLetter _).1 h
  fin_cases i <;> cases e <;> norm_num [sign, rectangle]

private theorem axis34_eq {L : U5} (h : IsConjElem L) (he : L.a34 = 1) :
    IsLetterOn 2 true L := by
  obtain ⟨i, e, a, b, c, rfl⟩ := (isConjElem_iff_rankOneLetter _).1 h
  fin_cases i <;> cases e <;> norm_num [sign, rectangle] at he
  exact (isLetterOn_iff_rectangle _ _ _).2 ⟨a, b, c, rfl⟩

private theorem axis_three_order {w : List U5}
    (hw : w.length ≤ 3) (hletters : ∀ L ∈ w, IsConjElem L)
    (hnorm : horizontalNorm w.prod = 3) (h34 : w.prod.a34 = 3) :
    ∃ x y z : U5, w = [x, y, z] ∧ IsLetterOn 2 true x ∧ IsLetterOn 2 true y ∧
      IsLetterOn 2 true z := by
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := three_factors hw hletters hnorm
  simp only [List.prod_cons, List.prod_nil, mul_one, U5.mul_def, U5.product] at h34
  have hxs := axis34_le hx
  have hys := axis34_le hy
  have hzs := axis34_le hz
  exact ⟨x, y, z, rfl, axis34_eq hx (by omega), axis34_eq hy (by omega), axis34_eq hz (by omega)⟩

private theorem horizontal_coordinates {Z : U5} (h : horizontal Z = 0) :
    Z.a12 = 0 ∧ Z.a23 = 0 ∧ Z.a34 = 0 ∧ Z.a45 = 0 :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

theorem three_factors_A {Z : U5} (hZ : horizontal Z = 0)
    {w : List U5} (hw : w.length ≤ 3) (hletters : ∀ L ∈ w, IsConjElem L)
    (hp : w.prod = A * Z) :
    ∃ x y z : U5, w = [x, y, z] ∧ AxisTwoFourOrders false x y z := by
  obtain ⟨h12, h23, h34, h45⟩ := horizontal_coordinates hZ
  apply axis_two_four_orders false hw hletters
  all_goals
    rw [hp]
    norm_num [horizontalNorm, horizontal, Fin.sum_univ_succ, A, U5.mul_def, U5.product,
      score, sign, h12, h23, h34, h45]

theorem three_factors_B {Z : U5} (hZ : horizontal Z = 0)
    {w : List U5} (hw : w.length ≤ 3) (hletters : ∀ L ∈ w, IsConjElem L)
    (hp : w.prod = B * Z) :
    ∃ x y z : U5, w = [x, y, z] ∧ AxisTwoFourOrders true x y z := by
  obtain ⟨h12, h23, h34, h45⟩ := horizontal_coordinates hZ
  apply axis_two_four_orders true hw hletters
  all_goals
    rw [hp]
    norm_num [horizontalNorm, horizontal, Fin.sum_univ_succ, B, U5.mul_def, U5.product,
      score, sign, h12, h23, h34, h45]

theorem three_factors_C {Z : U5} (hZ : horizontal Z = 0)
    {w : List U5} (hw : w.length ≤ 3) (hletters : ∀ L ∈ w, IsConjElem L)
    (hp : w.prod = C * Z) :
    ∃ x y z : U5, w = [x, y, z] ∧ IsLetterOn 2 true x ∧ IsLetterOn 2 true y ∧
      IsLetterOn 2 true z := by
  obtain ⟨h12, h23, h34, h45⟩ := horizontal_coordinates hZ
  apply axis_three_order hw hletters
  all_goals
    rw [hp]
    norm_num [horizontalNorm, horizontal, Fin.sum_univ_succ, C, U5.mul_def, U5.product,
      h12, h23, h34, h45]

end IntegralU5
