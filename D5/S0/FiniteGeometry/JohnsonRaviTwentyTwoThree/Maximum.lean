/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.axial_row_check
   digest: Attained Johnson–Ravi maxima for twenty-two and twenty-three shifts at all residues. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.NestedSlices
import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.AxisCompression

/-! Attained Johnson–Ravi maxima for twenty-two and twenty-three shifts at all residues. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset
open scoped BigOperators
open TwentyTwoThree (proposed scores)

/-- The exact outstanding per-slice consequence of coordinate compression.
The Pareto table is already kernel-checked for all 980 coordinate ideals. -/
private def AxisProfileUpper : Prop :=
  ∀ X : Finset Cube, X.card ≤ 9 →
    ∃ p ∈ (pareto X.card).flatMap perms, below (cubeAxisProfile X) p = true

private theorem axis_bounds {X : Finset Cube} {p : ℕ × ℕ × ℕ}
    (h : below (cubeAxisProfile X) p = true) :
    shiftCount X cubeFirst ≤ p.1 ∧ shiftCount X cubeSecond ≤ p.2.1 ∧
      shiftCount X cubeThird ≤ p.2.2 := by
  exact of_decide_eq_true h

private theorem idealUpper_impossible (hprofile : AxisProfileUpper) (X Y Z : Finset Cube) (k : ℕ)
    (hX : X.card ≤ 9) (hY : Y.card ≤ 9) (hZ : Z.card ≤ 9)
    (hcheck : idealUpper X.card Y.card Z.card k = true)
    (h1 : k ≤ horizontalScore X Y Z cubeFirst)
    (h2 : k ≤ horizontalScore X Y Z cubeSecond)
    (h3 : k ≤ horizontalScore X Y Z cubeThird) : False := by
  obtain ⟨p,hp,hpb⟩ := hprofile X hX
  obtain ⟨q,hq,hqb⟩ := hprofile Y hY
  obtain ⟨r,hr,hrb⟩ := hprofile Z hZ
  obtain ⟨hp1,hp2,hp3⟩ := axis_bounds hpb
  obtain ⟨hq1,hq2,hq3⟩ := axis_bounds hqb
  obtain ⟨hr1,hr2,hr3⟩ := axis_bounds hrb
  have hc : below (k,k,k) (plus p (plus q r)) = true := by
    unfold below
    apply decide_eq_true
    simp only [plus]
    unfold horizontalScore at h1 h2 h3
    omega
  have he : ((pareto X.card).flatMap perms |>.any fun p =>
    (pareto Y.card).flatMap perms |>.any fun q =>
      (pareto Z.card).flatMap perms |>.any fun r =>
        below (k,k,k) (plus p (plus q r))) = true :=
    List.any_eq_true.mpr ⟨p,hp,List.any_eq_true.mpr ⟨q,hq,List.any_eq_true.mpr ⟨r,hr,hc⟩⟩⟩
  unfold idealUpper at hcheck
  rw [he] at hcheck
  contradiction

/-- Removing h points can destroy at most 2h ordered hits of any fixed direction. -/
private theorem shiftCount_le_of_subset_card {X Y : Finset Cube} (hXY : X ⊆ Y) (d : Cube) :
    shiftCount Y d ≤ shiftCount X d + 2*(Y.card-X.card) := by
  let M := Y \ X
  let H := Y.filter fun p => d+p ∈ Y
  let G := X.filter fun p => d+p ∈ X
  let M' := M.map (Equiv.addLeft (-d)).toEmbedding
  have hsub : H ⊆ G ∪ M ∪ M' := by
    intro p hp
    obtain ⟨hpY,hdpY⟩ := mem_filter.mp hp
    by_cases hpX : p ∈ X
    · by_cases hdpX : d+p ∈ X
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hpX,hdpX⟩))))
      · apply mem_union.mpr
        right
        exact mem_map.mpr ⟨d+p,mem_sdiff.mpr ⟨hdpY,hdpX⟩,by simp⟩
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hpY,hpX⟩))))
  have hcardM : M.card = Y.card-X.card := card_sdiff_of_subset hXY
  have hcardM' : M'.card = M.card := card_map _
  have h := card_le_card hsub
  have h' := card_union_le (G ∪ M) M'
  have h'' := card_union_le G M
  change H.card ≤ _ at h
  change H.card ≤ G.card + _
  omega

private theorem close_equal_six (hprofile : AxisProfileUpper) (X Y Z : Finset Cube)
    (hX : X.card = 0) (hY : Y.card = 6) (hZ : Z.card = 6)
    (hcross : crossScore X Y Z + 6 = X.card+Y.card+Z.card)
    (hin : ∀ d ∈ ({cubeFirst,cubeSecond,cubeThird} : Finset Cube),
      X.card+Y.card+Z.card-6 ≤ horizontalScore X Y Z d) : False := by
  have hs : X = ∅ := card_eq_zero.mp hX
  have hn := nested_of_zero_defect X Y Z 6 (by omega) (by omega)
    (by rw [hX,hY,hZ]; decide) hcross
  have he : Y = Z := eq_of_subset_of_card_le hn.2 (by omega)
  have h (d : Cube) (hd : d ∈ ({cubeFirst,cubeSecond,cubeThird} : Finset Cube)) :
      3 ≤ horizontalScore ∅ ∅ Z d := by
    have hh := hin d hd
    rw [hX,hY,hZ,hs,he] at hh
    simp only [horizontalScore, shiftCount, filter_empty, card_empty, zero_add] at hh ⊢
    omega
  apply idealUpper_impossible hprofile ∅ ∅ Z 3 (by decide) (by decide) (by omega)
    (by rw [card_empty,hZ]; exact equal_six_excluded)
    (h _ (by simp)) (h _ (by simp)) (h _ (by simp))

private theorem close_near_five (hprofile : AxisProfileUpper) (X Y Z : Finset Cube)
    (hX : X.card = 0) (hY : Y.card = 5) (hZ : Z.card = 5)
    (hcross : crossScore X Y Z + 6 = X.card+Y.card+Z.card)
    (hin : ∀ d ∈ ({cubeFirst,cubeSecond,cubeThird} : Finset Cube),
      X.card+Y.card+Z.card-6 ≤ horizontalScore X Y Z d) : False := by
  have hs : X = ∅ := card_eq_zero.mp hX
  have hInter : (Y ∩ Z).card = 4 := by
    rw [hs,hY,hZ,card_empty] at hcross
    simp [crossScore] at hcross
    omega
  have h (d : Cube) (hd : d ∈ ({cubeFirst,cubeSecond,cubeThird} : Finset Cube)) :
      4 ≤ shiftCount Y d + shiftCount Z d := by
    have hh := hin d hd
    rw [hX,hY,hZ,hs] at hh
    simpa [horizontalScore,shiftCount] using hh
  obtain ⟨p,hp,hpb⟩ := hprofile Y (by omega)
  obtain ⟨q,hq,hqb⟩ := hprofile Z (by omega)
  rw [hY] at hp
  rw [hZ] at hq
  obtain ⟨hp1,hp2,hp3⟩ := axis_bounds hpb
  obtain ⟨hq1,hq2,hq3⟩ := axis_bounds hqb
  have h1 := h cubeFirst (by simp)
  have h2 := h cubeSecond (by simp)
  have h3 := h cubeThird (by simp)
  have hb : below (4,4,4) (plus p q) = true := by
    unfold below
    apply decide_eq_true
    simp only [plus]
    omega
  have htable := List.all_eq_true.mp (List.all_eq_true.mp five_axis_pairs p hp) q hq
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at htable
  have hpSum : p.1+p.2.1+p.2.2 = 6 := htable.1.1
  have hqSum : q.1+q.2.1+q.2.2 = 6 := htable.1.2
  have hpE : shiftCount Y cubeFirst = p.1 ∧ shiftCount Y cubeSecond = p.2.1 ∧
      shiftCount Y cubeThird = p.2.2 := by omega
  have hqE : shiftCount Z cubeFirst = q.1 ∧ shiftCount Z cubeSecond = q.2.1 ∧
      shiftCount Z cubeThird = q.2.2 := by omega
  have hdiff (d : Cube) : shiftCount Y d ≤ shiftCount Z d+2 ∧
      shiftCount Z d ≤ shiftCount Y d+2 := by
    have hy := shiftCount_le_of_subset_card (inter_subset_left : Y ∩ Z ⊆ Y) d
    have hz := shiftCount_le_of_subset_card (inter_subset_right : Y ∩ Z ⊆ Z) d
    have hy' := shiftCount_mono (inter_subset_left : Y ∩ Z ⊆ Y) d
    have hz' := shiftCount_mono (inter_subset_right : Y ∩ Z ⊆ Z) d
    rw [hY,hInter] at hy
    rw [hZ,hInter] at hz
    omega
  have hd1 := hdiff cubeFirst
  have hd2 := hdiff cubeSecond
  have hd3 := hdiff cubeThird
  have hbad := htable.2
  omega

private theorem axial_row_check :
    axialRows.all (fun row =>
      let (a,b,c,q) := row
      decide (a ≤ 9 ∧ b ≤ 9 ∧ c ≤ 9) &&
      (idealUpper a b c (a+b+c-q) ||
        decide (a = 0 ∧ b = 6 ∧ c = 6 ∧ q = 6) ||
        decide (a = 0 ∧ b = 5 ∧ c = 5 ∧ q = 6))) = true := by decide +kernel

/-- All ten axial cases follow from the per-slice compressed axis profile. -/
private theorem axialExclusion_of_profile (hprofile : AxisProfileUpper) : AxialExclusion := by
  intro X Y Z q hrow hin hcross
  have hh := List.all_eq_true.mp axial_row_check _ hrow
  change (decide (X.card ≤ 9 ∧ Y.card ≤ 9 ∧ Z.card ≤ 9) &&
      (idealUpper X.card Y.card Z.card (X.card+Y.card+Z.card-q) ||
        decide (X.card = 0 ∧ Y.card = 6 ∧ Z.card = 6 ∧ q = 6) ||
        decide (X.card = 0 ∧ Y.card = 5 ∧ Z.card = 5 ∧ q = 6))) = true at hh
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh.2 with (hcheck | ⟨hX,hY,hZ,rfl⟩) | ⟨hX,hY,hZ,rfl⟩
  · exact idealUpper_impossible hprofile X Y Z _ hh.1.1 hh.1.2.1 hh.1.2.2 hcheck
      (hin _ (by simp)) (hin _ (by simp)) (hin _ (by simp))
  · exact close_equal_six hprofile X Y Z hX hY hZ hcross hin
  · exact close_near_five hprofile X Y Z hX hY hZ hcross hin

private theorem exact22_23_of_axis_profile (hprofile : AxisProfileUpper) {n t : ℕ}
    (hn : 4 ≤ n) (ht : t < 3^n) :
    IsGreatest (scores n 22 t) (proposed 22 t) ∧
      IsGreatest (scores n 23 t) (proposed 23 t) :=
  exact22_23_of_axial (axialExclusion_of_profile hprofile) hn ht

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset
open scoped BigOperators

/-- The three axial scores of a slice are simultaneously dominated by the scores
of an ideal encoded by three nonincreasing rows of heights. -/
private def IdealScoreUpper : Prop :=
  ∀ X : Finset Cube, X.card ≤ 9 →
    ∃ p q r : ℕ × ℕ × ℕ,
      p ∈ heights ∧ q ∈ heights ∧ r ∈ heights ∧
      below q p = true ∧ below r q = true ∧
      mass p + mass q + mass r = X.card ∧ below (cubeAxisProfile X) (scoreAxes p q r) = true

private theorem below_trans {u v w : ℕ × ℕ × ℕ} (h : below u v = true) (h' : below v w = true) :
    below u w = true := by
  have h₁ : u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2 := of_decide_eq_true h
  have h₂ : v.1 ≤ w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2 ≤ w.2.2 := of_decide_eq_true h'
  exact decide_eq_true ⟨h₁.1.trans h₂.1,h₁.2.1.trans h₂.2.1,h₁.2.2.trans h₂.2.2⟩

/-- Undo the coordinate permutation used in the sorted ideal-axis table. -/
private theorem unsort_dominator (u v : ℕ × ℕ × ℕ) (h : below (sort u) v = true) :
    ∃ w ∈ perms v, below u w = true := by
  rcases u with ⟨x,y,z⟩
  obtain ⟨a,b,c,hperm,hab,hbc⟩ := exists_sorted3 id x y z
  change a ≤ b at hab
  change b ≤ c at hbc
  have hs : sort (x,y,z) = (a,b,c) := by
    rcases hperm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp only [sort,mass,Prod.mk.injEq] <;> omega
  rw [hs] at h
  obtain ⟨h₁,h₂,h₃⟩ : a ≤ v.1 ∧ b ≤ v.2.1 ∧ c ≤ v.2.2 := of_decide_eq_true h
  rcases v with ⟨i,j,k⟩
  rcases hperm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨(i,j,k),by simp [perms],decide_eq_true ⟨h₁,h₂,h₃⟩⟩
  · exact ⟨(i,k,j),by simp [perms],decide_eq_true ⟨h₁,h₃,h₂⟩⟩
  · exact ⟨(j,i,k),by simp [perms],decide_eq_true ⟨h₂,h₁,h₃⟩⟩
  · exact ⟨(k,i,j),by simp [perms],decide_eq_true ⟨h₃,h₁,h₂⟩⟩
  · exact ⟨(j,k,i),by simp [perms],decide_eq_true ⟨h₂,h₃,h₁⟩⟩
  · exact ⟨(k,j,i),by simp [perms],decide_eq_true ⟨h₃,h₂,h₁⟩⟩

private theorem axisProfile_of_idealScore (hideal : IdealScoreUpper) : AxisProfileUpper := by
  intro X hX
  obtain ⟨p,q,r,hp,hq,hr,hpq,hqr,hm,hscore⟩ := hideal X hX
  obtain ⟨v,hv,hb⟩ := ideal_axis_profile p q r hp hq hr hpq hqr (hm ▸ hX)
  obtain ⟨w,hw,hw'⟩ := unsort_dominator (scoreAxes p q r) v hb
  rw [hm] at hv
  exact ⟨w,List.mem_flatMap.mpr ⟨v,hv,hw⟩,below_trans hscore hw'⟩

/-- The published formula, with the sole outstanding geometric premise expressed
as the simultaneous ideal-axis domination property. -/
private theorem exact_published_of_idealScore (h : IdealScoreUpper) {n t : ℕ}
    (hn : 4 ≤ n) (ht : t < 3 ^ n) (s : ℕ) (hs : s = 22 ∨ s = 23) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * (t - t % 27) + (t % 27) ^ 2 -
        (27 - s) * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) := by
  rw [← TwentyTwoThree.proposed_eq_published]
  obtain ⟨h22,h23⟩ := exact22_23_of_axis_profile (axisProfile_of_idealScore h) hn ht
  rcases hs with rfl | rfl
  · exact h22
  · exact h23

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open Finset
open Transverse23

/-- The greatest attainable ordered additive-triple count for twenty-two shifts. -/
theorem result_twentytwo {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 22 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (22 * (t - t % 27) + (t % 27) ^ 2 -
        5 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) :=
  exact_published_of_idealScore (fun X _ => exists_axis_profile_inputs X) hn ht 22 (Or.inl rfl)

/-- The greatest attainable ordered additive-triple count for twenty-three shifts. -/
theorem result_twentythree {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 23 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (23 * (t - t % 27) + (t % 27) ^ 2 -
        4 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) :=
  exact_published_of_idealScore (fun X _ => exists_axis_profile_inputs X) hn ht 23 (Or.inr rfl)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
