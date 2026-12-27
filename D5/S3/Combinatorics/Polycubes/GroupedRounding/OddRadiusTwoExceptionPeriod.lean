/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The six-axis rectangle has a one-tick floor error exactly at odd multiples of three. -/

import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionRefutation

/-! Exact odd-radius score and tick formulas for the fixed six-axis rectangle. -/

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open CooperativeFillTime ConvexFillRate OrderedFillProbe FillTimePeriodicity OddBoundaryCapacity


namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod

open D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionRefutation.RectangleData

private theorem cap_eq (r : ℕ) (i : Fin 6) : groupCapacity r (asGroup i) = (r / 2 : ℕ) := by
  simp [groupCapacity, axesAt_eq]

private theorem row_offset_eq (r : ℕ) (odd : r % 2 = 1) (j : Fin 7) :
    rowOffset cover r (fun j => (order j).val) j =
      ∑ i : Fin 6, if i ∈ rows j then (1 : ℤ) else -1 := by
  unfold rowOffset
  rw [← Finset.sum_attach]
  change (∑ g : ↥(groups cover), rowSign (fun j => (order j).val) g.val j * low cover r g.val) = _
  rw [← axisGroups.sum_comp]
  apply sum_congr rfl
  intro i _
  change (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) * low cover r (asGroup i).val = _
  have hb := bit_eq j i
  by_cases h : i ∈ rows j
  · have hm : (order j).val ∈ (asGroup i).val := by
      simpa [axisBit, groupMember, h] using hb
    simp [low, axesAt_eq, odd, h, hm]
  · have hm : (order j).val ∉ (asGroup i).val := by
      simpa [axisBit, groupMember, h] using hb
    simp [low, axesAt_eq, odd, h, hm]

private theorem exact_score_eq {S : Type*} [CommRing S] (r : ℕ) (odd : r % 2 = 1)
    (x : ↥(groups cover) → S) (j : Fin 7) :
    originalRows (groupMember order) (rowOffset cover r (fun i => (order i).val)) x j =
      score (rows j) (fun i => 1 + 2 * x (asGroup i)) := by
  unfold originalRows score
  rw [row_offset_eq r odd, ← axisGroups.sum_comp]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_neg]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (if i ∈ rows j then 1 else -1) +
    2 * ((coeff (groupMember order j (asGroup i)) : S) * x (asGroup i)) = _
  rw [bit_eq]
  by_cases h : i ∈ rows j <;> (simp [axisBit, coeff, h]; try ring)

private theorem grid_threshold (r : ℕ) (odd : r % 2 = 1) (p : ℤ) :
    achieves (groupedBest cover r order) p ↔
      ∃ y : Fin 6 → ℤ, (∀ i, 1 ≤ y i ∧ y i ≤ (r : ℤ) ∧ y i % 2 = 1) ∧
        ∀ j : Fin 7, p ≤ score (rows j) y := by
  classical
  rw [groupedBest_correct cover r order complete p]
  constructor
  · rintro ⟨z, box, hs⟩
    refine ⟨fun i => z (asGroup i).val, ?_, fun j => ?_⟩
    · intro i
      have bound := box (asGroup i).val (asGroup i).property
      simp [low, high, axesAt_eq, odd] at bound
      change 1 ≤ z (asGroup i).val ∧ z (asGroup i).val ≤ (r : ℤ) ∧
        z (asGroup i).val % 2 = 1
      omega
    · have h := hs (rows j) (mem_image_of_mem _ (mem_univ j))
      rw [group_label_score _ (mem_image_of_mem _ (mem_univ j))] at h
      exact h
  · rintro ⟨y, box, hs⟩
    let z (W : Finset (Finset (Fin 6))) : ℤ :=
      if h : W ∈ groups cover then y (axisGroups.symm ⟨W, h⟩) else 0
    have readout (i : Fin 6) : z (asGroup i).val = y i := by
      change z (axisGroups i).val = y i
      simp [z]
    refine ⟨z, ?_, fun S hS => ?_⟩
    · intro W hW
      obtain ⟨i, eq⟩ := axisGroups.surjective ⟨W, hW⟩
      have value : (asGroup i).val = W := congrArg Subtype.val eq
      rw [← value, readout]
      have bound := box i
      simp [low, high, axesAt_eq, odd]
      omega
    · rw [group_label_score S hS]
      simp_rw [readout]
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      exact hs j

private def scores {S : Type*} [Ring S] (a b c d e f : S) : Fin 7 → S :=
  ![a-b+c+d+e-f, -a+b+c+d+e-f, a-b+c+d-e+f, -a+b+c+d-e+f,
    -a-b+c-d+e+f, a+b-c-d+e+f, -a-b-c+d+e+f]

private theorem score_readout {S : Type*} [CommRing S] (x : Fin 6 → S) (j : Fin 7) :
    score (rows j) x = scores (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) j := by
  fin_cases j <;> norm_num [score, rows, scores, Fin.sum_univ_succ] <;> ring

private theorem upper (a b c d e f r s : ℝ) (he : e ≤ r) (hf : f ≤ r)
    (hs : ∀ j, s ≤ scores a b c d e f j) : s ≤ 4*r/3 := by
  have h0 := hs 0
  have h3 := hs 3
  have h4 := hs 4
  have h5 := hs 5
  have h6 := hs 6
  simp [scores] at h0 h3 h4 h5 h6
  linarith

private theorem lattice_strict (a b c d e f r s : ℤ) (he : e ≤ r) (hf : f ≤ r)
    (oddC : c % 2 = 1) (oddD : d % 2 = 1) (r3 : 3 ∣ r)
    (hs : ∀ j, s ≤ scores a b c d e f j) : 3*s < 4*r := by
  obtain ⟨t, ht⟩ := r3
  have h0 := hs 0
  have h3 := hs 3
  have h4 := hs 4
  have h5 := hs 5
  have h6 := hs 6
  simp [scores] at h0 h3 h4 h5 h6
  by_contra! bad
  have hc : c = 2*t := by omega
  omega

private theorem lattice_scores (n : ℤ) :
    (∀ j, 8*n ≤ scores (2*n+1) (2*n+1) (4*n+1) (4*n+1) (6*n+1) (6*n+1) j) ∧
    (∀ j, 8*n+2 ≤ scores (2*n+1) (2*n+1) (4*n+3) (4*n+1) (6*n+3) (6*n+3) j) ∧
    (∀ j, 8*n+6 ≤ scores (2*n+1) (2*n+1) (4*n+3) (4*n+3) (6*n+5) (6*n+5) j) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;> simp [scores] <;> omega


private theorem label_even (y : Fin 6 → ℤ) (hy : ∀ i, y i % 2 = 1) (j : Fin 7) :
    scores (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) j % 2 = 0 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have h4 := hy 4
  have h5 := hy 5
  fin_cases j <;> simp [scores] <;> omega

private def gridScore (r : ℕ) : ℤ :=
  2 * (2 * (r : ℤ) / 3 - if r % 3 = 0 then 1 else 0)

private theorem grid_lower (r : ℕ) (odd : r % 2 = 1) :
    achieves (groupedBest cover r order) (gridScore r) := by
  let n : ℤ := (r / 6 : ℕ)
  have nh : 0 ≤ n := by dsimp [n]; positivity
  have decomposition : (r : ℤ) = 6 * n + (r % 6 : ℕ) := by
    dsimp [n]
    exact_mod_cast (show r = 6 * (r / 6) + r % 6 by omega)
  have cases : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5 := by omega
  apply (grid_threshold r odd _).mpr
  have hl := lattice_scores n
  obtain h | h | h := cases
  · have eq : (r : ℤ) = 6 * n + 1 := by simpa [h] using decomposition
    have third : r % 3 ≠ 0 := by omega
    have g : gridScore r = 8*n := by unfold gridScore; simp [third,eq]; omega
    refine ⟨![2*n+1,2*n+1,4*n+1,4*n+1,6*n+1,6*n+1], ?_, fun j => ?_⟩
    · intro i
      fin_cases i <;> simp [eq] <;> omega
    · rw [score_readout, g]
      exact hl.1 j
  · have eq : (r : ℤ) = 6 * n + 3 := by simpa [h] using decomposition
    have third : r % 3 = 0 := by omega
    have g : gridScore r = 8*n+2 := by unfold gridScore; simp [third,eq]; omega
    refine ⟨![2*n+1,2*n+1,4*n+3,4*n+1,6*n+3,6*n+3], ?_, fun j => ?_⟩
    · intro i
      fin_cases i <;> simp [eq] <;> omega
    · rw [score_readout, g]
      exact hl.2.1 j
  · have eq : (r : ℤ) = 6 * n + 5 := by simpa [h] using decomposition
    have third : r % 3 ≠ 0 := by omega
    have g : gridScore r = 8*n+6 := by unfold gridScore; simp [third,eq]; omega
    refine ⟨![2*n+1,2*n+1,4*n+3,4*n+3,6*n+5,6*n+5], ?_, fun j => ?_⟩
    · intro i
      fin_cases i <;> simp [eq] <;> omega
    · rw [score_readout, g]
      exact hl.2.2 j

private theorem exact_grid_at_odd_radius (r : ℕ) (odd : r % 2 = 1) :
    groupedBest cover r order = some (gridScore r) := by
  obtain ⟨p, pg, ple⟩ := grid_lower r odd
  have ok : achieves (groupedBest cover r order) p := ⟨p, pg, le_rfl⟩
  obtain ⟨y, box, rows_ok⟩ := (grid_threshold r odd p).mp ok
  have peven : p % 2 = 0 := by
    by_contra! h
    have improves : achieves (groupedBest cover r order) (p + 1) := by
      apply (grid_threshold r odd _).mpr
      refine ⟨y, box, fun j => ?_⟩
      have he := label_even y (fun i => (box i).2.2) j
      have hp := rows_ok j
      rw [score_readout] at hp ⊢
      omega
    obtain ⟨q,qg,imp⟩ := improves
    have pq : p=q := Option.some.inj (pg.symm.trans qg)
    omega
  have hr (j : Fin 7) : p ≤ scores (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) j :=
    (rows_ok j).trans_eq (score_readout y j)
  have bound : p ≤ gridScore r := by
    by_cases third : r % 3 = 0
    · have divisible : (3 : ℤ) ∣ (r : ℤ) := by
        exact_mod_cast (Nat.dvd_of_mod_eq_zero third)
      have strict := lattice_strict _ _ _ _ _ _ _ _ (box 4).2.1 (box 5).2.1
        (box 2).2.2 (box 3).2.2 divisible hr
      have triple : (r : ℤ) % 3 = 0 := Int.emod_eq_zero_of_dvd divisible
      unfold gridScore
      simp [third]
      omega
    · have original (j : Fin 7) : (p : ℝ) ≤
          scores (y 0 : ℝ) (y 1 : ℝ) (y 2 : ℝ) (y 3 : ℝ) (y 4 : ℝ) (y 5 : ℝ) j := by
        have h := hr j
        fin_cases j <;> simp [scores] at h ⊢ <;> exact_mod_cast h
      have h := upper _ _ _ _ _ _ (r : ℝ) (p : ℝ)
        (by exact_mod_cast (box 4).2.1) (by exact_mod_cast (box 5).2.1) original
      have intBound : 3*p ≤ 4*(r : ℤ) := by exact_mod_cast (show 3*(p : ℝ) ≤ 4*(r : ℝ) by linarith)
      unfold gridScore
      simp [third]
      omega
  simpa only [le_antisymm bound ple] using pg


private theorem exact_real_at_odd_radius (r : ℕ) (odd : r % 2 = 1) (large : 3 ≤ r) :
    IsGreatest (realScores cover r order) (4 * (r : ℝ) / 3) := by
  have lo : (3 : ℝ) ≤ r := by exact_mod_cast large
  have decomposition : (r : ℝ) = 1 + 2 * ((r / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show r = 1 + 2 * (r / 2) by omega)
  constructor
  · let y : Fin 6 → ℝ := ![(r : ℝ)/3, (r : ℝ)/3, 2*r/3, 2*r/3, r, r]
    let x (g : ↥(groups cover)) := (y (axisGroups.symm g) - 1) / 2
    refine ⟨x, ?_, fun j => ?_⟩
    · intro g
      obtain ⟨i,rfl⟩ := axisGroups.surjective g
      have hc : groupCapacity r (axisGroups i) = ((r / 2 : ℕ) : ℤ) := cap_eq r i
      rw [hc, Int.cast_natCast]
      simp only [x, Equiv.symm_apply_apply]
      fin_cases i <;> simp [y] <;> constructor <;> linarith
    · rw [exact_score_eq r odd]
      have eq : (fun i => 1 + 2 * x (asGroup i)) = y := by
        funext i
        change 1 + 2 * ((y (axisGroups.symm (axisGroups i)) - 1) / 2) = _
        rw [Equiv.symm_apply_apply]
        ring
      rw [eq, score_readout]
      fin_cases j <;> simp [y, scores] <;> linarith
  · rintro t ⟨x,hx,hr⟩
    let y (i : Fin 6) := 1 + 2 * x (asGroup i)
    have yhi (i : Fin 6) : y i ≤ (r : ℝ) := by
      have h := (hx (asGroup i)).2
      rw [cap_eq, Int.cast_natCast] at h
      dsimp [y]
      linarith
    have row (j : Fin 7) : t ≤ scores (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) j := by
      have h := hr j
      rw [exact_score_eq r odd, score_readout] at h
      exact h
    exact upper _ _ _ _ _ _ _ _ (yhi 4) (yhi 5) row


private theorem least_at_odd_radius (r : ℕ) (odd : r % 2 = 1) :
    IsLeast {n | AttainableBy L R (r + 1) 14 n}
      (14 * (r + 1) - 3*r + (gridScore r / 2).toNat) := by
  have hk : (bilateralAxes L R).card ≤ 14 := by rw [count_axes]; decide
  have subset : cover ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (14 : ℤ) - baseCapacity L R)).image posSet := by
    intro S hs
    exact winning_pos.mpr ((threshold_complete S).mp hs).1
  have cov : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (14 : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ cover, U ⊆ S := by
    intro S hs
    obtain ⟨U, hU, win⟩ := IntervalThresholdObstruction.minimal_inside (winning_pos.mp hs)
    exact ⟨U, (threshold_complete U).mpr win, hU⟩
  have thresholds (z : ℤ) : z ≤ gridLevel (signFamily L R 14) sign_nonempty r ↔ z ≤ gridScore r := by
    rw [compressed_rectangle_scores L R 14 r e sign_nonempty hk cover z subset cov,
      ← groupedBest_correct cover r order complete, exact_grid_at_odd_radius r odd]
    simp [achieves]
  have level : gridLevel (signFamily L R 14) sign_nonempty r = gridScore r :=
    le_antisymm ((thresholds _).mp le_rfl) ((thresholds _).mpr le_rfl)
  let q := gridScore r / 2
  have qnonneg : 0 ≤ q := by
    dsimp [q, gridScore]
    split <;> omega
  have qeq : 2 * q = gridScore r := by
    dsimp [q, gridScore]
    omega
  have qcast : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg qnonneg
  have timing (n : ℕ) : AttainableBy L R (r+1) 14 n ↔
      14 * (r + 1) - 3*r + q.toNat ≤ n := by
    rw [exact_timing_inequality L R 14 r n hk sign_nonempty, level, count_axes, ← qeq]
    have rq : ((q.toNat : ℕ) : ℤ) = q := qcast
    omega
  exact ⟨(timing _).mpr le_rfl, fun n hn => (timing n).mp hn⟩

private theorem real_floor (r : ℕ) :
    (⌊(2 * ((r : ℝ) + 1) * 14 - (6 : ℝ) * r + 4 * (r : ℝ) / 3) / 2⌋).toNat =
      14*(r+1)-3*r + (2*r)/3 := by
  have f : (⌊2 * (r : ℝ) / 3⌋ : ℤ) = 2 * (r : ℤ) / 3 := by
    apply Int.floor_eq_iff.mpr
    have l : 0 ≤ (2 * (r : ℤ)) % 3 := Int.emod_nonneg _ (by norm_num)
    have u : (2 * (r : ℤ)) % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hL : (3 : ℤ) * (2 * (r : ℤ) / 3) ≤ 2 * (r : ℤ) := by omega
    have hU : 2 * (r : ℤ) < 3 * (2 * (r : ℤ) / 3 + 1) := by omega
    constructor
    · have cast : (3 : ℝ) * ((2 * (r : ℤ) / 3 : ℤ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hL
      linarith
    · have cast : 2 * (r : ℝ) < 3 * (((2 * (r : ℤ) / 3 : ℤ) : ℝ) + 1) := by exact_mod_cast hU
      linarith
  have expand : (2 * ((r : ℝ) + 1) * 14 - (6 : ℝ) * r + 4 * (r : ℝ) / 3) / 2 =
      ((14 * (r + 1) - 3*r : ℕ) : ℝ) + 2 * (r : ℝ) / 3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [expand, Int.floor_natCast_add, f]
  omega

/-- In the fixed rectangle, the floored real tick is one late exactly at odd multiples of three. -/
theorem actual_and_real_floor_at_odd_radius (r : ℕ) (odd : r % 2 = 1) (large : 3 ≤ r) :
    groupedBest cover r order = some (2 * (2 * (r : ℤ) / 3 - if r % 3 = 0 then 1 else 0)) ∧
    ∃ n : ℕ, IsLeast {n | AttainableBy L R (r+1) 14 n} n ∧
      IsGreatest (realScores cover r order) (4*(r : ℝ)/3) ∧
      (⌊(2 * ((r : ℝ) + 1) * 14 - (6 : ℝ) * r + 4*(r : ℝ)/3) / 2⌋).toNat =
        n + (if r % 3 = 0 then 1 else 0) := by
  refine ⟨exact_grid_at_odd_radius r odd, _, least_at_odd_radius r odd,
    exact_real_at_odd_radius r odd large, ?_⟩
  rw [real_floor]
  unfold gridScore
  by_cases third : r % 3 = 0
  · simp [third]
    omega
  · simp [third]
    omega

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod
