/- GID: D5/S3/Combinatorics/Polycubes/ThresholdPairOptima
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdPairOptima
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Sort]
   utility: none
   digest: Opposite-parity optima of two-change threshold covers require at least radius plus five axes at odd radius at least three. -/

import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
import D5.S3.Combinatorics.Polycubes.ThresholdPairCarriers

/-! At odd radius at least three, opposite-parity optima of complete two-change threshold
listings cross and require at least radius plus five axes. -/

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction

open D5.S3.Combinatorics.Polycubes.ThresholdPairCarriers

namespace D5.S3.Combinatorics.Polycubes.ThresholdPairOptima

private theorem carrierCost_comm {k r : ℕ} (A C : Finset (Fin k)) :
    carrierCost r A C = carrierCost r C A := by
  simp only [carrierCost, union_comm A C, inter_comm A C]

private theorem carrierOverlap_comm_left {k : ℕ} (A C B D : Finset (Fin k)) :
    carrierOverlap A C B D = carrierOverlap C A B D := by
  simp only [carrierOverlap, union_comm A C, inter_comm A C]

private theorem carrierOverlap_comm_pairs {k : ℕ} (A C B D : Finset (Fin k)) :
    carrierOverlap A C B D = carrierOverlap B D A C := by
  simp only [carrierOverlap, inter_comm (A ∪ C) (B ∪ D), inter_comm (A ∩ C) (B ∩ D)]

private theorem maximal_overlap_forces_nested_carriers {k r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} {A C B D : Finset (Fin k)}
    (positive : 0 < r) (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (costs : carrierCost r A C = carrierCost r B D)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      carrierCost r A C ≤ carrierCost r S T)
    (crossAC : A ∩ C ⊆ B ∪ D) (crossBD : B ∩ D ⊆ A ∪ C)
    (sameParityAC : A.card % 2 = C.card % 2) (sameParityBD : B.card % 2 = D.card % 2)
    (differentParity : A.card % 2 ≠ B.card % 2)
    (most : ∀ P Q R S, minimalWinner w q P → minimalWinner w q Q →
      minimalWinner w q R → minimalWinner w q S →
      carrierCost r P Q = carrierCost r A C → carrierCost r R S = carrierCost r A C →
      P.card % 2 = Q.card % 2 → R.card % 2 = S.card % 2 → P.card % 2 ≠ R.card % 2 →
      carrierOverlap P Q R S ≤ carrierOverlap A C B D) :
    ((A ∪ C ⊆ B ∪ D) ∨ (B ∪ D ⊆ A ∪ C)) ∧
      ((A ∩ C ⊆ B ∩ D) ∨ (B ∩ D ⊆ A ∩ C)) := by
  classical
  have block_left (P Q : Finset (Fin k)) (a b : Fin k)
      (mP : minimalWinner w q P) (mQ : minimalWinner w q Q)
      (pCard : P.card % 2 = A.card % 2) (qCard : Q.card % 2 = A.card % 2)
      (sameCost : carrierCost r P Q = carrierCost r A C)
      (sameOverlap : carrierOverlap P Q B D = carrierOverlap A C B D)
      (aP : a ∈ P) (bP : b ∉ P) (weight : w a ≤ w b)
      (carrier :
        (a ∉ Q ∧ a ∉ B ∪ D ∧ b ∉ Q ∧ b ∈ B ∪ D) ∨
          (a ∈ Q ∧ a ∉ B ∩ D ∧ b ∈ Q ∧ b ∈ B ∩ D)) : False := by
    have atMin : ∀ S T, minimalWinner w q S → minimalWinner w q T →
        carrierCost r P Q ≤ carrierCost r S T := by
      intro S T hS hT
      rw [sameCost]
      exact minimum S T hS hT
    obtain ⟨rep, sz, val, gain⟩ := stronger_axis_increases_carrier_overlap (B := B) (D := D)
      positive mP mQ atMin aP bP weight carrier
    have h := most _ Q B D rep mQ mB mD (val.trans sameCost) costs.symm
      (by rw [sz, pCard, qCard]) sameParityBD (by rwa [sz, pCard])
    rw [gain, sameOverlap] at h
    omega
  have block_right (P Q : Finset (Fin k)) (a b : Fin k)
      (mP : minimalWinner w q P) (mQ : minimalWinner w q Q)
      (pCard : P.card % 2 = B.card % 2) (qCard : Q.card % 2 = B.card % 2)
      (sameCost : carrierCost r P Q = carrierCost r B D)
      (sameOverlap : carrierOverlap P Q A C = carrierOverlap A C B D)
      (aP : a ∈ P) (bP : b ∉ P) (weight : w a ≤ w b)
      (carrier :
        (a ∉ Q ∧ a ∉ A ∪ C ∧ b ∉ Q ∧ b ∈ A ∪ C) ∨
          (a ∈ Q ∧ a ∉ A ∩ C ∧ b ∈ Q ∧ b ∈ A ∩ C)) : False := by
    have atMin : ∀ S T, minimalWinner w q S → minimalWinner w q T →
        carrierCost r P Q ≤ carrierCost r S T := by
      intro S T hS hT
      rw [sameCost, ← costs]
      exact minimum S T hS hT
    obtain ⟨rep, sz, val, gain⟩ := stronger_axis_increases_carrier_overlap (B := A) (D := C)
      positive mP mQ atMin aP bP weight carrier
    have h := most _ Q A C rep mQ mA mC (val.trans (sameCost.trans costs.symm)) rfl
      (by rw [sz, pCard, qCard]) sameParityAC (by rw [sz, pCard]; exact differentParity.symm)
    rw [gain, sameOverlap] at h
    omega
  constructor
  · by_contra! no
    obtain ⟨a, aHere, aAway⟩ : ∃ a ∈ A ∪ C, a ∉ B ∪ D := by
      by_contra! h
      exact no.1 (fun _ he => h _ he)
    obtain ⟨b, bHere, bAway⟩ : ∃ b ∈ B ∪ D, b ∉ A ∪ C := by
      by_contra! h
      exact no.2 (fun _ he => h _ he)
    rcases le_total (w a) (w b) with le | le
    · rcases mem_union.mp aHere with aA | aC
      · exact block_left A C a b mA mC rfl sameParityAC.symm rfl rfl aA
          (fun hb => bAway (mem_union_left _ hb)) le
          (Or.inl ⟨fun h => aAway (crossAC (mem_inter.mpr ⟨aA, h⟩)), aAway,
            fun h => bAway (mem_union_right _ h), bHere⟩)
      · exact block_left C A a b mC mA sameParityAC.symm rfl
          (carrierCost_comm _ _) (carrierOverlap_comm_left _ _ _ _) aC
          (fun hb => bAway (mem_union_right _ hb)) le
          (Or.inl ⟨fun h => aAway (crossAC (mem_inter.mpr ⟨h, aC⟩)), aAway,
            fun h => bAway (mem_union_left _ h), bHere⟩)
    · rcases mem_union.mp bHere with bB | bD
      · exact block_right B D b a mB mD rfl sameParityBD.symm rfl
          (carrierOverlap_comm_pairs _ _ _ _) bB
          (fun ha => aAway (mem_union_left _ ha)) le
          (Or.inl ⟨fun h => bAway (crossBD (mem_inter.mpr ⟨bB, h⟩)), bAway,
            fun h => aAway (mem_union_right _ h), aHere⟩)
      · exact block_right D B b a mD mB sameParityBD.symm rfl
          (carrierCost_comm _ _) (by rw [carrierOverlap_comm_left D B, carrierOverlap_comm_pairs B D]) bD
          (fun ha => aAway (mem_union_right _ ha)) le
          (Or.inl ⟨fun h => bAway (crossBD (mem_inter.mpr ⟨h, bD⟩)), bAway,
            fun h => aAway (mem_union_left _ h), aHere⟩)
  · by_contra! no
    obtain ⟨a, aHere, aAway⟩ : ∃ a ∈ A ∩ C, a ∉ B ∩ D := by
      by_contra! h
      exact no.1 (fun _ he => h _ he)
    obtain ⟨b, bHere, bAway⟩ : ∃ b ∈ B ∩ D, b ∉ A ∩ C := by
      by_contra! h
      exact no.2 (fun _ he => h _ he)
    obtain ⟨aA, aC⟩ := mem_inter.mp aHere
    obtain ⟨bB, bD⟩ := mem_inter.mp bHere
    rcases le_total (w a) (w b) with le | le
    · rcases mem_union.mp (crossBD bHere) with bA | bC
      · exact block_left C A a b mC mA sameParityAC.symm rfl (carrierCost_comm _ _)
          (carrierOverlap_comm_left _ _ _ _) aC (fun h => bAway (mem_inter.mpr ⟨bA,h⟩))
          le (Or.inr ⟨aA, aAway, bA, bHere⟩)
      · exact block_left A C a b mA mC rfl sameParityAC.symm rfl rfl
          aA (fun h => bAway (mem_inter.mpr ⟨h,bC⟩)) le (Or.inr ⟨aC, aAway, bC, bHere⟩)
    · rcases mem_union.mp (crossAC aHere) with aB | aD
      · exact block_right D B b a mD mB sameParityBD.symm rfl (carrierCost_comm _ _)
          (by rw [carrierOverlap_comm_left D B, carrierOverlap_comm_pairs B D])
          bD (fun h => aAway (mem_inter.mpr ⟨aB,h⟩)) le (Or.inr ⟨bB, bAway, aB, aHere⟩)
      · exact block_right B D b a mB mD rfl sameParityBD.symm rfl
          (carrierOverlap_comm_pairs _ _ _ _) bB (fun h => aAway (mem_inter.mpr ⟨h,aD⟩))
          le (Or.inr ⟨bD,bAway,aD,aHere⟩)


/-- The four rows form two equal-cost, internally same-parity pairs with opposite parities. -/
def oppositeParityPairsAtCost {k r : ℕ} (w : Fin k → ℕ) (q target : ℕ)
    (A B C D : Finset (Fin k)) : Prop :=
  minimalWinner w q A ∧ minimalWinner w q B ∧ minimalWinner w q C ∧ minimalWinner w q D ∧
    carrierCost r A C = target ∧ carrierCost r B D = target ∧
    A.card % 2 = C.card % 2 ∧ B.card % 2 = D.card % 2 ∧ A.card % 2 ≠ B.card % 2

private theorem lower_bound_for_crossing_optima {k n r lower : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (cross : ∀ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D →
      A ≠ C ∧ B ≠ D ∧ A ∩ C ⊆ B ∪ D ∧ B ∩ D ⊆ A ∪ C)
    (existsOptima : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D)
    (hr : 3 ≤ r)
    (nested : ∀ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D →
      A ≠ C → A ∪ C ⊆ B ∪ D → B ∩ D ⊂ A ∩ C → lower ≤ k) : lower ≤ k := by
  classical
  let pool := (univ : Finset (Fin 4 → Finset (Fin k))).filter fun P =>
    oppositeParityPairsAtCost (r := r) w q target (P 0) (P 1) (P 2) (P 3)
  let measure (P : Fin 4 → Finset (Fin k)) := carrierOverlap (P 0) (P 2) (P 1) (P 3)
  have member (A B C D : Finset (Fin k)) (p : oppositeParityPairsAtCost (r := r) w q target A B C D) :
      (![A, B, C, D] : Fin 4 → Finset (Fin k)) ∈ pool := by
    simpa [pool] using p
  have nonempty : pool.Nonempty := by
    obtain ⟨A, B, C, D, opts⟩ := existsOptima
    exact ⟨![A, B, C, D], member A B C D opts⟩
  obtain ⟨P, pIn, maximal⟩ := pool.exists_max_image measure nonempty
  let A := P 0
  let B := P 1
  let C := P 2
  let D := P 3
  have eval : measure P = carrierOverlap A C B D := rfl
  have p : oppositeParityPairsAtCost (r := r) w q target A B C D := (mem_filter.mp pIn).2
  obtain ⟨acNe, bdNe, acSub, bdSub⟩ := cross A B C D p
  obtain ⟨aMin, bMin, cMin, dMin, aVal, bVal, acPar, bdPar, abPar⟩ := p
  have atMost (V W X Y : Finset (Fin k))
      (vMin : minimalWinner w q V) (wMin : minimalWinner w q W)
      (xMin : minimalWinner w q X) (yMin : minimalWinner w q Y)
      (vxVal : carrierCost r V X = carrierCost r A C)
      (wyVal : carrierCost r W Y = carrierCost r A C)
      (vxPar : V.card % 2 = X.card % 2) (wyPar : W.card % 2 = Y.card % 2)
      (vwPar : V.card % 2 ≠ W.card % 2) : carrierOverlap V X W Y ≤ carrierOverlap A C B D := by
    have vm := member V W X Y ⟨vMin, wMin, xMin, yMin, vxVal.trans aVal,
      wyVal.trans aVal, vxPar, wyPar, vwPar⟩
    have h := maximal ![V,W,X,Y] vm
    change carrierOverlap V X W Y ≤ measure P at h
    rwa [eval] at h
  have ordered := maximal_overlap_forces_nested_carriers (by omega : 0 < r)
    aMin cMin bMin dMin (aVal.trans bVal.symm) (by simpa only [aVal] using minimum)
    acSub bdSub acPar bdPar abPar
    (fun V X W Y vm xm wm ym v xv p₁ p₂ p₃ => atMost V W X Y vm wm xm ym v xv p₁ p₂ p₃)
  have unequalBD : D.card % 2 ≠ A.card % 2 := by simpa only [← bdPar] using abPar.symm
  have unequalAC : C.card % 2 ≠ B.card % 2 := by simpa only [← acPar] using abPar
  have inj : Function.Injective P := by
    intro i j h
    have parity := congrArg (fun (S : Finset (Fin k)) => S.card % 2) h
    fin_cases i <;> fin_cases j <;> (try rfl) <;>
      (first
        | exact (acNe h).elim
        | exact (acNe h.symm).elim
        | exact (bdNe h).elim
        | exact (bdNe h.symm).elim
        | exact (abPar parity).elim
        | exact (abPar parity.symm).elim
        | exact (unequalBD parity.symm).elim
        | exact (unequalBD parity).elim
        | exact (unequalAC parity).elim
        | exact (unequalAC parity.symm).elim
        | exact (abPar (acPar.trans (parity.trans bdPar.symm))).elim
        | exact (abPar (acPar.trans (parity.symm.trans bdPar.symm))).elim)
  have imposs (U : A ∪ C = B ∪ D) (I : A ∩ C = B ∩ D) : False :=
    equal_pair_carriers_impossible w q rows complete bound P inj
      (fun i => by fin_cases i <;> first | exact aMin | exact bMin | exact cMin | exact dMin) U I
  have same_direction (u : A ∪ C ⊆ B ∪ D) (i : A ∩ C ⊆ B ∩ D) : False := by
    have uc := card_le_card u
    have ic := card_le_card i
    have icw := Nat.mul_le_mul_left r ic
    have costs := aVal.trans bVal.symm
    unfold carrierCost at costs
    have ucEq : (A ∪ C).card = (B ∪ D).card := by omega
    have icEq : (A ∩ C).card = (B ∩ D).card := by
      by_contra h
      have icLt := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne ic h) (by omega : 0 < r)
      omega
    exact imposs (eq_of_subset_of_card_le u ucEq.ge) (eq_of_subset_of_card_le i icEq.ge)
  have opposite (u : A ∪ C ⊆ B ∪ D) (i : B ∩ D ⊆ A ∩ C) : lower ≤ k := by
    by_cases he : B ∩ D = A ∩ C
    · exact (same_direction u (by rw [he])).elim
    exact nested A B C D ⟨aMin, bMin, cMin, dMin, aVal, bVal, acPar, bdPar, abPar⟩
      acNe u (Finset.ssubset_iff_subset_ne.mpr ⟨i, he⟩)
  rcases ordered with ⟨u | u, i | i⟩
  · exact (same_direction u i).elim
  · exact opposite u i
  · by_cases eq : A ∩ C = B ∩ D
    · exact (imposs (eq_of_subset_of_card_le u (by
        have hc := aVal.trans bVal.symm
        simp only [carrierCost, eq] at hc
        omega)).symm eq).elim
    exact nested B A D C ⟨bMin, aMin, dMin, cMin, bVal, aVal, bdPar, acPar, abPar.symm⟩
      bdNe u (Finset.ssubset_iff_subset_ne.mpr ⟨i, eq⟩)
  · have uc := card_le_card u
    have ic := card_le_card i
    have icw := Nat.mul_le_mul_left r ic
    have costs := aVal.trans bVal.symm
    unfold carrierCost at costs
    have ucEq : (B ∪ D).card = (A ∪ C).card := by omega
    have icEq : (B ∩ D).card = (A ∩ C).card := by
      by_contra h
      have icLt := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne ic h) (by omega : 0 < r)
      omega
    exact (imposs (eq_of_subset_of_card_le u ucEq.ge).symm
      (eq_of_subset_of_card_le i icEq.ge).symm).elim



private theorem small_radius_for_crossing_optima {k n r : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (cross : ∀ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D →
      A ≠ C ∧ B ≠ D ∧ A ∩ C ⊆ B ∪ D ∧ B ∩ D ⊆ A ∪ C)
    (existsOptima : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D)
    (hr : 3 ≤ r) : r + 5 ≤ k :=
  lower_bound_for_crossing_optima w q target rows complete bound minimum cross existsOptima hr
    (fun A B C D ⟨aMin, bMin, cMin, dMin, aVal, bVal, acPar, bdPar, abPar⟩ acNe u i =>
      threshold_narrow_radius_for_nested_pair_gap w q rows complete bound A B C D acNe u i
        (aVal.trans bVal.symm) acPar abPar.symm (by simpa only [← bdPar] using abPar.symm)
        aMin bMin cMin dMin hr)


private def columnCost (r : ℕ) (a c : Bool) : ℕ :=
  (if a || c then 1 else 0) + r * (if a && c then 1 else 0)

private theorem carrierCost_columns {k r : ℕ} (A C : Finset (Fin k)) :
    carrierCost r A C = ∑ x : Fin k, columnCost r (decide (x ∈ A)) (decide (x ∈ C)) := by
  classical
  unfold carrierCost columnCost
  rw [sum_add_distrib, ← mul_sum]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sum_boole]
  have hu : ({x | x ∈ A ∨ x ∈ C} : Finset (Fin k)) = A ∪ C := by ext x; simp
  have hi : ({x | x ∈ A ∧ x ∈ C} : Finset (Fin k)) = A ∩ C := by ext x; simp
  rw [hu, hi]
  rfl

private theorem column_four_point (r : ℕ) (hr : 1 ≤ r) (a b c d : Bool)
    (allowed : ¬ (a = true ∧ b = false ∧ c = true ∧ d = false) ∧
      ¬ (a = false ∧ b = true ∧ c = false ∧ d = true)) :
    columnCost r a c + columnCost r b d ≤ columnCost r a b + columnCost r c d ∧
      columnCost r a c + columnCost r b d ≤ columnCost r a d + columnCost r b c := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [columnCost] <;> omega

private theorem carrier_four_point {k r : ℕ} (hr : 1 ≤ r) (A B C D : Finset (Fin k))
    (altAC : A ∩ C ⊆ B ∪ D) (altBD : B ∩ D ⊆ A ∪ C) :
    carrierCost r A C + carrierCost r B D ≤ carrierCost r A B + carrierCost r C D ∧
      carrierCost r A C + carrierCost r B D ≤ carrierCost r A D + carrierCost r B C := by
  rw [carrierCost_columns (r := r) A C, carrierCost_columns B D,
    carrierCost_columns A B, carrierCost_columns C D,
    carrierCost_columns A D, carrierCost_columns B C]
  simp only [← sum_add_distrib]
  have point (x : Fin k) := column_four_point r hr
    (decide (x ∈ A)) (decide (x ∈ B)) (decide (x ∈ C)) (decide (x ∈ D))
  have valid (x : Fin k) :
      ¬ (decide (x ∈ A) = true ∧ decide (x ∈ B) = false ∧ decide (x ∈ C) = true ∧
        decide (x ∈ D) = false) ∧
      ¬ (decide (x ∈ A) = false ∧ decide (x ∈ B) = true ∧ decide (x ∈ C) = false ∧
        decide (x ∈ D) = true) := by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨a, b, c, d⟩
      exact (mem_union.mp (altAC (mem_inter.mpr ⟨a,c⟩))).elim b d
    · rintro ⟨a, b, c, d⟩
      exact (mem_union.mp (altBD (mem_inter.mpr ⟨b,d⟩))).elim a c
  exact ⟨sum_le_sum (fun x _ => (point x (valid x)).1),
    sum_le_sum (fun x _ => (point x (valid x)).2)⟩

private theorem carrierCost_parity {k r : ℕ} (odd : r % 2 = 1) (A C : Finset (Fin k)) :
    carrierCost r A C % 2 = (A.card + C.card) % 2 := by
  have cards := card_union_add_card_inter A C
  unfold carrierCost
  rw [Nat.add_mod, Nat.mul_mod, odd, one_mul]
  omega

private theorem mixed_cost_higher {k r target : ℕ} (odd : r % 2 = 1)
    {A C B D : Finset (Fin k)}
    (aCost : carrierCost r A C = target) (acPar : A.card % 2 = C.card % 2)
    (diff : B.card % 2 ≠ D.card % 2) (minimum : target ≤ carrierCost r B D) :
    target < carrierCost r B D := by
  have even : target % 2 = 0 := by
    rw [← aCost, carrierCost_parity odd A C, Nat.add_mod, acPar]
    omega
  have oddCost : carrierCost r B D % 2 = 1 := by
    rw [carrierCost_parity odd B D, Nat.add_mod]
    omega
  omega


private theorem no_alternation_of_sorted_rows {k n : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k)) (order : Fin 4 ↪o Fin (n + 1))
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2) :
    rows (order 0) ∩ rows (order 2) ⊆ rows (order 1) ∪ rows (order 3) ∧
      rows (order 1) ∩ rows (order 3) ⊆ rows (order 0) ∪ rows (order 2) := by
  classical
  have no_pattern (x : Fin k) (z : Bool)
      (a : decide (x ∈ rows (order 0)) = z)
      (b : decide (x ∈ rows (order 1)) = !z)
      (c : decide (x ∈ rows (order 2)) = z)
      (d : decide (x ∈ rows (order 3)) = !z) : False := by
    let pattern (i : Fin 4) := decide (x ∈ rows (order i))
    have bits : pattern = ![z, !z, z, !z] := by
      funext i
      fin_cases i <;> assumption
    have allChanges : (changes (fun i (_ : Unit) => pattern i) ()).card = 3 := by
      rw [bits]
      cases z <;> decide
    have mono := restrict_changes (fun i => decide (x ∈ rows i)) order
    exact (by
      change (changes (fun i (_ : Unit) => pattern i) ()).card ≤
        (changes (fun i j => decide (j ∈ rows i)) x).card at mono
      have bad := mono.trans (bound x)
      omega)
  constructor
  · intro x both
    by_contra! neither
    obtain ⟨a, c⟩ := mem_inter.mp both
    have neither' := not_or.mp (by simpa only [mem_union] using neither :
      ¬ (x ∈ rows (order 1) ∨ x ∈ rows (order 3)))
    exact no_pattern x true (decide_eq_true_eq.mpr a) (decide_eq_false_iff_not.mpr neither'.1)
      (decide_eq_true_eq.mpr c) (decide_eq_false_iff_not.mpr neither'.2)
  · intro x both
    by_contra! neither
    obtain ⟨b, d⟩ := mem_inter.mp both
    have neither' := not_or.mp (by simpa only [mem_union] using neither :
      ¬ (x ∈ rows (order 0) ∨ x ∈ rows (order 2)))
    exact no_pattern x false (decide_eq_false_iff_not.mpr neither'.1) (decide_eq_true_eq.mpr b)
      (decide_eq_false_iff_not.mpr neither'.2) (decide_eq_true_eq.mpr d)

private theorem equal_row_four_point {k r : ℕ} (hr : 1 ≤ r) (A B D : Finset (Fin k)) :
    carrierCost r A B + carrierCost r A D ≤ carrierCost r A A + carrierCost r B D := by
  rw [carrierCost_columns (r := r) A B, carrierCost_columns A D,
    carrierCost_columns A A, carrierCost_columns B D]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  revert x
  have bit (a b d : Bool) :
      columnCost r a b + columnCost r a d ≤ columnCost r a a + columnCost r b d := by
    cases a <;> cases b <;> cases d <;> simp [columnCost] <;> omega
  exact fun x _ => bit _ _ _


private def pairing (a b c d : Fin 4) : Finset (Finset (Fin 4)) := {{a,b}, {c,d}}

private abbrev sortedPairing (p : Equiv.Perm (Fin 4)) :=
  pairing (p 0) (p 2) (p 1) (p 3)

private theorem pairing_cases (p : Equiv.Perm (Fin 4)) :
    sortedPairing p = pairing 0 2 1 3 ∨
      pairing (p 0) (p 1) (p 2) (p 3) = pairing 0 2 1 3 ∨
      pairing (p 0) (p 3) (p 1) (p 2) = pairing 0 2 1 3 := by
  revert p
  decide +kernel

private theorem noncrossing_different_parities₁ (p : Equiv.Perm (Fin 4)) :
    pairing (p 0) (p 1) (p 2) (p 3) = pairing 0 2 1 3 →
      (p 0).val % 2 ≠ (p 2).val % 2 ∧ (p 1).val % 2 ≠ (p 3).val % 2 := by
  revert p
  decide +kernel

private theorem noncrossing_different_parities₂ (p : Equiv.Perm (Fin 4)) :
    pairing (p 0) (p 3) (p 1) (p 2) = pairing 0 2 1 3 →
      (p 0).val % 2 ≠ (p 2).val % 2 ∧ (p 1).val % 2 ≠ (p 3).val % 2 := by
  revert p
  decide +kernel

private def pairedCost {k r : ℕ} (P : Fin 4 → Finset (Fin k))
    (edges : Finset (Finset (Fin 4))) : ℕ :=
  ∑ edge ∈ edges, ∑ a ∈ edge, ∑ b ∈ edge.erase a, carrierCost r (P a) (P b)

private theorem pairedCost_eval {k r : ℕ} (P : Fin 4 → Finset (Fin k))
    {a b c d : Fin 4} (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) :
    pairedCost (r := r) P (pairing a b c d) = 2 * (carrierCost r (P a) (P b) +
      carrierCost r (P c) (P d)) := by
  have diff : ({a,b} : Finset (Fin 4)) ∉ ({{c,d}} : Finset (Finset (Fin 4))) := by
    simp only [mem_singleton]
    intro eq
    have has : a ∈ ({c,d} : Finset (Fin 4)) := by rw [← eq]; simp
    simp [ac, ad] at has
  have pair_eval {x y : Fin 4} (ne : x ≠ y) :
      (∑ a ∈ ({x,y} : Finset (Fin 4)), ∑ b ∈ ({x,y} : Finset (Fin 4)).erase a,
        carrierCost r (P a) (P b)) = 2 * carrierCost r (P x) (P y) := by
    have erase₁ : ({x,y} : Finset (Fin 4)).erase x = {y} := by simp [ne]
    have erase₂ : ({x,y} : Finset (Fin 4)).erase y = {x} := by
      rw [pair_comm]
      simp [ne.symm]
    rw [sum_pair ne, erase₁, erase₂, sum_singleton, sum_singleton,
      carrierCost_comm (r := r) (P y) (P x)]
    omega
  unfold pairedCost pairing
  rw [sum_insert diff, sum_singleton, pair_eval ab, pair_eval cd]
  omega

private theorem pairing_transports_avoidance (p : Equiv.Perm (Fin 4)) (m : Fin 4 → Bool) :
    sortedPairing p = pairing 0 2 1 3 →
      (((m (p 0) && m (p 2)) = true → (m (p 1) || m (p 3)) = true) ∧
        ((m (p 1) && m (p 3)) = true → (m (p 0) || m (p 2)) = true)) →
      (((m 0 && m 2) = true → (m 1 || m 3) = true) ∧
        ((m 1 && m 3) = true → (m 0 || m 2) = true)) := by
  revert p m
  decide +kernel

private theorem opposite_parity_optima_cross {k n r : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (A B C D : Finset (Fin k)) (opt : oppositeParityPairsAtCost (r := r) w q target A B C D)
    (hr : 1 ≤ r) (odd : r % 2 = 1) :
    A ≠ C ∧ B ≠ D ∧ A ∩ C ⊆ B ∪ D ∧ B ∩ D ⊆ A ∪ C := by
  classical
  obtain ⟨mA, mB, mC, mD, costAC, costBD, parityAC, parityBD, diffAB⟩ := opt
  have diffAD : A.card % 2 ≠ D.card % 2 := by rwa [← parityBD]
  have diffCB : C.card % 2 ≠ B.card % 2 := by rwa [← parityAC]
  have diffCD : C.card % 2 ≠ D.card % 2 := by rwa [← parityAC, ← parityBD]
  have mixed {S T : Finset (Fin k)} (mS : minimalWinner w q S) (mT : minimalWinner w q T)
      (diff : S.card % 2 ≠ T.card % 2) : target < carrierCost r S T :=
    mixed_cost_higher odd costAC parityAC diff (minimum _ _ mS mT)
  have acNe : A ≠ C := by
    intro eq
    have h := equal_row_four_point hr A B D
    rw [← eq] at costAC
    rw [costAC, costBD] at h
    have b := mixed mA mB diffAB
    have d := mixed mA mD diffAD
    omega
  have bdNe : B ≠ D := by
    intro eq
    have h := equal_row_four_point hr B A C
    rw [← eq] at costBD
    rw [costBD, costAC] at h
    have a := mixed mB mA diffAB.symm
    have c := mixed mB mC diffCB.symm
    omega
  let P : Fin 4 → Finset (Fin k) := ![A,B,C,D]
  have inj : Function.Injective P := by
    intro i j h
    have parity := congrArg (fun (S : Finset (Fin k)) => S.card % 2) h
    fin_cases i <;> fin_cases j <;> (try rfl) <;>
      (first
        | exact (acNe h).elim
        | exact (acNe h.symm).elim
        | exact (bdNe h).elim
        | exact (bdNe h.symm).elim
        | exact (diffAB parity).elim
        | exact (diffAB parity.symm).elim
        | exact (diffAD parity).elim
        | exact (diffAD parity.symm).elim
        | exact (diffCB parity).elim
        | exact (diffCB parity.symm).elim
        | exact (diffCD parity).elim
        | exact (diffCD parity.symm).elim)
  have minimumRow (i : Fin 4) : minimalWinner w q (P i) := by
    fin_cases i <;> first | exact mA | exact mB | exact mC | exact mD
  choose idx idxEq using fun i => (complete (P i)).mp (minimumRow i)
  have idxInj : Function.Injective idx := fun i j e => inj (by rw [← idxEq i, ← idxEq j, e])
  let chosen := univ.map ⟨idx, idxInj⟩
  have cardChosen : chosen.card = 4 := by simp [chosen]
  let order := chosen.orderEmbOfFin cardChosen
  let fromAll : Fin 4 ≃ ↥(univ : Finset (Fin 4)) :=
    ⟨fun i => ⟨i, mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  let select := Finset.equivMap ⟨idx, idxInj⟩ (univ : Finset (Fin 4))
  let p : Equiv.Perm (Fin 4) := (chosen.orderIsoOfFin cardChosen).toEquiv.trans
    ((fromAll.trans select).symm)
  have index (i : Fin 4) : idx (p i) = order i := by
    have h : (fromAll.trans select) (p i) = chosen.orderIsoOfFin cardChosen i := by simp [p]
    exact congrArg Subtype.val h
  have row (i : Fin 4) : rows (order i) = P (p i) := by rw [← index, idxEq]
  obtain ⟨sub₀, sub₁⟩ := no_alternation_of_sorted_rows rows order bound
  simp only [row] at sub₀ sub₁
  have lePairs := carrier_four_point hr (P (p 0)) (P (p 1)) (P (p 2)) (P (p 3)) sub₀ sub₁
  have parityMap (i j : Fin 4) (different : i.val % 2 ≠ j.val % 2) :
      (P i).card % 2 ≠ (P j).card % 2 := by
    fin_cases i <;> fin_cases j <;>
      (first
        | exact (different rfl).elim
        | exact diffAB
        | exact diffAB.symm
        | exact diffAD
        | exact diffAD.symm
        | exact diffCB
        | exact diffCB.symm
        | exact diffCD
        | exact diffCD.symm)
  have distinct (i j : Fin 4) (ne : i ≠ j) : p i ≠ p j := fun e => ne (p.injective e)
  have samePairCost {i j s t : Fin 4} (ij : i ≠ j) (st : s ≠ t) (is' : i ≠ s) (it : i ≠ t)
      (match' : pairing (p i) (p j) (p s) (p t) = pairing 0 2 1 3) :
      carrierCost r (P (p i)) (P (p j)) + carrierCost r (P (p s)) (P (p t)) = 2 * target := by
    have h := congrArg (pairedCost (r := r) P) match'
    rw [pairedCost_eval P (distinct _ _ ij) (distinct _ _ st)
      (distinct _ _ is') (distinct _ _ it),
      pairedCost_eval P (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)
        (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3)] at h
    change _ = 2 * (carrierCost r A C + carrierCost r B D) at h
    rw [costAC, costBD] at h
    omega
  have crossed : sortedPairing p = pairing 0 2 1 3 := by
    rcases pairing_cases p with eq | eq | eq
    · exact eq
    · obtain ⟨h₁,h₂⟩ := noncrossing_different_parities₁ p eq
      have a := mixed (minimumRow (p 0)) (minimumRow (p 2)) (parityMap _ _ h₁)
      have b := mixed (minimumRow (p 1)) (minimumRow (p 3)) (parityMap _ _ h₂)
      have eqCost := samePairCost (by decide) (by decide) (by decide) (by decide) eq
      have le := lePairs.1
      omega
    · obtain ⟨h₁,h₂⟩ := noncrossing_different_parities₂ p eq
      have a := mixed (minimumRow (p 0)) (minimumRow (p 2)) (parityMap _ _ h₁)
      have b := mixed (minimumRow (p 1)) (minimumRow (p 3)) (parityMap _ _ h₂)
      have eqCost := samePairCost (by decide) (by decide) (by decide) (by decide) eq
      have le := lePairs.2
      omega
  have transfer (x : Fin k) :
      ((x ∈ A ∧ x ∈ C) → (x ∈ B ∨ x ∈ D)) ∧
        ((x ∈ B ∧ x ∈ D) → (x ∈ A ∨ x ∈ C)) := by
    have h := pairing_transports_avoidance p (fun i => decide (x ∈ P i)) crossed
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h ⟨fun hx => mem_union.mp (sub₀ (mem_inter.mpr hx)),
      fun hx => mem_union.mp (sub₁ (mem_inter.mpr hx))⟩
  exact ⟨acNe, bdNe, fun x hx => mem_union.mpr ((transfer x).1 (mem_inter.mp hx)),
    fun x hx => mem_union.mpr ((transfer x).2 (mem_inter.mp hx))⟩


/-- For odd radius at least three, two opposite-parity cost-minimizing pairs of threshold winners require at least radius plus five axes. -/
theorem small_radius_for_opposite_parity_minimal_winner_pairs {k n r : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (existsOptima : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D)
    (hr : 3 ≤ r) (odd : r % 2 = 1) : r + 5 ≤ k :=
  small_radius_for_crossing_optima w q target rows complete bound minimum
    (fun A B C D opt => opposite_parity_optima_cross w q target rows complete bound
      minimum A B C D opt (by omega) odd) existsOptima hr


/-- A lower bound for oppositely nested carriers also bounds the axis count of
two optimal pairs from opposite parities. -/
theorem lower_bound_for_opposite_parity_minimal_winner_pairs {k n r lower : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (existsOptima : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D)
    (hr : 3 ≤ r) (odd : r % 2 = 1)
    (nested : ∀ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D →
      A ≠ C → A ∪ C ⊆ B ∪ D → B ∩ D ⊂ A ∩ C → lower ≤ k) : lower ≤ k :=
  lower_bound_for_crossing_optima w q target rows complete bound minimum
    (fun A B C D opt => opposite_parity_optima_cross w q target rows complete bound
      minimum A B C D opt (by omega) odd) existsOptima hr nested

end D5.S3.Combinatorics.Polycubes.ThresholdPairOptima

namespace D5.S3.Combinatorics.Polycubes

export _root_.D5.S3.Combinatorics.Polycubes.ThresholdPairOptima (mixed_cost_higher)

end D5.S3.Combinatorics.Polycubes
