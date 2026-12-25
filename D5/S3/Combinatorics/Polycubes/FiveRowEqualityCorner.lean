/- GID: D5/S3/Combinatorics/Polycubes/FiveRowEqualityCorner
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowEqualityCorner
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/FiveRowEquality.rectangle_exceptional_shape_iff; instance=D5.S3.Combinatorics.Polycubes.FiveRowEqualityCorner.distinguishedResidue
   digest: The strict five-row corner test identifies the only fractional sign pattern at the sharp threshold. -/
import D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
import Mathlib.Data.Fin.VecNotation

/-! The strict signed corner threshold identifies the fractional coordinates and row signs at equality. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowEqualityCorner

open Finset Set
open D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding

private abbrev Pattern := Fin 4 → Bool

abbrev Row := Fin 5 → ℤ

def motion (u a b c : ℤ) : Row :=
  ![-u - a + b + c, -u + a - b + c, -u + a + b - c, u - a - b - c, u + a + b + c]

def bias : Row := ![0, 0, 0, 1, -1]

abbrev Corner := Fin 4 → Bool

private def atCorner (b : Corner) : Fin 4 → ℤ := fun i => if b i then 1 else 0

private def residues (s : Corner) : ℤ :=
  (if s 0 then 1 else -1) + 2 * (if s 1 then 1 else -1)
    + 2 * (if s 2 then 1 else -1) + 2 * (if s 3 then 1 else -1)

def rowPattern : Fin 5 → Corner :=
  ![![false, false, true, true], ![false, true, false, true], ![false, true, true, false],
    ![true, false, false, false], ![true, true, true, true]]

private theorem residueClass : ∀ s : Corner, residues s % 6 = 1 ↔ ∃ j, rowPattern j = s := by
  decide

private def cornerScore (j : Fin 5) (b : Corner) : ℤ :=
  motion (atCorner b 0) (atCorner b 1) (atCorner b 2) (atCorner b 3) j + bias j

private def isolatingCorner : Fin 5 → Corner :=
  ![![false, true, false, false], ![false, false, true, false], ![false, false, false, true],
    ![false, false, true, true], ![false, false, false, false]]

private theorem cornerIsolates :
    ∀ i j : Fin 5, cornerScore j (isolatingCorner i) ≤ -1 ↔ j = i := by decide

private theorem rows_complete {κ : Type*} [Fintype κ]
    (hcard : Fintype.card κ ≤ 5) (rowCode : κ → Corner)
    (hres : ∀ j, residues (rowCode j) % 6 = 1)
    (hbad : ∀ corner, ∃ j,
      ∀ i, rowPattern i = rowCode j → cornerScore i corner ≤ -1) :
    ∃ index : κ ≃ Fin 5, ∀ j, rowPattern (index j) = rowCode j := by
  classical
  let index (j : κ) : Fin 5 := ((residueClass (rowCode j)).1 (hres j)).choose
  have hcode (j : κ) : rowPattern (index j) = rowCode j :=
    ((residueClass (rowCode j)).1 (hres j)).choose_spec
  have hs : Function.Surjective index := by
    intro i
    obtain ⟨j, hj⟩ := hbad (isolatingCorner i)
    exact ⟨j, (cornerIsolates i (index j)).mp (hj _ (hcode j))⟩
  have hge : 5 ≤ Fintype.card κ := by
    simpa using Fintype.card_le_of_surjective index hs
  exact ⟨Equiv.ofBijective index
    ((Fintype.bijective_iff_surjective_and_card index).mpr ⟨hs, by simpa using le_antisymm hcard hge⟩),
    hcode⟩

private def exceptional (d : ℕ) (r : Fin 4 → Fin d) (p : Fin (2 * d)) : Prop :=
  d = 3 ∧ p.val = 1 ∧ ∃ i, (r i).val = 0 ∧ ∀ j, j ≠ i → (r j).val = 1

private def weakForbidden (d : ℤ) (r : Fin 4 → ℤ) (p : ℤ) (corner : Pattern) : List Pattern :=
  fourCoordinateSigns.filter (fun row => decide (residue row r % d = p ∧ 7 * d ≤ 6 * loss d r row corner))

private def weakFamilies (d : ℕ) (r : Fin 4 → Fin d) (p : Fin (2 * d)) : List (List Pattern) :=
  fourCoordinateSigns.map (weakForbidden (2 * d) (fun i => (r i : ℕ) + 1) p.val)

private def checkedStrict (d : ℕ) : Prop :=
  ∀ (r : Fin 4 → Fin d) (p : Fin (2 * d)),
    ¬ exceptional d r p → canCover 5 (weakFamilies d r p) = false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem checked_strict_one : checkedStrict 1 := by
  unfold checkedStrict exceptional
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem checked_strict_two : checkedStrict 2 := by
  unfold checkedStrict exceptional
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem checked_strict_three : checkedStrict 3 := by
  intro r p
  fin_cases p <;> revert r <;> unfold exceptional <;> decide +kernel

private theorem exceptions_of_no_strict_corner (d : ℕ) (hd : 0 < d) (hm : d ≤ 3)
    (r : Fin 4 → Fin d) (p : Fin (2 * d)) (rows : Finset Pattern)
    (hr : rows.card ≤ 5)
    (hmatches : ∀ row ∈ rows, residue row (fun i => (r i : ℕ) + 1) % (2 * d) = p.val)
    (h : ∀ corner : Pattern, ∃ row ∈ rows,
      7 * (2 * d) ≤ 6 * loss (2 * d) (fun i => (r i : ℕ) + 1) row corner) :
    exceptional d r p := by
  have hc : checkedStrict d := by
    interval_cases d
    · exact checked_strict_one
    · exact checked_strict_two
    · exact checked_strict_three
  by_contra hn
  have hc' := canCover_of_cover 5 (weakFamilies d r p) rows hr (by
    intro s hs
    obtain ⟨corner, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨row, hrow, hbad⟩ := h corner
    exact ⟨row, hrow, List.mem_filter.mpr ⟨mem_patterns _, decide_eq_true
      ⟨hmatches row hrow, hbad⟩⟩⟩)
  rw [hc r p hn] at hc'
  contradiction

def distinguishedResidue (i : Fin 4) : ℤ := if i = 0 then 1 else 2

private theorem residue_readout (s : Pattern) :
    residue s distinguishedResidue = residues s := by
  rw [residue, Fin.sum_univ_four]
  simp [distinguishedResidue, residues, sign]

private theorem corner_readout :
    ∀ (j : Fin 5) (v : Pattern),
      7 ≤ loss 6 distinguishedResidue (rowPattern j) v ↔ cornerScore j v ≤ -1 := by
  decide

/-- Failure at the strict integer threshold determines the oriented nearest-corner pattern. -/
theorem necessary_fraction_pattern {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l u : ι → ℤ) (a : κ → ι → ℤ) (c : κ → ℤ)
    (ha : ∀ j i, a j i = 1 ∨ a j i = -1) (hκ : Fintype.card κ ≤ 5)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i)
      (fun j i => a j i) (fun j => c j)).extremePoints ℝ)
    (d : ℕ) (hd : 0 < d) (hd3 : d ≤ 3) (numer : Option ι → ℤ)
    (hnum : ∀ i, (2 * (d : ℝ)) * x i = (numer i : ℝ))
    (hbad : ∀ y : ι → ℤ, (∀ i, l i ≤ y i ∧ y i ≤ u i) →
      ∃ j, (c j : ℝ) + ∑ i, (a j i : ℝ) * (y i : ℝ) ≤ x none - 7 / 6) :
    let I := {i : ι // (⌊x (some i)⌋ : ℝ) < x (some i)}
    let dist (i : I) := min (Int.fract (x (some i.val))) (1 - Int.fract (x (some i.val)))
    ∃ (coords : Fin 4 ≃ I) (rows : κ ≃ Fin 5),
        (∀ i, dist (coords i) = (distinguishedResidue i : ℝ) / 6) ∧
        ∀ j i, (if 1 / 2 ≤ Int.fract (x (some (coords i).val)) then
          -a j (coords i).val else a j (coords i).val) =
          sign (rowPattern (rows j)) i := by
  classical
  let f (i : ι) : ℤ := ⌊x (some i)⌋
  let p (i : ι) : Prop := (f i : ℝ) < x (some i)
  let I := {i : ι // p i}
  let z (i : ι) : ℝ := x (some i) - f i
  have hf (i : ι) : (f i : ℝ) ≤ x (some i) := Int.floor_le _
  have hz (i : ι) : 0 ≤ z i ∧ z i < 1 := by
    have h := Int.lt_floor_add_one (x (some i))
    change 0 ≤ x (some i) - (f i : ℝ) ∧ x (some i) - (f i : ℝ) < 1
    exact ⟨sub_nonneg.mpr (hf i), sub_lt_iff_lt_add'.mpr h⟩
  have hz0 (i : ι) (h : ¬ p i) : z i = 0 := by
    exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt h) (hf i))
  have hbox := (mem_extremePoints_iff_left.mp hx).1
  have hbounds (i : ι) : (l i : ℝ) ≤ x (some i) ∧ x (some i) ≤ (u i : ℝ) := hbox.1 i
  have hlo (i : ι) : l i ≤ f i := Int.le_floor.mpr (hbounds i).1
  have hhi (i : ι) : f i ≤ u i := by exact_mod_cast (hf i).trans (hbounds i).2
  have hhif (i : I) : f i.val + 1 ≤ u i.val := by
    have h : (f i.val : ℝ) < u i.val := i.property.trans_le (hbounds i.val).2
    have h' : f i.val < u i.val := by exact_mod_cast h
    omega
  have hcap : Fintype.card I ≤ Fintype.card (interiorAxes (fun i => (l i : ℝ))
      (fun i => (u i : ℝ)) x) := by
    have hopen (i : I) : (l i.val : ℝ) < x (some i.val) ∧
        x (some i.val) < (u i.val : ℝ) := by
      have h₁ : (l i.val : ℝ) ≤ f i.val := by exact_mod_cast hlo i.val
      have h₂ : (f i.val : ℝ) + 1 ≤ (u i.val : ℝ) := by exact_mod_cast hhif i
      have h₃ : x (some i.val) < (f i.val : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨h₁.trans_lt i.property, h₃.trans_le h₂⟩
    apply Fintype.card_le_of_injective
      (fun i : I => (⟨i.val, hopen i⟩ :
        interiorAxes (fun i => (l i : ℝ)) (fun i => (u i : ℝ)) x))
    intro i k he
    exact Subtype.ext (congrArg
      (fun t : interiorAxes (fun i => (l i : ℝ)) (fun i => (u i : ℝ)) x => t.val) he)
  have hdim : Fintype.card I ≤ 4 := by
    have hv := vertex_interior_card (fun i => (l i : ℝ)) (fun i => (u i : ℝ))
      (fun j i => (a j i : ℝ)) (fun j => (c j : ℝ)) x hx
    omega
  let corner (v : I → Bool) (i : ι) : ℤ :=
    f i + if h : p i then (if v ⟨i, h⟩ then 1 else 0) else 0
  let bit (b : Bool) : ℝ := if b then 1 else 0
  have hc (v : I → Bool) (i : I) : (corner v i.val : ℝ) = f i.val + bit (v i) := by
    cases h : v i <;> simp [corner, bit, i.property, h]
  have hc0 (v : I → Bool) (i : ι) (h : ¬ p i) : corner v i = f i := by simp [corner, h]
  have hlegal (v : I → Bool) (i : ι) : l i ≤ corner v i ∧ corner v i ≤ u i := by
    by_cases h : p i
    · have hu : f i + 1 ≤ u i := hhif ⟨i, h⟩
      simp only [corner, dite_eq_left h]
      have hl := hlo i
      cases v ⟨i, h⟩ <;> simp <;> omega
    · rw [hc0 v i h]
      exact ⟨hlo i, hhi i⟩
  let dist (i : I) : ℝ := min (z i.val) (1 - z i.val)
  let near (i : I) : Bool := decide (1 / 2 ≤ z i.val)
  let opp (j : κ) (i : I) : Bool := decide (a j i.val = -1)
  let weight (j : κ) (v : I → Bool) (i : I) : ℝ :=
    (a j i.val : ℝ) * (z i.val - bit (v i))
  have hnear (i : I) : |z i.val - bit (near i)| = dist i := by
    have hh := hz i.val
    by_cases h : 1 / 2 ≤ z i.val
    · rw [show near i = true from decide_eq_true h]
      simp only [bit, ite_true, dist]
      rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
      ring
    · rw [show near i = false from decide_eq_false h]
      simp only [bit, Bool.false_eq_true, ite_false, sub_zero, dist]
      rw [abs_of_nonneg hh.1, min_eq_left (by linarith)]
  have hhalf (i : I) : dist i ≤ 1 / 2 := by
    dsimp [dist]
    by_cases h : 1 / 2 ≤ z i.val
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have hnearRow (j : κ) (i : I) : weight j near i ≤ dist i := by
    rw [← hnear]
    rcases ha j i.val with h | h
    · simpa [weight, h] using le_abs_self (z i.val - bit (near i))
    · simpa [weight, h] using neg_le_abs (z i.val - bit (near i))
  have hcornerRow (j : κ) (v : I → Bool) (i : I) : weight j v i ≤ 1 - dist i := by
    have h₁ := min_le_left (z i.val) (1 - z i.val)
    have h₂ := min_le_right (z i.val) (1 - z i.val)
    have h₃ := hz i.val
    rcases ha j i.val with h | h <;> cases hv : v i <;>
      simp [weight, bit, h, hv, dist] <;> linarith
  have hdiff (j : κ) (v : I → Bool) (i : I) :
      weight j (opp j) i - weight j v i = if v i = opp j i then 0 else 1 := by
    rcases ha j i.val with h | h <;> cases hv : v i <;>
      simp [weight, opp, bit, h, hv]
  let realScore (j : κ) : ℝ := c j + ∑ i, (a j i : ℝ) * x (some i)
  let gridScore (j : κ) (v : I → Bool) : ℤ := c j + ∑ i, a j i * corner v i
  have hs (j : κ) : x none ≤ realScore j := hbox.2 j
  have hloss (j : κ) (v : I → Bool) : realScore j - gridScore j v = ∑ i : I, weight j v i := by
    dsimp [realScore, gridScore]
    push_cast
    rw [show (c j : ℝ) + (∑ i, (a j i : ℝ) * x (some i)) -
      (c j + ∑ i, (a j i : ℝ) * (corner v i : ℝ)) =
      (∑ i, ((a j i : ℝ) * x (some i) - (a j i : ℝ) * (corner v i : ℝ))) by
        rw [sum_sub_distrib]
        ring]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have hzero : (∑ i : {i // ¬ p i},
        ((a j i.val : ℝ) * x (some i.val) - (a j i.val : ℝ) * (corner v i.val : ℝ))) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [hc0 v i.val i.property]
      have heq : x (some i.val) = (f i.val : ℝ) := sub_eq_zero.mp (hz0 i.val i.property)
      rw [heq, sub_self]
    rw [hzero, add_zero]
    apply sum_congr rfl
    intro i _
    rw [hc]
    dsimp [weight, z]
    ring
  let D : ℝ := ∑ i : I, dist i
  by_cases hdNear : D ≤ 1
  · obtain ⟨j, hj⟩ := hbad (corner near) (hlegal near)
    have hb : (∑ i : I, weight j near i) ≤ D := sum_le_sum fun i _ => hnearRow j i
    have hj' : (gridScore j near : ℝ) ≤ x none - 7 / 6 := by simpa [gridScore] using hj
    exfalso
    linarith only [hs j, hloss j near, hb, hdNear, hj']
  have hDhigh : D ≤ (Fintype.card I : ℝ) / 2 := by
    calc
      D ≤ ∑ _ : I, (1 / 2 : ℝ) := sum_le_sum fun i _ => hhalf i
      _ = _ := by simp [div_eq_mul_inv]
  have hdmin : 3 ≤ Fintype.card I := by
    by_contra! hb
    have hb' : (Fintype.card I : ℝ) ≤ 2 := by
      exact_mod_cast (show Fintype.card I ≤ 2 by omega)
    linarith
  by_cases hfour : Fintype.card I = 4
  · let eq := Fintype.equivFinOfCardEq hfour
    let J := {j : κ // x none = realScore j}
    have hJ : Fintype.card J = Fintype.card κ := by
      have ht := tight_rows_outnumber_interior
        (fun i => (l i : ℝ)) (fun i => (u i : ℝ))
        (fun j i => (a j i : ℝ)) (fun j => (c j : ℝ)) x hx
      change Fintype.card (interiorAxes (fun i => (l i : ℝ)) (fun i => (u i : ℝ)) x) + 1 ≤
        Fintype.card J at ht
      have hle : Fintype.card J ≤ Fintype.card κ :=
        Fintype.card_le_of_injective (fun j : J => j.val) Subtype.val_injective
      omega
    have hall (j : κ) : x none = realScore j := by
      have hs' : Function.Surjective (fun j : J => j.val) :=
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hJ⟩).2
      obtain ⟨s, rfl⟩ := hs' j
      exact s.property
    let m : ℤ := 2 * (d : ℤ)
    have hm : 0 < m := by dsimp [m]; omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hmReal : (m : ℝ) = 2 * (d : ℝ) := by simp [m]
    have hmNat : m = ((2 * d : ℕ) : ℤ) := by simp [m]
    let raw (i : I) : ℤ := numer (some i.val) - m * f i.val
    let num (i : I) : ℤ := if near i then m - raw i else raw i
    have hraw (i : I) : (m : ℝ) * z i.val = raw i := by
      dsimp [m, z, raw]
      push_cast
      linear_combination hnum (some i.val)
    have hdist (i : I) : (m : ℝ) * dist i = (num i : ℝ) := by
      have h := hnear i
      have hz' := hz i.val
      cases hnear' : near i
      · rw [hnear'] at h
        simp only [bit, Bool.false_eq_true, ite_false, sub_zero] at h
        rw [← h, abs_of_nonneg hz'.1, hraw]
        simp [num, hnear']
      · rw [hnear'] at h
        simp only [bit, ite_true] at h
        rw [← h, abs_of_nonpos (by linarith only [hz'.2])]
        simp only [num, hnear', ite_true, Int.cast_sub]
        linarith only [hraw i]
    have hn (i : I) : 1 ≤ num i ∧ num i ≤ d := by
      have hzi : 0 < z i.val := sub_pos.mpr i.property
      have hp : 0 < dist i := lt_min (by exact hzi) (by linarith only [(hz i.val).2])
      have hnR : (0 : ℝ) < num i := by
        rw [← hdist]
        exact mul_pos hmR hp
      have hnR' : (num i : ℝ) ≤ d := by
        rw [← hdist]
        have h := mul_le_mul_of_nonneg_left (hhalf i) hmR.le
        rw [hmReal] at h ⊢
        linarith only [h]
      exact ⟨by exact_mod_cast (show (0 : ℝ) + 1 ≤ (num i : ℝ) from by
                    have hp' : (0 : ℤ) < num i := by exact_mod_cast hnR
                    exact_mod_cast (show 1 ≤ num i by omega)), by exact_mod_cast hnR'⟩
    let r (i : Fin 4) : Fin d := ⟨(num (eq.symm i) - 1).toNat, by have h := hn (eq.symm i); omega⟩
    have hr (i : I) : ((r (eq i)).val : ℤ) + 1 = num i := by
      dsimp [r]
      rw [Equiv.symm_apply_apply]
      have h := hn i
      omega
    let p : Fin (2 * d) := ⟨(numer none % m).toNat, by
      have hlo' := Int.emod_nonneg (numer none) (ne_of_gt hm)
      have hhi' : ((numer none % m).toNat : ℤ) < ((2 * d : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hlo', ← hmNat]
        exact Int.emod_lt_of_pos _ hm
      exact_mod_cast hhi'⟩
    have hp : (p.val : ℤ) = numer none % m := by
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm))
    let pat (j : κ) (k : Fin 4) : Bool :=
      if near (eq.symm k) then decide (a j (eq.symm k).val = -1)
      else decide (a j (eq.symm k).val = 1)
    let toCorner (w : Pattern) (i : I) : Bool :=
      if near i then !(w (eq i)) else w (eq i)
    have hweight (j : κ) (w : Pattern) (i : I) :
        weight j (toCorner w) i =
          (sign (pat j) (eq i) : ℝ) * (dist i - bit (w (eq i))) := by
      have hnear_iff : near i = true ↔ 1 / 2 ≤ z i.val := by simp only [near, decide_eq_true_eq]
      cases hh : near i
      · have hh' : z i.val ≤ 1 / 2 := by
          by_contra! h
          have hflip := hnear_iff.mpr h.le
          simp [hh] at hflip
        have hdist' : dist i = z i.val := min_eq_left (by linarith)
        rcases ha j i.val with h | h <;>
          simp [weight, toCorner, sign, pat, hh, h, hdist']
      · have hh' : 1 / 2 ≤ z i.val := hnear_iff.mp hh
        have hdist' : dist i = 1 - z i.val := min_eq_right (by linarith)
        rcases ha j i.val with h | h <;> cases hw : w (eq i) <;>
          simp [weight, toCorner, sign, pat, hh, h, hdist', bit, hw]
    have hnearCorner : toCorner (fun _ => false) = near := by
      funext i
      cases h : near i <;> simp [toCorner, h]
    have hloss_scaled (j : κ) (w : Pattern) :
        (m : ℝ) * (∑ i : I, weight j (toCorner w) i) =
          (loss m (fun i => (r i : ℕ) + 1) (pat j) w : ℝ) := by
      rw [mul_sum, loss, Int.cast_sum, ← Equiv.sum_comp eq]
      apply sum_congr rfl
      intro i _
      rw [hweight]
      have hq (i : I) : (m : ℝ) * (dist i - bit (w (eq i))) =
          (↑(((r (eq i)).val : ℤ) + 1 - (if w (eq i) then m else 0)) : ℝ) := by
        rw [hr]
        cases w (eq i) <;> simp [bit, mul_sub, hdist]
      rw [mul_left_comm, hq, Int.cast_mul]
    have hres (j : κ) :
        residue (pat j) (fun i => (r i : ℕ) + 1) % m = p.val := by
      have hval := hloss_scaled j (fun _ => false)
      simp only [hnearCorner, loss, Bool.false_eq_true, ite_false, sub_zero] at hval
      change (m : ℝ) * (∑ i : I, weight j near i) =
        (residue (pat j) (fun i => (r i : ℕ) + 1) : ℝ) at hval
      have hmain : (numer none : ℝ) - (m : ℝ) * (gridScore j near : ℝ) =
          (residue (pat j) (fun i => (r i : ℕ) + 1) : ℝ) := by
        have hn' : (m : ℝ) * x none = (numer none : ℝ) := by
          rw [hmReal]
          exact hnum none
        rw [← hval, ← hn', ← mul_sub, hall j, hloss]
      have hmain' : numer none - m * gridScore j near =
          residue (pat j) (fun i => (r i : ℕ) + 1) := by exact_mod_cast hmain
      rw [← hmain', Int.sub_mul_emod_self_left, hp]
    let rows := (Finset.univ : Finset κ).image pat
    have hrowcard : rows.card ≤ 5 := by
      refine Finset.card_image_le.trans ?_
      rwa [Finset.card_univ]
    have hcover (w : Pattern) :
        ∃ row ∈ rows, 7 * (2 * d) ≤
          6 * loss (2 * d) (fun i => (r i : ℕ) + 1) row w := by
      obtain ⟨j, hj⟩ := hbad (corner (toCorner w)) (hlegal _)
      have hj' : (gridScore j (toCorner w) : ℝ) ≤ x none - 7 / 6 := by
        simpa [gridScore] using hj
      refine ⟨pat j, mem_image_of_mem pat (mem_univ j), ?_⟩
      have ht : (7 : ℝ) ≤ 6 * ∑ i : I, weight j (toCorner w) i := by
        linarith only [hj', hs j, hloss j (toCorner w)]
      have htr := (mul_le_mul_iff_of_pos_left hmR).mpr ht
      have hl : (7 : ℝ) * (m : ℝ) ≤
          6 * (loss m (fun i => (r i : ℕ) + 1) (pat j) w : ℝ) := by
        rw [← hloss_scaled]
        convert htr using 1 <;> ring
      exact_mod_cast hl
    have hrow (row : Pattern) (hr' : row ∈ rows) :
        residue row (fun i => (r i : ℕ) + 1) % (2 * d) = p.val := by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hr'
      exact hres j
    obtain ⟨hd3', hp1, i, hi, hr'⟩ := exceptions_of_no_strict_corner
      d hd hd3 r p rows hrowcard hrow hcover
    have hnum_eq (j : Fin 4) : ((r j).val : ℤ) + 1 = num (eq.symm j) := by
      simpa using hr (eq.symm j)
    have hmSix : (m : ℝ) = 6 := by rw [hmReal, hd3']; norm_num
    let sigma : Fin 4 ≃ Fin 4 := Equiv.swap 0 i
    let coords : Fin 4 ≃ I := sigma.trans eq.symm
    have hsig0 : sigma 0 = i := Equiv.swap_apply_left _ _
    have hpart (j : Fin 4) : ((r (sigma j)).val : ℤ) + 1 =
        distinguishedResidue j := by
      by_cases he : j = 0
      · subst j
        simp [distinguishedResidue, hsig0, hi]
      · have hh : sigma j ≠ i := fun hj => he (sigma.injective (hj.trans hsig0.symm))
        simp [distinguishedResidue, he, hr' (sigma j) hh]
    let code (j : κ) : Pattern := pat j ∘ sigma
    have hcodeRes (j : κ) : residues (code j) % 6 = 1 := by
      have h := hres j
      have hp1Z : (p.val : ℤ) = 1 := by exact_mod_cast hp1
      rw [show m = 6 by simp [m, hd3'], hp1Z] at h
      rw [← residue_readout]
      unfold residue at *
      rw [← Equiv.sum_comp sigma] at h
      simpa only [code, sign, Function.comp_apply, hpart] using h
    have hcodeBad (cornerCode : Pattern) : ∃ j : κ,
        ∀ k, rowPattern k = code j →
          cornerScore k cornerCode ≤ -1 := by
      obtain ⟨row, hmem, hbound⟩ := hcover (cornerCode ∘ sigma.symm)
      obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
      refine ⟨j, fun k he => (corner_readout k cornerCode).mp ?_⟩
      have hbound' : 7 ≤ loss 6
          (fun i => (r i : ℕ) + 1) (pat j) (cornerCode ∘ sigma.symm) := by
        rw [show (2 * (d : ℤ)) = 6 by simp [hd3']] at hbound
        omega
      unfold loss at hbound' ⊢
      rw [← Equiv.sum_comp sigma] at hbound'
      rw [he]
      simpa only [code, sign, Function.comp_apply, Equiv.symm_apply_apply, hpart] using hbound'
    obtain ⟨rowIndex, hrowIndex⟩ := rows_complete hκ code hcodeRes hcodeBad
    refine ⟨coords, rowIndex, ?_, ?_⟩
    · intro j
      change dist (coords j) = (distinguishedResidue j : ℝ) / 6
      have hnum' : num (coords j) = distinguishedResidue j :=
        (hnum_eq (sigma j)).symm.trans (hpart j)
      have hh := hdist (coords j)
      rw [hmSix, hnum'] at hh
      linarith
    · intro j k
      rw [hrowIndex j]
      have hfrac : Int.fract (x (some (coords k).val)) = z (coords k).val := rfl
      rw [hfrac]
      change (if 1 / 2 ≤ z (coords k).val then -a j (coords k).val else a j (coords k).val) =
        sign (pat j) (sigma k)
      change _ = (if (if near (coords k) then decide (a j (coords k).val = -1)
        else decide (a j (coords k).val = 1)) then 1 else -1)
      by_cases hn : 1 / 2 ≤ z (coords k).val
      · have htrue : near (coords k) = true := decide_eq_true hn
        simp only [ite_eq_left hn, htrue, ite_true]
        rcases ha j (coords k).val with h | h <;> simp [h]
      · have hfalse : near (coords k) = false := decide_eq_false hn
        simp only [ite_eq_right hn, hfalse, Bool.false_eq_true, ite_false]
        rcases ha j (coords k).val with h | h <;> simp [h]

  · have hbool : 5 < Fintype.card (I → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      interval_cases h : Fintype.card I <;> decide
    have hfind : ∃ v : I → Bool, ∀ j, v ≠ opp j := by
      by_contra! h
      have hsurj : Function.Surjective opp := fun v => by
        obtain ⟨j, hj⟩ := h v
        exact ⟨j, hj.symm⟩
      have hcount := Fintype.card_le_of_surjective opp hsurj
      omega
    obtain ⟨v, hv⟩ := hfind
    obtain ⟨j, hj⟩ := hbad (corner v) (hlegal v)
    have hb (j : κ) : (∑ i : I, weight j (opp j) i) < 2 := by
      calc
        (∑ i : I, weight j (opp j) i) ≤ ∑ i : I, (1 - dist i) :=
          sum_le_sum fun i _ => hcornerRow j (opp j) i
        _ = (Fintype.card I : ℝ) - D := by simp [sum_sub_distrib, D]
        _ < 2 := by
          have hdim3 : Fintype.card I ≤ 3 := by omega
          have hn : (Fintype.card I : ℝ) ≤ 3 := by exact_mod_cast hdim3
          linarith
    have hi : ∃ i, v i ≠ opp j i := by
      by_contra! h
      exact hv j (funext h)
    obtain ⟨i, hi⟩ := hi
    have hgain : 1 ≤ (∑ k : I, weight j (opp j) k) - ∑ k : I, weight j v k := by
      rw [← sum_sub_distrib]
      calc
        1 = weight j (opp j) i - weight j v i := by simp [hdiff, hi]
        _ ≤ ∑ k : I, (weight j (opp j) k - weight j v k) :=
          single_le_sum (f := fun k => weight j (opp j) k - weight j v k)
            (fun k _ => by rw [hdiff]; split <;> norm_num) (mem_univ i)
    have hj' : (gridScore j v : ℝ) ≤ x none - 7 / 6 := by simpa [gridScore] using hj
    exfalso
    linarith only [hs j, hloss j v, hb j, hgain, hj']

/-- Four fractional coordinates exhaust the possible interior axes of a five-row vertex. -/
theorem outside_fractional_axes_at_endpoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ) (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ)
    (hrows : Fintype.card κ ≤ 5)
    (hfrac : Fintype.card {i : ι // (⌊x (some i)⌋ : ℝ) < x (some i)} = 4)
    (i : ι) (hi : ¬ (⌊x (some i)⌋ : ℝ) < x (some i)) :
    x (some i) = (l i : ℝ) ∨ x (some i) = (u i : ℝ) := by
  classical
  let I := {i : ι // (⌊x (some i)⌋ : ℝ) < x (some i)}
  let J := interiorAxes (fun i => (l i : ℝ)) (fun i => (u i : ℝ)) x
  have hbox := (mem_extremePoints_iff_left.mp hx).1
  have hstrict (k : I) : (l k.val : ℝ) < x (some k.val) ∧ x (some k.val) < (u k.val : ℝ) := by
    have hlow := Int.le_floor.mpr (hbox.1 k.val).1
    have hlowR : (l k.val : ℝ) ≤ (⌊x (some k.val)⌋ : ℝ) := by exact_mod_cast hlow
    have huR : (⌊x (some k.val)⌋ : ℝ) < (u k.val : ℝ) := k.property.trans_le (hbox.1 k.val).2
    have hu : ⌊x (some k.val)⌋ < u k.val := by exact_mod_cast huR
    have hu' : (⌊x (some k.val)⌋ : ℝ) + 1 ≤ (u k.val : ℝ) := by exact_mod_cast (show ⌊x (some k.val)⌋ + 1 ≤ u k.val from by omega)
    exact ⟨hlowR.trans_lt k.property, (Int.lt_floor_add_one _).trans_le hu'⟩
  let embed (k : I) : J := ⟨k.val, hstrict k⟩
  have he : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun k : J => k.val) h)
  have hupper := vertex_interior_card (fun i => (l i : ℝ)) (fun i => (u i : ℝ)) a c x hx
  change Fintype.card J + 1 ≤ Fintype.card κ at hupper
  have hlower := Fintype.card_le_of_injective embed he
  change Fintype.card I = 4 at hfrac
  have hsame : Fintype.card I = Fintype.card J := by omega
  have hs := ((Fintype.bijective_iff_injective_and_card embed).mpr ⟨he, hsame⟩).2
  by_contra! hh
  have hl : (l i : ℝ) < x (some i) := lt_of_le_of_ne (hbox.1 i).1 (Ne.symm hh.1)
  have hu : x (some i) < (u i : ℝ) := lt_of_le_of_ne (hbox.1 i).2 hh.2
  obtain ⟨k, hk⟩ := hs ⟨i, hl, hu⟩
  have hki : k.val = i := congrArg Subtype.val hk
  exact hi (by simpa only [← hki] using k.property)

end D5.S3.Combinatorics.Polycubes.FiveRowEqualityCorner
