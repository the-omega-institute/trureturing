/- GID: D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowSharpRounding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp loss over all radii for a rectangular cover of at most five rows is seven thirds. -/
import D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius
import Mathlib.Data.Fin.VecNotation

/-! The maximum loss of the original parity grid for five covering rows is
attained at odd radius. The finite corner check treats the integer row offsets
of the normalized box without a common-parity condition. -/

set_option autoImplicit false

open Finset

namespace D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding

private abbrev Pattern := Fin 4 → Bool

private def sign (row : Pattern) (i : Fin 4) : ℤ := if row i then 1 else -1

private def residue (row : Pattern) (r : Fin 4 → ℤ) : ℤ :=
  ∑ i, sign row i * r i

private def loss (d : ℤ) (r : Fin 4 → ℤ) (row corner : Pattern) : ℤ :=
  ∑ i, sign row i * (r i - (if corner i then d else 0))

private def patterns : List Pattern :=
  List.ofFn (fun k : Fin 16 => fun i => k.val.testBit i.val)

private theorem mem_patterns (row : Pattern) : row ∈ patterns := by
  revert row
  decide

private def forbidden (d : ℤ) (r : Fin 4 → ℤ) (p : ℤ) (corner : Pattern) : List Pattern :=
  patterns.filter (fun row => decide (residue row r % d = p ∧ 7 * d < 6 * loss d r row corner))

private def canCover : ℕ → List (List Pattern) → Bool
  | 0, pending => pending.isEmpty
  | _+1, [] => true
  | k+1, first :: rest =>
      first.any (fun row => canCover k (rest.filter fun s => row ∉ s))

private theorem canCover_of_cover (k : ℕ) (pending : List (List Pattern))
    (rows : Finset Pattern) (hk : rows.card ≤ k)
    (h : ∀ s ∈ pending, ∃ row ∈ rows, row ∈ s) : canCover k pending = true := by
  induction k generalizing pending rows with
  | zero =>
    have hz : rows = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    cases pending with
    | nil => rfl
    | cons first rest =>
      obtain ⟨row, hr, _⟩ := h first (by simp)
      simp [hz] at hr
  | succ k ih =>
    cases pending with
    | nil => rfl
    | cons first rest =>
      obtain ⟨row, hr, hf⟩ := h first (by simp)
      simp only [canCover, List.any_eq_true]
      refine ⟨row, hf, ih _ (rows.erase row) ?_ ?_⟩
      · rw [card_erase_of_mem hr]
        omega
      · intro s hs
        have hm := List.mem_filter.mp hs
        obtain ⟨t, ht, hts⟩ := h s (List.mem_cons_of_mem first hm.1)
        refine ⟨t, mem_erase.mpr ⟨?_, ht⟩, hts⟩
        intro he
        subst t
        simpa [hts] using hm.2

private def families (d : ℕ) (r : Fin 4 → Fin d) (p : Fin (2*d)) : List (List Pattern) :=
  patterns.map (forbidden (2*d) (fun i => (r i : ℕ) + 1) p.val)

private def checked (d : ℕ) : Prop :=
  ∀ (r : Fin 4 → Fin d) (p : Fin (2*d)), canCover 5 (families d r p) = false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem checked_one : checked 1 := by
  unfold checked
  decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem checked_two : checked 2 := by
  unfold checked
  decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem checked_three : checked 3 := by
  intro r p
  fin_cases p <;> revert r <;> decide +kernel

private theorem choose_corner (d : ℕ) (hd : 0 < d) (hm : d ≤ 3)
    (r : Fin 4 → Fin d) (p : Fin (2*d)) (rows : Finset Pattern)
    (hr : rows.card ≤ 5)
    (hmatches : ∀ row ∈ rows, residue row (fun i => (r i : ℕ) + 1) % (2*d) = p.val) :
    ∃ corner : Pattern, ∀ row ∈ rows,
      6 * loss (2*d) (fun i => (r i : ℕ) + 1) row corner ≤ 7 * (2*d) := by
  have hc : checked d := by
    interval_cases d
    · exact checked_one
    · exact checked_two
    · exact checked_three
  by_contra! h
  have hc' := canCover_of_cover 5 (families d r p) rows hr (by
    intro s hs
    change s ∈ patterns.map (forbidden (2*d) (fun i => (r i : ℕ) + 1) p.val) at hs
    obtain ⟨corner, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨row, hrow, hbad⟩ := h corner
    exact ⟨row, hrow, List.mem_filter.mpr ⟨mem_patterns _, decide_eq_true
      ⟨hmatches row hrow, hbad⟩⟩⟩)
  rw [hc r p] at hc'
  contradiction

open Set
open D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private theorem sharp_at_vertex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l u : ι → ℤ) (a : κ → ι → ℤ) (c : κ → ℤ)
    (ha : ∀ j i, a j i = 1 ∨ a j i = -1) (hκ : Fintype.card κ ≤ 5)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i)
      (fun j i => a j i) (fun j => c j)).extremePoints ℝ)
    (d : ℕ) (hd : 0 < d) (hd3 : d ≤ 3) (numer : Option ι → ℤ)
    (hnum : ∀ i, (2 * (d : ℝ)) * x i = (numer i : ℝ)) :
    ∃ y : ι → ℤ, (∀ i, l i ≤ y i ∧ y i ≤ u i) ∧
      ∀ j, x none - 7 / 6 ≤ (c j : ℝ) + ∑ i, (a j i : ℝ) * (y i : ℝ) := by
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
  · refine ⟨corner near, hlegal near, fun j => ?_⟩
    have hb : (∑ i : I, weight j near i) ≤ D := sum_le_sum fun i _ => hnearRow j i
    have ht : x none - 7 / 6 ≤ (gridScore j near : ℝ) := by
      linarith only [hs j, hloss j near, hb, hdNear]
    simpa [gridScore] using ht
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
  ·
    let eq := Fintype.equivFinOfCardEq hfour
    let J := {j : κ // x none = realScore j}
    have hJ : Fintype.card J = Fintype.card κ := by
      have ht := FiveRowEvenRadius.tight_rows_outnumber_interior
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
    let p : Fin (2*d) := ⟨(numer none % m).toNat, by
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
    obtain ⟨w, hw⟩ := choose_corner d hd hd3 r p rows hrowcard
      (fun row hrow => by obtain ⟨j, _, rfl⟩ := mem_image.mp hrow; exact hres j)
    refine ⟨corner (toCorner w), hlegal _, fun j => ?_⟩
    have hj := hw (pat j) (mem_image_of_mem pat (mem_univ j))
    have hjR : (6 : ℝ) *
        (loss m (fun i => (r i : ℕ) + 1) (pat j) w : ℝ) ≤
          7 * (m : ℝ) := by exact_mod_cast hj
    rw [← hloss_scaled] at hjR
    have hscale : (m : ℝ) * (6 * ∑ i : I, weight j (toCorner w) i) ≤ (m : ℝ) * 7 := by
      convert hjR using 1 <;> ring
    have hfinal := (mul_le_mul_iff_of_pos_left hmR).mp hscale
    have ht : x none - 7 / 6 ≤ (gridScore j (toCorner w) : ℝ) := by
      linarith only [hs j, hloss j (toCorner w), hfinal]
    simpa [gridScore] using ht
  ·
    have hbool : 5 < Fintype.card (I → Bool) := by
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
    refine ⟨corner v, hlegal v, fun j => ?_⟩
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
    have ht : x none - 7 / 6 ≤ (gridScore j v : ℝ) := by
      linarith only [hs j, hloss j v, hb j, hgain]
    simpa [gridScore] using ht

private theorem translated_half_vertex {ι : Type*}
    (A B : Set (Option ι → ℝ)) (offset x : Option ι → ℝ)
    (hx : x ∈ A.extremePoints ℝ)
    (hmap : ∀ y : Option ι → ℝ, (fun o => 2 * y o + offset o) ∈ A ↔ y ∈ B) :
    (fun o => (x o - offset o) / 2) ∈ B.extremePoints ℝ := by
  let f : (Option ι → ℝ) →ᵃ[ℝ] (Option ι → ℝ) := AffineMap.homothety (-offset) 2
  have hf (y : Option ι → ℝ) (o : Option ι) : f y o = 2 * y o + offset o := by
    simp only [f, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfA (y : Option ι → ℝ) : f y ∈ A ↔ y ∈ B := by
    rw [show f y = fun o => 2 * y o + offset o from funext (hf y)]
    exact hmap y
  let v (o : Option ι) := (x o - offset o) / 2
  have hv : f v = x := by
    ext o
    rw [hf]
    dsimp [v]
    ring
  have hA := mem_extremePoints_iff_left.mp hx
  apply mem_extremePoints_iff_left.mpr
  refine ⟨(hfA v).mp (hv ▸ hA.1), ?_⟩
  intro y hy z hz hseg
  have hxseg : x ∈ openSegment ℝ (f y) (f z) := by
    rw [← image_openSegment ℝ f, ← hv]
    exact ⟨v, hseg, rfl⟩
  have he := hA.2 _ ((hfA y).mpr hy) _ ((hfA z).mpr hz) hxseg
  ext o
  have h := congrFun (he.trans hv.symm) o
  rw [hf, hf] at h
  change y o = v o
  linarith

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FiveRowVertex
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FourRowParityFill
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

theorem rectangle_sharp_loss {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (hM : M.Nonempty) (hm : M.card ≤ 5) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        let P := (gridLevel (signFamily L R D) hS r : ℝ)
        0 ≤ x none - P ∧ x none - P ≤ 7 / 3 := by
  classical
  intro F hsub hgen a c lo hi K
  let _ : Nonempty M := ⟨⟨hM.choose, hM.choose_spec⟩⟩
  have hS : (signFamily L R D).Nonempty := by
    obtain ⟨s, hs, _⟩ := mem_image.mp (hsub hM.choose_spec)
    obtain ⟨q, hq, _⟩ := exists_originalSign e hs
    exact ⟨q, hq⟩
  let P := gridLevel (signFamily L R D) hS r
  have htest := rectangle_score_test L R D r e M hS hsub hgen
  obtain ⟨w, hw, hread⟩ := (htest P).mp le_rfl
  let v (o : Option (mixed M)) : ℝ := o.elim (P : ℝ) fun i => (w i.val : ℝ)
  have hv : v ∈ K := by
    constructor
    · intro i
      have hi' := hw i.val (mem_filter.mp i.property).1
      change (low M r i.val : ℝ) ≤ (w i.val : ℝ) ∧ (w i.val : ℝ) ≤ (high M r i.val : ℝ)
      exact ⟨by exact_mod_cast hi'.1, by exact_mod_cast hi'.2.1⟩
    · intro S
      have h := (hread S.val S.property).trans
        (fixed_mono M r _ S.property w fun W hW => ⟨(hw W hW).1, (hw W hW).2.1⟩)
      rw [← sum_coe_sort] at h
      change (P : ℝ) ≤ (c S : ℝ) + ∑ i, (a S i : ℝ) * (w i.val : ℝ)
      rw [add_comm]
      exact_mod_cast h
  obtain ⟨x, hx, hmax⟩ := best_score_vertex lo hi (fun j i => a j i) (fun j => c j) ⟨v,hv⟩
  have hupper : (P : ℝ) ≤ x none := hmax v hv
  refine ⟨hS, x, hx, hmax, ?_⟩
  let lower (i : mixed M) : ℤ := low M r i.val
  let width (i : mixed M) : ℤ := (axesAt M i.val).card * (r / 2)
  have hspan (i : mixed M) : high M r i.val = lower i + 2 * width i := by
    simpa [high, low, lower, width] using span (axesAt M i.val).card r
  have hsign (S : M) (i : mixed M) : a S i = 1 ∨ a S i = -1 := by
    dsimp [a, coefficient]
    split <;> simp
  let ref : M := ⟨hM.choose, hM.choose_spec⟩
  have hc (S : M) : c S = c ref := by
    dsimp [c]
    apply sum_congr rfl
    intro W hW
    by_cases h : W = M
    · simp [h, coefficient, S.property, ref.property]
    · have hz : W = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hn => (mem_sdiff.mp hW).2 (mem_filter.mpr ⟨(mem_sdiff.mp hW).1, hn, h⟩))
      simp [hz, coefficient]
  let baseline (S : M) : ℤ := c S + ∑ i, a S i * lower i
  let b := baseline ref
  let off (S : M) : ℤ := (baseline S - b) / 2
  have hdiff (S : M) : (2 : ℤ) ∣ baseline S - b := by
    dsimp [baseline, b]
    rw [hc S, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    rcases hsign S i with hs | hs <;> rcases hsign ref i with ht | ht <;> norm_num [hs, ht]
  have hoff (S : M) : baseline S = b + 2 * off S := by
    have h := Int.dvd_iff_emod_eq_zero.mp (hdiff S)
    dsimp [off]
    omega
  let T (o : Option (mixed M)) : ℝ := o.elim (b : ℝ) (fun i => (lower i : ℝ))
  let B := boundedScore (fun _ : mixed M => (0 : ℝ)) (fun i => (width i : ℝ))
    (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ))
  let y (o : Option (mixed M)) := (x o - T o) / 2
  have hrow (z : Option (mixed M) → ℝ) (S : M) :
      (c S : ℝ) + ∑ i, (a S i : ℝ) * (2 * z (some i) + (lower i : ℝ)) =
        (b : ℝ) + 2 * ((off S : ℝ) + ∑ i, (a S i : ℝ) * z (some i)) := by
    have hSum : (∑ i, (a S i : ℝ) * (2 * z (some i) + (lower i : ℝ))) =
        2 * (∑ i, (a S i : ℝ) * z (some i)) + ∑ i, (a S i : ℝ) * (lower i : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    have hbase : (c S : ℝ) + ∑ i, (a S i : ℝ) * (lower i : ℝ) =
        (b : ℝ) + 2 * (off S : ℝ) := by exact_mod_cast hoff S
    rw [hSum]
    linarith only [hbase]
  have hmap (z : Option (mixed M) → ℝ) :
      (fun o => 2 * z o + T o) ∈ K ↔ z ∈ B := by
    have hbound (i : mixed M) : hi i = (lower i : ℝ) + 2 * (width i : ℝ) := by
      change (high M r i.val : ℝ) = _
      exact_mod_cast hspan i
    change ((∀ i : mixed M, (lower i : ℝ) ≤ 2 * z (some i) + (lower i : ℝ) ∧
        2 * z (some i) + (lower i : ℝ) ≤ hi i) ∧
      ∀ j : M, 2 * z none + (b : ℝ) ≤
        (c j : ℝ) + ∑ i, (a j i : ℝ) * (2 * z (some i) + (lower i : ℝ))) ↔
      ((∀ i : mixed M, 0 ≤ z (some i) ∧ z (some i) ≤ (width i : ℝ)) ∧
        ∀ j : M, z none ≤ (off j : ℝ) + ∑ i, (a j i : ℝ) * z (some i))
    simp only [hbound, hrow]
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨fun i => ⟨by linarith only [(hp i).1], by linarith only [(hp i).2]⟩,
        fun j => by linarith only [hq j]⟩
    · rintro ⟨hp, hq⟩
      exact ⟨fun i => ⟨by linarith only [(hp i).1], by linarith only [(hp i).2]⟩,
        fun j => by linarith only [hq j]⟩
  have hy : y ∈ B.extremePoints ℝ := translated_half_vertex K B T x hx hmap
  have hκ : Fintype.card M ≤ 5 := (Fintype.card_coe M).trans_le hm
  have hy' : y ∈ (boundedScore (fun _ => ((0 : ℤ) : ℝ)) (fun i => (width i : ℝ))
      (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ))).extremePoints ℝ := by
    simpa only [Int.cast_zero] using hy
  obtain ⟨m, hpos, h3, numer, hnum⟩ := common_denominator_vertex lower
    (fun i => high M r i.val) a c hsign (by intro j j'; rw [hc j, hc j', sub_self]; rfl)
    hκ x hx
  let nT (o : Option (mixed M)) : ℤ := o.elim b lower
  have hT (o : Option (mixed M)) : T o = (nT o : ℝ) := by cases o <;> rfl
  let nz (o : Option (mixed M)) : ℤ := numer o - m * nT o
  have hnz (o : Option (mixed M)) : (2 * (m : ℝ)) * y o = (nz o : ℝ) := by
    dsimp [y, nz]
    push_cast
    rw [hT]
    linear_combination hnum o
  obtain ⟨z, hz, hrows⟩ := sharp_at_vertex (fun _ => 0) width a off hsign hκ y hy'
    m hpos h3 nz hnz
  let thresh := ⌈y none - 7 / 6⌉
  have hthreshold (j : M) : thresh ≤ off j + ∑ i, a j i * z i := by
    apply Int.ceil_le.mpr
    push_cast
    exact hrows j
  let zw (i : mixed M) : ℤ := 2 * z i + lower i
  have hlegal (i : mixed M) : parityOK (low M r i.val) (high M r i.val) (zw i) := by
    rw [parityOK, hspan]
    have h := hz i
    change (lower i ≤ 2 * z i + lower i) ∧
      (2 * z i + lower i ≤ lower i + 2 * width i) ∧
      (2 * z i + lower i - lower i) % 2 = 0
    omega
  obtain ⟨w', hw', hread'⟩ := extend_mixed M r zw hlegal
  have hwitness : b + 2 * thresh ≤ P := (htest (b + 2 * thresh)).mpr
    ⟨w', hw', fun S hS' => by
      rw [hread']
      let j : M := ⟨S, hS'⟩
      have hh := hrow (fun o => (o.elim 0 z : ℤ)) j
      have heq : c j + ∑ i, a j i * zw i = b + 2 * (off j + ∑ i, a j i * z i) := by
        simp only [Option.elim_some] at hh
        exact_mod_cast hh
      have h := hthreshold j
      change b + 2 * thresh ≤ (∑ i, a j i * zw i) + c j
      rw [add_comm (∑ i, a j i * zw i) (c j), heq]
      omega⟩
  have hyx : x none = (b : ℝ) + 2 * y none := by dsimp [y, T]; ring
  have hwR : (b : ℝ) + 2 * (thresh : ℝ) ≤ (P : ℝ) := by exact_mod_cast hwitness
  have ht : y none - 7 / 6 ≤ (thresh : ℝ) := Int.le_ceil _
  exact ⟨by linarith only [hupper], by linarith only [hyx, ht, hwR]⟩

open Finset Set
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

/-- Left margins of the rectangle attaining the five-row loss bound. -/
def exampleLeftMargins : Fin 5 → ℕ := fun _ => 1
/-- Right margins of the rectangle attaining the five-row loss bound. -/
def exampleRightMargins : Fin 5 → ℕ := ![2, 2, 2, 3, 4]
/-- Its five axes have bilateral margins in the natural order. -/
def exampleAxes : Fin 5 ≃ Axis exampleLeftMargins exampleRightMargins where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def A : Finset (Fin 5) := {0, 1, 2, 3}
private def B₀ : Finset (Fin 5) := {1, 2, 4}
private def B₁ : Finset (Fin 5) := {0, 2, 4}
private def B₂ : Finset (Fin 5) := {0, 1, 4}
private def C : Finset (Fin 5) := {3, 4}
/-- The five minimal feasible positive sets of the attaining rectangle. -/
def exampleCover : Finset (Finset (Fin 5)) := {A, B₀, B₁, B₂, C}
private def F : Finset (Finset (Fin 5)) :=
  (thresholdSigns (marginGap exampleLeftMargins exampleRightMargins ∘ exampleAxes) (2 * (10 : ℤ) - baseCapacity exampleLeftMargins exampleRightMargins)).image posSet

private theorem hsub : exampleCover ⊆ F := by decide
private theorem hgen : ∀ S ∈ F, ∃ U ∈ exampleCover, U ⊆ S := by decide

private theorem no_grid_above_one {a b c d e : ℤ}
    (ha : parityOK 1 5 a) (hb : parityOK 1 5 b) (hc : parityOK 1 5 c)
    (hd : parityOK 1 5 d) (he : parityOK 1 5 e)
    (hA : 2 ≤ a + b + c + d - e)
    (hB₀ : 2 ≤ -a + b + c - d + e) (hB₁ : 2 ≤ a - b + c - d + e)
    (hB₂ : 2 ≤ a + b - c - d + e) (hC : 2 ≤ -a - b - c + d + e) : False := by
  simp only [parityOK] at ha hb hc hd he
  have ha' : 3 ≤ a + b + c + d - e := by omega
  have hb₀' : 3 ≤ -a + b + c - d + e := by omega
  have hb₁' : 3 ≤ a - b + c - d + e := by omega
  have hb₂' : 3 ≤ a + b - c - d + e := by omega
  have hc' : 3 ≤ -a - b - c + d + e := by omega
  have hd' : d = 3 := by omega
  have hs : a + b + c = e := by omega
  have he' : e = 5 := by omega
  omega

private theorem read_axes (w : Finset (Finset (Fin 5)) → ℤ) (S : Finset (Fin 5)) (hS : S ∈ exampleCover) :
    (∑ W ∈ groups exampleCover, coefficient S W * w W) =
      ∑ i : Fin 5, (if i ∈ S then (1 : ℤ) else -1) * w (mask exampleCover i) := by
  have hm : Function.Injective (mask exampleCover) := by decide
  rw [groups, Finset.sum_image (fun i _ j _ h => hm h)]
  apply Finset.sum_congr rfl
  intro i _
  simp [coefficient, mask, hS]

private theorem rectangle_grid_is_one : ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
    gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 = 1 := by
  have hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty := by
    obtain ⟨s, hs, _⟩ := mem_image.mp (hsub (show A ∈ exampleCover by decide))
    obtain ⟨q, hq, _⟩ := exists_originalSign exampleAxes hs
    exact ⟨q, hq⟩
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · by_contra! h
    have h2 : 2 ≤ gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 := by omega
    obtain ⟨w, hlegal, hs⟩ := (rectangle_score_test exampleLeftMargins exampleRightMargins 10 5 exampleAxes exampleCover hS hsub hgen 2).mp h2
    let y (i : Fin 5) := w (mask exampleCover i)
    have hp (i : Fin 5) : parityOK 1 5 (y i) := by
      have hp' : ∀ i : Fin 5, mask exampleCover i ∈ groups exampleCover ∧
          low exampleCover 5 (mask exampleCover i) = 1 ∧ high exampleCover 5 (mask exampleCover i) = 5 := by decide
      have h := hlegal _ (hp' i).1
      rw [(hp' i).2.1, (hp' i).2.2] at h
      exact h
    have hs' (S : Finset (Fin 5)) (hS : S ∈ exampleCover) :
        2 ≤ ∑ i : Fin 5, (if i ∈ S then (1 : ℤ) else -1) * y i := by
      rw [← read_axes w S hS]
      exact hs S hS
    refine no_grid_above_one (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) ?_ ?_ ?_ ?_ ?_
    · have h := hs' A (by decide)
      norm_num [A, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' B₀ (by decide)
      norm_num [B₀, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' B₁ (by decide)
      norm_num [B₁, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' B₂ (by decide)
      norm_num [B₂, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' C (by decide)
      norm_num [C, Fin.sum_univ_succ] at h
      linarith
  · apply (rectangle_score_test exampleLeftMargins exampleRightMargins 10 5 exampleAxes exampleCover hS hsub hgen 1).mpr
    let w (W : Finset (Finset (Fin 5))) : ℤ :=
      if W = mask exampleCover 0 ∨ W = mask exampleCover 1 ∨ W = mask exampleCover 2 then 3 else 5
    have hl : ∀ i : Fin 5, parityOK (low exampleCover 5 (mask exampleCover i)) (high exampleCover 5 (mask exampleCover i))
        (w (mask exampleCover i)) := by
      simp only [parityOK]
      decide
    have hr : ∀ S : exampleCover, (1 : ℤ) ≤ ∑ W ∈ groups exampleCover, coefficient S.val W * w W := by
      decide
    refine ⟨w, ?_, fun S hS => hr ⟨S, hS⟩⟩
    intro W hW
    obtain ⟨i, _, rfl⟩ := mem_image.mp hW
    exact hl i

private def pointNumer (o : Option (mixed exampleCover)) : ℤ :=
  o.elim 10 (fun W => if W.val = mask exampleCover 4 then 15
    else if W.val = mask exampleCover 3 then 10 else 5)

theorem rectangle_loss_attained :
    let lo (W : mixed exampleCover) : ℝ := low exampleCover 5 W.val
    let hi (W : mixed exampleCover) : ℝ := high exampleCover 5 W.val
    let a (S : exampleCover) (W : mixed exampleCover) : ℤ := coefficient S.val W.val
    let c (S : exampleCover) : ℤ := ∑ W ∈ groups exampleCover \ mixed exampleCover, coefficient S.val W * fixedValue exampleCover 5 W
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 : ℝ) = 1 ∧ x none = 10 / 3 := by
  intro lo hi a c K
  have hM : exampleCover.Nonempty := by decide
  have hcard : exampleCover.card ≤ 5 := by decide
  obtain ⟨hS, x, hx, hmax, _, hu⟩ :=
    rectangle_sharp_loss exampleLeftMargins exampleRightMargins 10 5 exampleAxes exampleCover hM hcard hsub hgen
  obtain ⟨_, hp⟩ := rectangle_grid_is_one
  have hp' : gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 = 1 := hp
  have hbox : ∀ W : mixed exampleCover, 3 * low exampleCover 5 W.val ≤ pointNumer (some W) ∧
      pointNumer (some W) ≤ 3 * high exampleCover 5 W.val := by decide
  have hrows : ∀ S : exampleCover, pointNumer none ≤ 3 * c S + ∑ W, a S W * pointNumer (some W) := by
    dsimp [a, c]
    decide
  have hw : (fun o => (pointNumer o : ℝ) / 3) ∈ K := by
    constructor
    · intro W
      have h₁ : (3 : ℝ) * (low exampleCover 5 W.val : ℝ) ≤ (pointNumer (some W) : ℝ) := by
        exact_mod_cast (hbox W).1
      have h₂ : (pointNumer (some W) : ℝ) ≤ (3 : ℝ) * (high exampleCover 5 W.val : ℝ) := by
        exact_mod_cast (hbox W).2
      change (low exampleCover 5 W.val : ℝ) ≤ (pointNumer (some W) : ℝ) / 3 ∧
        (pointNumer (some W) : ℝ) / 3 ≤ (high exampleCover 5 W.val : ℝ)
      exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
    · intro S
      have h : (pointNumer none : ℝ) ≤ 3 * (c S : ℝ) +
          ∑ W, (a S W : ℝ) * (pointNumer (some W) : ℝ) := by exact_mod_cast hrows S
      change (pointNumer none : ℝ) / 3 ≤ (c S : ℝ) +
        ∑ W, (a S W : ℝ) * ((pointNumer (some W) : ℝ) / 3)
      have hs : (∑ W, (a S W : ℝ) * ((pointNumer (some W) : ℝ) / 3)) =
          (∑ W, (a S W : ℝ) * (pointNumer (some W) : ℝ)) / 3 := by
        simp only [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
      rw [hs]
      linarith only [h]
  have hlo : (10 / 3 : ℝ) ≤ x none := by
    simpa [pointNumer] using hmax _ hw
  have hup : x none ≤ (10 / 3 : ℝ) := by
    rw [hp', Int.cast_one] at hu
    linarith only [hu]
  exact ⟨hS, x, hx, hmax, by exact_mod_cast hp', le_antisymm hup hlo⟩


end D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
