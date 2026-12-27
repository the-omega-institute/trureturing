/- GID: D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionTightRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedTwoExceptionTightRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-point gap forces a tight row for each pair of exceptional membership bits. -/

import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap

/-! Tight rows for two exceptional membership columns at even radius. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedTwoExceptionGap.FixedSlice

private theorem tight_corner {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (d : Fin (m + 1) → ℤ)
    (a b : G) (ab : a ≠ b)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, g ≠ a → g ≠ b →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (x : G → ℝ) (box : ∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ))
    (midA : ∃ u : ℤ, 2 * x a = 2 * (u : ℝ) + 1)
    (midB : ∃ v : ℤ, 2 * x b = 2 * (v : ℝ) + 1)
    (s : ℝ) (hs : ∀ i, s ≤ score B d x i)
    (gap : ¬ ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - 2 < score B d (fun g => (z g : ℝ)) i)
    (ea eb : ℤ) (eaBit : ea = 0 ∨ ea = 1) (ebBit : eb = 0 ∨ eb = 1) :
    ∃ i, B i a = ea ∧ B i b = eb ∧ score B d x i = s := by
  classical
  obtain ⟨u, hu⟩ := midA
  obtain ⟨v, hv⟩ := midB
  let E : Finset G := {a, b}
  have intervals (i j k : Fin (m + 1)) (g : G) (hg : g ∉ E) :
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1 := by
    have ne : g ≠ a ∧ g ≠ b := by simpa [E] using hg
    exact interval i j k g ne.1 ne.2
  let t (g : G) : ℤ := if g = a then u + ea else v + eb
  let y (g : G) := if g ∈ E then (t g : ℝ) else x g
  have round_inside (c j e : ℤ) (he : e = 0 ∨ e = 1)
      (lo : (0 : ℝ) ≤ (j : ℝ) + 1 / 2) (hi : (j : ℝ) + 1 / 2 ≤ (c : ℝ)) :
      0 ≤ j + e ∧ j + e ≤ c := by
    have jl : 0 ≤ j := by
      by_contra! h
      have neg : j ≤ -1 := by omega
      have negR : (j : ℝ) ≤ -1 := by exact_mod_cast neg
      linarith
    have jc : j + 1 ≤ c := by
      by_contra! h
      have le : c ≤ j := by omega
      have leR : (c : ℝ) ≤ (j : ℝ) := by exact_mod_cast le
      linarith
    rcases he with rfl | rfl <;> omega
  have ybox (g : G) : 0 ≤ y g ∧ y g ≤ (cap g : ℝ) := by
    by_cases h : g ∈ E
    · have choices : g = a ∨ g = b := by simpa [E] using h
      rcases choices with eq | eq
      · subst g
        have inside := round_inside (cap a) u ea eaBit (by linarith [(box a).1])
          (by linarith [(box a).2])
        have cast : (0 : ℝ) ≤ ((u + ea : ℤ) : ℝ) ∧ ((u + ea : ℤ) : ℝ) ≤ (cap a : ℝ) := by
          exact_mod_cast inside
        simpa [y, t, E] using cast
      · subst g
        have inside := round_inside (cap b) v eb ebBit (by linarith [(box b).1])
          (by linarith [(box b).2])
        have cast : (0 : ℝ) ≤ ((v + eb : ℤ) : ℝ) ∧ ((v + eb : ℤ) : ℝ) ≤ (cap b : ℝ) := by
          exact_mod_cast inside
        simpa [y, t, E, ab.symm] using cast
    · simpa [y, h] using box g
  have delta (f : G → ℝ) :
      (∑ g, f g * y g) - (∑ g, f g * x g) =
        f a * ((ea : ℝ) - 1 / 2) + f b * ((eb : ℝ) - 1 / 2) := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    have restrict :
        (∑ g, f g * (y g - x g)) = ∑ g ∈ E, f g * (y g - x g) := by
      symm
      exact sum_subset (subset_univ E) fun g _ hg => by simp [y, hg]
    rw [restrict]
    have y_a : y a - x a = (ea : ℝ) - 1 / 2 := by
      simp only [y, E, mem_insert_self, ite_true, t, Int.cast_add]
      linarith
    have y_b : y b - x b = (eb : ℝ) - 1 / 2 := by
      simp [y, t, E, ab.symm]
      linarith
    simp [E, ab, y_a, y_b]
  by_contra! miss
  have strict (i : Fin (m + 1)) : s - 2 < score B d y i := by
    have mass := delta (fun _ => (1 : ℝ))
    simp only [one_mul] at mass
    have row := delta (fun g => (B i g : ℝ))
    have hi := hs i
    change _ < 4 * (d i : ℝ) + 2 * (∑ g, y g) - 4 * ∑ g, (B i g : ℝ) * y g
    unfold score at hi
    rcases eaBit with hea | hea <;> rcases ebBit with heb | heb <;>
      rcases bit i a with ha | ha <;> rcases bit i b with hb | hb <;>
      simp only [hea, heb, ha, hb, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
        zero_ne_one, one_ne_zero] at mass row <;>
      try linarith only [mass, row, hi]
    all_goals
      have absent := miss i (ha.trans hea.symm) (hb.trans heb.symm)
      have hsStrict := lt_of_le_of_ne (hs i) (Ne.symm absent)
      unfold score at hsStrict
      linarith only [mass, row, hsStrict]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image (univ : Finset (Fin (m + 1))) (score B d y) univ_nonempty
  obtain ⟨z, hz, hrows⟩ := fixed_slice B cap d E bit intervals y ybox t
    (fun g hg => ite_eq_left hg) (score B d y i) (fun j => hi j (mem_univ j))
  exact gap ⟨z, hz, fun j => (strict i).trans_le (hrows j)⟩

/-- Each pair of exceptional membership bits occurs at a row attaining the real threshold
of any feasible probe two points above the even-radius grid optimum. -/
theorem tight_exception_rows {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (gap : (p : ℝ) + 2 ≤ s)
    (x : ↥(groups M) → ℝ) (hx : ∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ))
    (hxrows : ∀ i, s ≤ originalRows (groupMember rows)
      (rowOffset M r (fun j => (rows j).val)) x i) :
    ∀ ea eb : Bool, ∃ i,
      groupMember rows i a = ea ∧ groupMember rows i b = eb ∧
      originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i = s := by
  classical
  let member := groupMember rows
  let cap : ↥(groups M) → ℤ := groupCapacity r
  let off := rowOffset M r (fun j => (rows j).val)
  let o := orientedOffset member off cap
  let B := opposedCol member
  let d (i : Fin (m + 1)) := (o i - o 0) / 4
  let y := reflect member (fun g => (cap g : ℝ)) x
  have off_zero (i : Fin (m + 1)) : off i = 0 := by
    simp [off, rowOffset, low, even]
  have offsets (i : Fin (m + 1)) : o i = 4 * d i + o 0 := by
    have h := oriented_residue member off cap i
    change (o i - o 0) % 4 = (off i - off 0) % 4 at h
    rw [off_zero, off_zero, sub_self] at h
    dsimp [d]
    omega
  have bit (i : Fin (m + 1)) (g : ↥(groups M)) : B i g = 0 ∨ B i g = 1 := by
    by_cases diff : member i g ≠ member 0 g <;> simp [B, opposedCol, diff]
  have intervals (i j l : Fin (m + 1)) (g : ↥(groups M)) (ha : g ≠ a) (hb : g ≠ b) :
      i ≤ j → j ≤ l → B i g = 1 → B l g = 1 → B j g = 1 := by
    let col := fun i (_ : Unit) => member i g
    exact opposedCol_interval col (fun ⟨⟩ => bound g ha hb) i j l ()
  have evaluate (z : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
      orientedRow member off cap z i = (o 0 : ℝ) + score B d z i := by
    unfold orientedRow score
    have bit_cast (g : ↥(groups M)) : (B i g : ℝ) =
        if member i g ≠ member 0 g then 1 else 0 := by
      by_cases diff : member i g ≠ member 0 g <;> simp [B, opposedCol, diff]
    simp_rw [bit_cast]
    change (o i : ℝ) + 2 * (∑ g, z g) -
      4 * (∑ g, (if member i g ≠ member 0 g then (1 : ℝ) else 0) * z g) = _
    rw [offsets]
    push_cast
    ring
  have actual (i : Fin (m + 1)) : originalRows member off x i = (o 0 : ℝ) + score B d y i := by
    rw [← evaluate, ← orient_exact]
    exact congrArg (fun z => originalRows member off z i)
      (reflect_involutive member _ _).symm
  have sy (i : Fin (m + 1)) : s - (o 0 : ℝ) ≤ score B d y i := by
    have h := hxrows i
    change s ≤ originalRows member off x i at h
    rw [actual] at h
    linarith
  have noImprovement : ¬ ∃ z : ↥(groups M) → ℤ,
      (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - (o 0 : ℝ) - 2 < score B d (fun g => (z g : ℝ)) i := by
    rintro ⟨z, hz, better⟩
    have rowsBetter (i : Fin (m + 1)) : p + 1 ≤ orientedRow member off cap z i := by
      have numeric : (p : ℝ) < orientedRow member off cap (fun g => (z g : ℝ)) i := by
        rw [evaluate]
        linarith [better i]
      have cast : (orientedRow (R := ℤ) member off cap z i : ℝ) =
          orientedRow member off cap (fun g => (z g : ℝ)) i := by
        simp only [orientedRow, Int.cast_id, Int.cast_sub, Int.cast_add,
          Int.cast_mul, Int.cast_sum, Int.cast_ofNat, apply_ite, Int.cast_one, Int.cast_zero]
      rw [← cast] at numeric
      have lt : p < orientedRow member off cap z i := by exact_mod_cast numeric
      omega
    obtain ⟨best, identity, upper⟩ :=
      (cover_oriented_threshold M r rows onto (p + 1)).mpr ⟨z, hz, rowsBetter⟩
    rw [grid] at identity
    have same := Option.some.inj identity
    omega
  obtain ⟨midpoints, _⟩ := GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap
    M rows onto a b ab bound even p grid s ⟨x, hx, hxrows⟩ gap
  obtain ⟨ma, mb⟩ := midpoints x hx hxrows
  have orient_midpoint (g : ↥(groups M)) (h : ∃ t : ℤ, 2 * x g = 2 * (t : ℝ) + 1) :
      ∃ t : ℤ, 2 * y g = 2 * (t : ℝ) + 1 := by
    obtain ⟨t, ht⟩ := h
    by_cases inside : member 0 g = true
    · exact ⟨t, by simpa [y, reflect, inside] using ht⟩
    · refine ⟨cap g - t - 1, ?_⟩
      simp only [y, reflect, ite_eq_right inside]
      push_cast
      linarith
  intro ea eb
  let ba : ℤ := if ea ≠ member 0 a then 1 else 0
  let bb : ℤ := if eb ≠ member 0 b then 1 else 0
  have baBit : ba = 0 ∨ ba = 1 := by dsimp [ba]; split <;> simp
  have bbBit : bb = 0 ∨ bb = 1 := by dsimp [bb]; split <;> simp
  obtain ⟨i, ha, hb, eq⟩ :=
    tight_corner B cap d a b ab bit intervals y (reflect_bounds member _ x hx)
      (orient_midpoint a ma) (orient_midpoint b mb) (s - (o 0 : ℝ)) sy noImprovement
      ba bb baBit bbBit
  have decode (g : ↥(groups M)) (e : Bool)
      (h : B i g = (if e ≠ member 0 g then 1 else 0)) : member i g = e := by
    have decode_bits (row root target : Bool)
        (equal : (if row ≠ root then (1 : ℤ) else 0) =
          (if target ≠ root then 1 else 0)) : row = target := by
      revert equal
      cases row <;> cases root <;> cases target <;> decide
    exact decode_bits (member i g) (member 0 g) e h
  refine ⟨i, decode a ea ha, decode b eb hb, ?_⟩
  change originalRows member off x i = s
  rw [actual, eq]
  ring

end D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows
