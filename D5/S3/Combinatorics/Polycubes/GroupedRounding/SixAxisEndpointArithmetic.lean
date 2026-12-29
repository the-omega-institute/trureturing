/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisEndpointArithmetic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisEndpointArithmetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.six_axis_cutoff_six; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.certificateData
   digest: Endpoint tests certify constant odd-radius floor gaps for six-axis pair prices. -/
import Mathlib.Tactic

/-! A common price line and endpoint bounds certify an entire residue progression. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic
private def pop6 (n : ℕ) : ℕ :=
  (n &&& 1) + ((n >>> 1) &&& 1) + ((n >>> 2) &&& 1) +
    ((n >>> 3) &&& 1) + ((n >>> 4) &&& 1) + ((n >>> 5) &&& 1)

private def realTerms (size radius : ℤ) : List ℤ → List ℤ
  | [l, n, h] => [2 * n, 2 * (l - size), 2 * (h + size * radius), l + h]
  | _ => []

private def gridTerms (size cap : ℤ) : List ℤ → List ℤ
  | [l, n, h] => [2 * (n / 2), 2 * ((l - size) / 2), 2 * ((h + size) / 2 + cap), (l - size) / 2 + (h + size) / 2]
  | _ => []

private def gridScore (terms : List (List ℤ)) : ℤ :=
  (terms.map fun bound => (bound.min?.getD 0) / 2).max?.getD 0

private def finalCheck (steps r₀ r₁ : ℕ) (size cap₀ cap₁ : ℤ)
    (realLow realHigh g₀₀ g₀₁ g₁₀ g₁₁ : List ℤ) : Bool :=
  let real₀ := realTerms size r₀ realLow
  let real₁ := realTerms size r₁ realHigh
  let m₀ := real₀.min?.getD 0
  let m₁ := real₁.min?.getD 0
  let grid₀ := [gridTerms size cap₀ g₀₀, gridTerms size cap₀ g₁₀]
  let grid₁ := [gridTerms size cap₁ g₀₁, gridTerms size cap₁ g₁₁]
  let z₀ := gridScore grid₀
  let z₁ := gridScore grid₁
  (real₀.zip real₁).any (fun (x, y) => x == m₀ && y == m₁) &&
    (grid₀.zip grid₁).any (fun (xs, ys) =>
      (xs.zip ys).all fun (x, y) => decide (2 * z₀ ≤ x ∧ 2 * z₁ ≤ y)) &&
    (grid₀.zip grid₁).all (fun (xs, ys) =>
      (xs.zip ys).any fun (x, y) => decide (x ≤ 2 * z₀+1 ∧ y ≤ 2 * z₁+1)) &&
    decide ((steps : ℤ) ∣ (z₁-z₀)) && m₁ - m₀ == 4 * (z₁-z₀)

private def between (steps t first last : ℤ) : ℤ :=
  (steps - t) * first + t * last

private theorem blend_le (steps t a b c d : ℤ)
    (h0 : 0 ≤ t) (h1 : t ≤ steps) (lo : a ≤ c) (hi : b ≤ d) :
    between steps t a b ≤ between steps t c d := by
  unfold between
  exact add_le_add (mul_le_mul_of_nonneg_left lo (by omega))
    (mul_le_mul_of_nonneg_left hi h0)

private theorem real_min_from_endpoints (cost : Fin 4 → ℤ) (lo hi : Fin 4 → ℤ)
    (score₀ score₁ steps t : ℤ) (positive : 0 < steps) (h0 : 0 ≤ t) (h1 : t ≤ steps)
    (align : ∀ i, steps * cost i = between steps t (lo i) (hi i))
    (loScore : ∀ i, score₀ ≤ lo i) (hiScore : ∀ i, score₁ ≤ hi i)
    (pick : Fin 4) (pickLo : lo pick = score₀) (pickHi : hi pick = score₁) :
    IsLeast (Set.range cost) (cost pick) ∧
      steps * cost pick = between steps t score₀ score₁ := by
  have pickScale : steps * cost pick = between steps t score₀ score₁ := by
    rw [align, pickLo, pickHi]
  refine ⟨⟨⟨pick, rfl⟩, ?_⟩, pickScale⟩
  rintro _ ⟨i, rfl⟩
  have le := blend_le steps t score₀ score₁ (lo i) (hi i) h0 h1 (loScore i) (hiScore i)
  rw [← align, ← pickScale] at le
  exact le_of_mul_le_mul_left le positive

private theorem grid_max_from_endpoints
    (bound lo hi : Fin 2 → Fin 4 → ℤ) (score₀ slope steps t : ℤ)
    (positive : 0 < steps) (h0 : 0 ≤ t) (h1 : t ≤ steps)
    (align : ∀ e i, steps * bound e i = between steps t (lo e i) (hi e i))
    (pick : Fin 2) (block : Fin 2 → Fin 4)
    (loScore : ∀ i, 2 * score₀ ≤ lo pick i)
    (hiScore : ∀ i, 2 * (score₀ + steps * slope) ≤ hi pick i)
    (loBlock : ∀ e, lo e (block e) ≤ 2 * score₀+1)
    (hiBlock : ∀ e, hi e (block e) ≤ 2 * (score₀+steps * slope) + 1) :
    IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ bound e i} (score₀+t * slope) := by
  have loScale :
      between steps t (2 * score₀) (2 * (score₀+steps * slope)) =
        steps * (2 * (score₀+t * slope)) := by unfold between; ring
  have hiScale :
      between steps t (2 * score₀+1) (2 * (score₀+steps * slope) + 1) =
        steps * (2 * (score₀+t * slope) + 1) := by unfold between; ring
  refine ⟨⟨pick, fun i => ?_⟩, ?_⟩
  · have le := blend_le steps t _ _ _ _ h0 h1 (loScore i) (hiScore i)
    rw [loScale, ← align] at le
    exact le_of_mul_le_mul_left le positive
  · rintro z ⟨e, hz⟩
    have le := blend_le steps t _ _ _ _ h0 h1 (loBlock e) (hiBlock e)
    rw [hiScale, ← align] at le
    have upper := le_of_mul_le_mul_left le positive
    have below := hz (block e)
    change z ≤ score₀+t * slope
    omega

private theorem common_floor_gap (steps t real₀ real₁ value grid₀ slope : ℤ) (positive : 0 < steps)
    (endpoint : real₁ - real₀ = 4 * (steps * slope))
    (valueAligned : steps * value = between steps t real₀ real₁) :
    (value - 4 * (grid₀+t * slope)) / 4 = (real₀ - 4 * grid₀) / 4 := by
  have rend : real₁ = real₀+4 * (steps * slope) := by omega
  rw [rend] at valueAligned
  have scaled : steps * value = steps * (real₀+4 * (t * slope)) := by
    calc
      _ = between steps t real₀ (real₀+4 * (steps * slope)) := valueAligned
      _ = _ := by unfold between; ring
  have actual : value = real₀+4 * (t * slope) :=
    mul_left_cancel₀ (ne_of_gt positive) scaled
  rw [actual]
  ring_nf


private def realBounds (size radius l n h : ℤ) : Fin 4 → ℤ :=
  ![2 * n, 2 * (l - size), 2 * (h + size * radius), l + h]

private def gridBounds (size cap l n h : ℤ) : Fin 4 → ℤ :=
  ![2 * (n / 2), 2 * ((l - size) / 2), 2 * ((h + size) / 2 + cap), (l - size) / 2 + (h + size) / 2]

private theorem realTerms_as_bounds (size radius l n h : ℤ) :
    realTerms size radius [l, n, h] = List.ofFn (realBounds size radius l n h) := by
  simp [realTerms, realBounds, List.ofFn_succ]

private theorem gridTerms_as_bounds (size cap l n h : ℤ) :
    gridTerms size cap [l, n, h] = List.ofFn (gridBounds size cap l n h) := by
  simp [gridTerms, gridBounds, List.ofFn_succ]

private theorem zip_ofFn {α β : Type} {n : ℕ} (u : Fin n → α) (v : Fin n → β) :
    (List.ofFn u).zip (List.ofFn v) = List.ofFn (fun i => (u i, v i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_zip]

private theorem ofFn_all {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private theorem ofFn_any {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).any p = true ↔ ∃ i, p (f i) = true := by
  simp [List.any_eq_true, List.mem_ofFn]

private theorem min_list_le (f : Fin 4 → ℤ) (i : Fin 4) :
    (List.ofFn f).min?.getD 0 ≤ f i := by
  cases h : (List.ofFn f).min? with
  | none =>
    have e : List.ofFn f = [] := List.min?_eq_none_iff.mp h
    exact (by simpa using congrArg List.length e : False).elim
  | some x =>
    exact (List.min?_eq_some_iff.mp h).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem eq_terms {steps r₀ r₁ : ℕ} (size cap₀ cap₁ : ℤ)
    (realLo realHi : Fin 3 → ℤ) (gridLo gridHi : Fin 2 → Fin 3 → ℤ)
    (ok : finalCheck steps r₀ r₁ size cap₀ cap₁ (List.ofFn realLo) (List.ofFn realHi)
      (List.ofFn (gridLo 0)) (List.ofFn (gridHi 0))
      (List.ofFn (gridLo 1)) (List.ofFn (gridHi 1)) = true) :
    let rf := fun (r : ℤ) (p : Fin 3 → ℤ) => realBounds size r (p 0) (p 1) (p 2)
    let gf := fun (cap : ℤ) (p : Fin 2 → Fin 3 → ℤ) (e : Fin 2) =>
      gridBounds size cap (p e 0) (p e 1) (p e 2)
    let a := rf r₀ realLo
    let b := rf r₁ realHi
    let c := gf cap₀ gridLo
    let d := gf cap₁ gridHi
    ∃ m₀ m₁ z₀ slope : ℤ,
      (∀ i, m₀ ≤ a i) ∧ (∀ i, m₁ ≤ b i) ∧
      (∃ i, a i = m₀ ∧ b i = m₁) ∧
      (∃ e, ∀ i, 2 * z₀ ≤ c e i ∧ 2 * (z₀+steps * slope) ≤ d e i) ∧
      (∀ e, ∃ i, c e i ≤ 2 * z₀+1 ∧ d e i ≤ 2 * (z₀+steps * slope) + 1) ∧
      m₁-m₀ = 4 * (steps * slope) := by
  intro rf gf a b c d
  let m₀ := (List.ofFn a).min?.getD 0
  let m₁ := (List.ofFn b).min?.getD 0
  let z₀ := gridScore (List.ofFn fun e => List.ofFn (c e))
  let z₁ := gridScore (List.ofFn fun e => List.ofFn (d e))
  have tc (f : Fin 3 → ℤ) : List.ofFn f = [f 0, f 1, f 2] := by
    simp [List.ofFn_succ]
  have pc {α : Type} (f : Fin 2 → α) : List.ofFn f = [f 0, f 1] := by
    simp [List.ofFn_succ]
  have check :
      (((List.ofFn a).zip (List.ofFn b)).any (fun (x, y) => x == m₀ && y == m₁) &&
      ((List.ofFn fun e => List.ofFn (c e)).zip (List.ofFn fun e => List.ofFn (d e))).any
        (fun (xs, ys) => (xs.zip ys).all fun (x, y) => decide (2 * z₀ ≤ x ∧ 2 * z₁ ≤ y)) &&
      ((List.ofFn fun e => List.ofFn (c e)).zip (List.ofFn fun e => List.ofFn (d e))).all
        (fun (xs, ys) => (xs.zip ys).any fun (x, y) => decide (x ≤ 2 * z₀+1 ∧ y ≤ 2 * z₁+1)) &&
      decide ((steps : ℤ) ∣ (z₁-z₀)) && m₁ - m₀ == 4 * (z₁-z₀)) = true := by
    simpa only [tc realLo, tc realHi, tc (gridLo 0), tc (gridLo 1),
      tc (gridHi 0), tc (gridHi 1), finalCheck, realTerms_as_bounds, gridTerms_as_bounds,
      pc (fun e => List.ofFn (c e)), pc (fun e => List.ofFn (d e)), m₀, m₁, z₀, z₁,
      a, b, c, d, rf, gf] using ok
  simp only [zip_ofFn, ofFn_any, ofFn_all, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    at check
  obtain ⟨⟨⟨⟨picked, works⟩, blocked⟩, divides⟩, gap⟩ := check
  obtain ⟨slope, ends⟩ := divides
  have equal : z₁ = z₀ + steps * slope := by omega
  refine ⟨m₀, m₁, z₀, slope, min_list_le a, min_list_le b, picked, ?_, ?_, ?_⟩
  · simpa only [← equal] using works
  · simpa only [← equal] using blocked
  · rwa [ends] at gap

private theorem half_shift (a b t : ℤ) : (a + 4 * b * t) / 2 = a / 2 + 2 * b * t := by
  rw [show a + 4 * b * t = a + (2 * b * t) * 2 by ring, Int.add_mul_ediv_right _ _ (by decide)]

private theorem real_affine (size start l n h dl dn dh steps t : ℤ) (i : Fin 4) :
    steps * realBounds size (start + 4 * t) (l + 4 * dl * t) (n + 4 * dn * t) (h + 4 * dh * t) i =
      between steps t (realBounds size start l n h i)
        (realBounds size (start + 4 * steps) (l + 4 * dl * steps) (n + 4 * dn * steps) (h + 4 * dh * steps) i) := by
  fin_cases i <;> simp [between, realBounds] <;> ring

private theorem grid_affine (size cap l n h dl dn dh steps t : ℤ) (i : Fin 4) :
    steps * gridBounds size (cap + 2 * size * t) (l + 4 * dl * t) (n + 4 * dn * t) (h + 4 * dh * t) i =
      between steps t (gridBounds size cap l n h i)
        (gridBounds size (cap + 2 * size * steps) (l + 4 * dl * steps) (n + 4 * dn * steps) (h + 4 * dh * steps) i) := by
  have hlo (u : ℤ) : (l + 4 * dl * u - size) / 2 = (l - size) / 2 + 2 * dl * u := by
    rw [show l + 4 * dl * u - size = l - size + 4 * dl * u by ring, half_shift]
  have hhi (u : ℤ) : (h + 4 * dh * u + size) / 2 = (h + size) / 2 + 2 * dh * u := by
    rw [show h + 4 * dh * u + size = h + size + 4 * dh * u by ring, half_shift]
  fin_cases i <;> simp [between, gridBounds, half_shift, hlo, hhi] <;> ring

private theorem floor_real_four (a : ℤ) : ⌊(a : ℝ) / 4⌋ = a / 4 := by
  apply Int.floor_eq_iff.mpr
  constructor
  · have h : a / 4 * 4 ≤ a := by omega
    have hr : ((a / 4 : ℤ) : ℝ) * 4 ≤ (a : ℝ) := by exact_mod_cast h
    linarith
  · have h : a < (a / 4 + 1) * 4 := by omega
    have hr : (a : ℝ) < (((a / 4 : ℤ) : ℝ) + 1) * 4 := by exact_mod_cast h
    linarith

private theorem gap_of_scores (real₂ grid : ℤ) :
    ⌊((real₂ : ℝ) / 2 - ((2 * grid : ℤ) : ℝ)) / 2⌋ = (real₂ - 4 * grid) / 4 := by
  have eq : ((real₂ : ℝ) / 2 - ((2 * grid : ℤ) : ℝ)) / 2 =
      ((real₂-4 * grid : ℤ) : ℝ) / 4 := by push_cast; ring
  rw [eq, floor_real_four]

private def slopeIntercept (regular a b layer : ℕ) : ℤ × ℤ :=
  let n : ℤ := pop6 (regular &&& a &&& b)
  let m : ℤ := pop6 (regular &&& (63 ^^^ (a ||| b)))
  let correction : ℤ := if layer = 0 then 0
    else ((pop6 a + layer - 1) % 2 : ℕ) + ((pop6 b + layer - 1) % 2 : ℕ)
  (n, -m - correction)
private def points (rows : List ℕ) (axis : ℕ) (left right : Bool) : List (ℕ × ℕ) :=
  (rows.filter fun a => a.testBit axis == left).flatMap fun a =>
    (rows.filter fun b => b.testBit axis == right).map fun b => (a, b)
private def prefer (x y : ℤ × ℤ) : ℤ × ℤ :=
  if y.1 < x.1 || (y.1 == x.1 && y.2 < x.2) then y else x

private def earlier (f g : ℤ × ℤ) : Prop :=
  f.1 < g.1 ∨ f.1 = g.1 ∧ f.2 ≤ g.2


private theorem earlier_trans {a b c : ℤ × ℤ} (hab : earlier a b) (hbc : earlier b c) :
    earlier a c := by
  rcases hab with h | ⟨h, i⟩ <;> rcases hbc with j | ⟨j, k⟩
  · exact Or.inl (h.trans j)
  · exact Or.inl (j ▸ h)
  · exact Or.inl (h ▸ j)
  · exact Or.inr ⟨h.trans j, i.trans k⟩

private theorem preferred (x y : ℤ × ℤ) :
    (prefer x y = x ∨ prefer x y = y) ∧ earlier (prefer x y) x ∧ earlier (prefer x y) y := by
  unfold prefer
  by_cases h : y.1 < x.1
  · simp [h, earlier]
  · by_cases eq : y.1 = x.1
    · by_cases second : y.2 < x.2
      · simp [eq, second, earlier, second.le]
      · simp [eq, second, earlier, le_of_not_gt second]
    · have gt : x.1 < y.1 := by omega
      simp [h, eq, earlier, gt]

private theorem earlier_fold (xs : List (ℤ × ℤ)) (start : ℤ × ℤ) :
    let result := xs.foldl prefer start
    (result = start ∨ result ∈ xs) ∧ earlier result start ∧ ∀ x ∈ xs, earlier result x := by
  induction xs generalizing start with
  | nil => simp [earlier]
  | cons a xs ih =>
    have h := ih (prefer start a)
    have p := preferred start a
    dsimp only at h
    refine ⟨?_, earlier_trans h.2.1 p.2.1, ?_⟩
    · rcases h.1 with eq | mem
      · rcases p.1 with hx | hy
        · exact Or.inl (eq.trans hx)
        · exact Or.inr (List.mem_cons.mpr (Or.inl (eq.trans hy)))
      · exact Or.inr (List.mem_cons.mpr (Or.inr mem))
    · intro b hb
      rcases List.mem_cons.mp hb with eq | hb
      · rw [eq]
        exact earlier_trans h.2.1 p.2.2
      · exact h.2.2 b hb

private theorem eval_mono (range : ℤ) (a b : ℤ × ℤ) (h : earlier a b)
    (x : 0 ≤ range) (ra : -range ≤ a.2 ∧ a.2 ≤ 0)
    (rb : -range ≤ b.2 ∧ b.2 ≤ 0) (r : ℤ) (rg : range ≤ r) :
    a.1 * r + a.2 ≤ b.1 * r + b.2 := by
  rcases h with lt | ⟨eq, le⟩
  · have diff : 0 ≤ b.1 - a.1 - 1 := by omega
    have hr : 0 ≤ r := x.trans rg
    have prod := mul_nonneg diff hr
    nlinarith only [prod, ra.2, rb.1, rg]
  · rw [eq]
    omega


private def priceAt (r : ℤ) (line : ℤ × ℤ) : ℤ := line.1 * r + line.2

private theorem small_intercept (regular a b layer : ℕ) (hr : regular < 63)
    :
    -7 ≤ (slopeIntercept regular a b layer).2 ∧ (slopeIntercept regular a b layer).2 ≤ 0 := by
  have finite : ∀ mask : Fin 63, pop6 mask.val ≤ 5 := by decide +kernel
  have maskLt : regular &&& (63 ^^^ (a ||| b)) < 63 :=
    (Nat.and_le_left).trans_lt hr
  have hp : pop6 (regular &&& (63 ^^^ (a ||| b))) ≤ 5 := finite ⟨_, maskLt⟩
  unfold slopeIntercept
  dsimp
  split <;> omega

private theorem minimum_of_selected (lines : List (ℤ × ℤ)) (selected : ℤ × ℤ)
    (mem : selected ∈ lines) (least : ∀ y ∈ lines, earlier selected y)
    (bound : ∀ y ∈ lines, -7 ≤ y.2 ∧ y.2 ≤ 0) (radius : ℤ) (large : 7 ≤ radius) :
    IsLeast {z : ℤ | ∃ y ∈ lines, z = priceAt radius y} (priceAt radius selected) := by
  refine ⟨⟨selected, mem, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact eval_mono 7 selected y (least y hy) (by decide) (bound selected mem) (bound y hy)
    radius large

private theorem add_radius (r t : ℕ) : (r + 4 * t) / 2 = r / 2 + 2 * t := by omega

private theorem endpoint_gap_constant (steps r : ℕ) (size : ℤ)
    (real : Fin 3 → ℤ × ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (ok : finalCheck steps r (r + 4 * steps) size (size * (r / 2 : ℕ)) (size * ((r + 4 * steps) / 2 : ℕ))
      (List.ofFn fun i => priceAt r (real i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (real i))
      (List.ofFn fun i => priceAt r (grid 0 i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (grid 0 i))
      (List.ofFn fun i => priceAt r (grid 1 i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (grid 1 i)) = true)
    (pos : 0 < steps) :
    ∃ gap : ℤ, ∀ t : ℕ, t ≤ steps →
      let radius := r + 4 * t
      let re := fun i => priceAt (radius : ℕ) (real i)
      let gr := fun e i => priceAt (radius : ℕ) (grid e i)
      let a := realBounds size radius (re 0) (re 1) (re 2)
      let b := fun e => gridBounds size (size * (radius / 2 : ℕ)) (gr e 0) (gr e 1) (gr e 2)
      ∃ m z : ℤ, IsLeast (Set.range a) m ∧
        IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ b e i} z ∧ (m - 4 * z) / 4 = gap := by
  obtain ⟨m₀, m₁, z₀, slope, lo, hi, ⟨pick, pickLo, pickHi⟩, ⟨achieve, attain⟩, blockage, gap⟩ :=
    eq_terms size (size * (r / 2 : ℕ)) (size * ((r + 4 * steps) / 2 : ℕ))
      (fun i => priceAt r (real i)) (fun i => priceAt (r + 4 * steps : ℕ) (real i))
      (fun e i => priceAt r (grid e i)) (fun e i => priceAt (r + 4 * steps : ℕ) (grid e i)) ok
  classical
  choose block blockLo blockHi using blockage
  refine ⟨(m₀-4 * z₀) / 4, ?_⟩
  intro t ht radius re gr a b
  have posZ : (0 : ℤ) < steps := by exact_mod_cast pos
  have nonneg : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have leZ : (t : ℤ) ≤ steps := by exact_mod_cast ht
  have shift (line : ℤ × ℤ) (u : ℤ) :
      priceAt ((r : ℤ) + 4 * u) line = priceAt r line + 4 * line.1 * u := by
    simp [priceAt]
    ring
  have alignedReal (i : Fin 4) :
      (steps : ℤ) * a i =
      between steps t
        (realBounds size r (priceAt r (real 0)) (priceAt r (real 1)) (priceAt r (real 2)) i)
        (realBounds size (r + 4 * steps : ℕ) (priceAt (r + 4 * steps : ℕ) (real 0))
          (priceAt (r + 4 * steps : ℕ) (real 1)) (priceAt (r + 4 * steps : ℕ) (real 2)) i) := by
    simp only [a, re, radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, shift]
    exact real_affine _ _ _ _ _ _ _ _ _ _ i
  have alignedGrid (e : Fin 2) (i : Fin 4) :
      (steps : ℤ) * b e i =
      between steps t
        (gridBounds size (size * (r / 2 : ℕ)) (priceAt r (grid e 0))
          (priceAt r (grid e 1)) (priceAt r (grid e 2)) i)
        (gridBounds size (size * ((r + 4 * steps) / 2 : ℕ)) (priceAt (r + 4 * steps : ℕ) (grid e 0))
          (priceAt (r + 4 * steps : ℕ) (grid e 1)) (priceAt (r + 4 * steps : ℕ) (grid e 2)) i) := by
    simp only [b, gr, radius, add_radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, shift]
    have cap (u : ℤ) : size * (↑(r / 2) + 2 * u) = size * ↑(r / 2) + 2 * size * u := by ring
    rw [cap, cap]
    exact grid_affine _ _ _ _ _ _ _ _ _ _ i
  obtain ⟨least, value⟩ :=
    real_min_from_endpoints a _ _ m₀ m₁ steps t posZ nonneg leZ alignedReal lo hi pick pickLo pickHi
  refine ⟨a pick, z₀+t * slope, least, ?_, common_floor_gap steps t m₀ m₁ _ z₀ slope posZ gap value⟩
  exact grid_max_from_endpoints b _ _ z₀ slope steps t posZ nonneg leZ alignedGrid achieve block
    (fun i => (attain i).1) (fun i => (attain i).2) blockLo blockHi


private def sides : Fin 3 → Bool × Bool := ![(false, false), (false, true), (true, true)]

private def pairLines (rows : List ℕ) (axis regular layer : ℕ) (i : Fin 3) :
    List (ℤ × ℤ) :=
  (points rows axis (sides i).1 (sides i).2).map (fun ab => slopeIntercept regular ab.1 ab.2 layer)

private def selectedLine (lines : List (ℤ × ℤ)) : ℤ × ℤ :=
  lines.foldl prefer (lines.headD (0, 0))

private theorem pairLines_nonempty (rows : List ℕ) (axis regular layer : ℕ) (i : Fin 3)
    (both : ∀ b : Bool, ∃ a ∈ rows, a.testBit axis = b) :
    pairLines rows axis regular layer i ≠ [] := by
  obtain ⟨a, ha, abit⟩ := both (sides i).1
  obtain ⟨b, hb, bbit⟩ := both (sides i).2
  have mem : (a, b) ∈ points rows axis (sides i).1 (sides i).2 := by
    simp only [points, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map]
    exact ⟨a, ⟨ha, abit⟩, b, ⟨hb, bbit⟩, rfl⟩
  have has : slopeIntercept regular a b layer ∈ pairLines rows axis regular layer i :=
    List.mem_map_of_mem mem
  exact fun h => by simp [h] at has

private theorem selected_prices_sound (rows : List ℕ) (axis regular layer : ℕ) (i : Fin 3)
    (both : ∀ b : Bool, ∃ a ∈ rows, a.testBit axis = b) (limit : regular < 63)
    (radius : ℕ) (large : 7 ≤ radius) :
    let lines := pairLines rows axis regular layer i
    IsLeast {z : ℤ | ∃ y ∈ lines, z = priceAt radius y} (priceAt radius (selectedLine lines)) := by
  intro lines
  have facts : selectedLine lines ∈ lines ∧ ∀ y ∈ lines, earlier (selectedLine lines) y := by
    have ne : lines ≠ [] := pairLines_nonempty rows axis regular layer i both
    cases eq : lines with
    | nil => exact (ne eq).elim
    | cons x xs =>
      have hx := earlier_fold xs x
      have same : prefer x x = x := by simp [prefer]
      simp only [selectedLine, List.headD_cons, List.foldl_cons, same]
      refine ⟨List.mem_cons.mpr hx.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx.2.1
      · exact hx.2.2 y hy
  apply minimum_of_selected lines _ facts.1 facts.2 _ radius (by exact_mod_cast large)
  intro y hy
  obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hy
  exact small_intercept regular a b layer limit

/-- The pair minimizer is independent of the radius in both progressions. -/
private def priceLines (rows : List ℕ) (axis exceptional : ℕ) (layer : Fin 3) :
    List (ℤ × ℤ) :=
  List.ofFn fun side : Fin 3 =>
    selectedLine (pairLines rows axis (63 ^^^ exceptional) layer.val side)

private def endpointCheck (size : ℤ) (initial steps : ℕ)
    (real grid₀ grid₁ : List (ℤ × ℤ)) : Bool :=
  let last := initial + 4 * steps
  finalCheck steps initial last size (size * (initial / 2 : ℕ)) (size * (last / 2 : ℕ))
    (real.map (priceAt initial)) (real.map (priceAt last))
    (grid₀.map (priceAt initial)) (grid₀.map (priceAt last))
    (grid₁.map (priceAt initial)) (grid₁.map (priceAt last))

private def progression (rows : List ℕ) (axis exceptional initial steps : ℕ) : Bool :=
  endpointCheck (pop6 exceptional) initial steps
    (priceLines rows axis exceptional 0) (priceLines rows axis exceptional 1)
    (priceLines rows axis exceptional 2)
private theorem progression_sound (rows : List ℕ) (axis exceptional initial steps : ℕ)
    (pos : 0 < steps)
    (checked : progression rows axis exceptional initial steps = true) :
    let size : ℤ := pop6 exceptional
    let ordinary := 63 ^^^ exceptional
    let real i := selectedLine (pairLines rows axis ordinary 0 i)
    let grid (e : Fin 2) i := selectedLine (pairLines rows axis ordinary (e.val + 1) i)
    ∃ gap : ℤ, ∀ t : ℕ, t ≤ steps →
      let radius := initial + 4 * t
      let re := fun i => priceAt (radius : ℕ) (real i)
      let gr := fun e i => priceAt (radius : ℕ) (grid e i)
      let a := realBounds size radius (re 0) (re 1) (re 2)
      let b := fun e => gridBounds size (size * (radius / 2 : ℕ)) (gr e 0) (gr e 1) (gr e 2)
      ∃ m z : ℤ, IsLeast (Set.range a) m ∧
        IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ b e i} z ∧ (m - 4 * z) / 4 = gap := by
  intro size ordinary real grid
  apply endpoint_gap_constant steps initial size real grid _ pos
  simpa only [progression, endpointCheck, priceLines, List.map_ofFn, Function.comp_def, ordinary,
    real, grid, size, Fin.val_zero, Fin.val_one, Nat.zero_add,
    show ((2 : Fin 3) : ℕ) = 2 by decide, show 1 + 1 = 2 by decide] using checked

namespace Certificate
export D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic
  (pop6 realBounds gridBounds gap_of_scores slopeIntercept points priceAt sides pairLines
    selectedLine selected_prices_sound priceLines endpointCheck progression progression_sound)
end Certificate

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic
