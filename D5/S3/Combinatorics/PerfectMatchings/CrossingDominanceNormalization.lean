/- GID: D5/S3/Combinatorics/PerfectMatchings/CrossingDominanceNormalization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/CrossingDominanceNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Function, mathlib/module/Mathlib.Analysis.SpecialFunctions.Log.Basic]
   utility: none
   digest: Crossing comparisons for log-convex kernels and nonnegative interval coefficients after endpoint normalization. -/

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Crossing dominance and endpoint normalization

The two comparisons are between products of unordered edges. We use them to
normalize a board with two distinguished endpoints and to control the mixed
differences of the zero-padded interior. The kernel hypotheses are those of
Johnson, *Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds*,
arXiv:2610.24371v1, Conjecture 7.1.
-/

namespace D5.S3.Combinatorics.PerfectMatchings.CrossingDominanceNormalization

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- Positive unordered edge weights for which the crossing product on four
ordered vertices is bounded by each of the other two pairing products. -/
structure CrossingDominant (w : ι → ι → ℝ) : Prop where
  symm : ∀ i j, w i j = w j i
  pos : ∀ ⦃i j⦄, i < j → 0 < w i j
  fourPoint : ∀ ⦃a b c d⦄, a < b → b < c → c < d →
    w a c * w b d ≤ w a b * w c d ∧ w a c * w b d ≤ w a d * w b c

namespace CrossingDominant

variable {w : ι → ι → ℝ}

private theorem pos_of_ne (hw : CrossingDominant w) {i j : ι} (hij : i ≠ j) :
    0 < w i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hw.pos h
  · rw [hw.symm i j]
    exact hw.pos h

/-- Ordered restriction preserves both crossing comparisons. -/
theorem restrict (hw : CrossingDominant w) {e : κ → ι} (he : StrictMono e) :
    CrossingDominant (fun i j => w (e i) (e j)) where
  symm i j := hw.symm (e i) (e j)
  pos := fun _ _ hij => hw.pos (he hij)
  fourPoint := fun _ _ _ _ hab hbc hcd => hw.fourPoint (he hab) (he hbc) (he hcd)

/-- Reindex the unordered weights by addition modulo the board size. -/
theorem rotate {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : CrossingDominant w) (k : Fin n) :
    CrossingDominant (fun i j => w (i + k) (j + k)) := by
  let wraps (i : Fin n) : Prop := n ≤ i.val + k.val
  have wraps_le {i j : Fin n} (hij : i ≤ j) (hi : wraps i) : wraps j := by
    dsimp [wraps] at *
    change i.val ≤ j.val at hij
    omega
  have ordered {i j : Fin n} (hij : i < j) (hwrap : wraps i ↔ wraps j) :
      i + k < j + k := by
    change (i + k).val < (j + k).val
    change i.val < j.val at hij
    rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite]
    by_cases hi : wraps i
    · rw [ite_eq_left hi, ite_eq_left (hwrap.mp hi)]
      change n ≤ i.val + k.val at hi
      omega
    · rw [ite_eq_right hi, ite_eq_right (mt hwrap.mpr hi)]
      omega
  have reversed {i j : Fin n} (hi : ¬ wraps i) (hj : wraps j) : j + k < i + k := by
    change (j + k).val < (i + k).val
    rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite, ite_eq_left hj, ite_eq_right hi]
    have hjn := j.isLt
    have hkn := k.isLt
    omega
  refine ⟨fun i j => hw.symm (i + k) (j + k), ?_, ?_⟩
  · intro i j hij
    apply hw.pos_of_ne
    by_cases hi : wraps i
    · exact (ordered hij (iff_of_true hi (wraps_le hij.le hi))).ne
    by_cases hj : wraps j
    · exact (reversed hi hj).ne'
    · exact (ordered hij (iff_of_false hi hj)).ne
  · intro a b c d hab hbc hcd
    let A := a + k
    let B := b + k
    let C := c + k
    let D := d + k
    change w A C * w B D ≤ w A B * w C D ∧ w A C * w B D ≤ w A D * w B C
    by_cases ha : wraps a
    · have hb := wraps_le hab.le ha
      have hc := wraps_le hbc.le hb
      have hd := wraps_le hcd.le hc
      exact hw.fourPoint (ordered hab (iff_of_true ha hb)) (ordered hbc (iff_of_true hb hc))
        (ordered hcd (iff_of_true hc hd))
    by_cases hb : wraps b
    · have hc := wraps_le hbc.le hb
      have hd := wraps_le hcd.le hc
      have h := hw.fourPoint (ordered hbc (iff_of_true hb hc)) (ordered hcd (iff_of_true hc hd))
        (reversed ha hd)
      change w B D * w C A ≤ w B C * w D A ∧ w B D * w C A ≤ w B A * w C D at h
      rw [hw.symm C A, hw.symm B A, hw.symm D A,
        mul_comm (w B D) (w A C), mul_comm (w B C) (w A D)] at h
      exact ⟨h.2, h.1⟩
    by_cases hc : wraps c
    · have hd := wraps_le hcd.le hc
      have h := hw.fourPoint (ordered hcd (iff_of_true hc hd)) (reversed ha hd)
        (ordered hab (iff_of_false ha hb))
      change w C A * w D B ≤ w C D * w A B ∧ w C A * w D B ≤ w C B * w D A at h
      rw [hw.symm C A, hw.symm D B, hw.symm C B, hw.symm D A,
        mul_comm (w C D) (w A B), mul_comm (w B C) (w A D)] at h
      exact h
    by_cases hd : wraps d
    · have h := hw.fourPoint (reversed ha hd) (ordered hab (iff_of_false ha hb))
        (ordered hbc (iff_of_false hb hc))
      change w D B * w A C ≤ w D A * w B C ∧ w D B * w A C ≤ w D C * w A B at h
      rw [hw.symm D B, hw.symm D A, hw.symm D C,
        mul_comm (w B D) (w A C), mul_comm (w C D) (w A B)] at h
      exact ⟨h.2, h.1⟩
    exact hw.fourPoint (ordered hab (iff_of_false ha hb)) (ordered hbc (iff_of_false hb hc))
      (ordered hcd (iff_of_false hc hd))

end CrossingDominant

/-- The kernel on unordered edges. Its value on the diagonal is unused. -/
def kernelWeight (f : ℝ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  f |x j - x i|

theorem kernelWeight_of_lt {f : ℝ → ℝ} {x : ι → ℝ} (hx : StrictMono x)
    {i j : ι} (hij : i < j) : kernelWeight f x i j = f (x j - x i) := by
  rw [kernelWeight, abs_of_pos (sub_pos.mpr (hx hij))]

private theorem kernel_nested {f : ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hlog : ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (f t)))
    {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    f (s + t) * f (t + r) ≤ f (s + t + r) * f t := by
  have hsr : 0 < s + r := add_pos hs hr
  have hend : 0 < s + t + r := add_pos (add_pos hs ht) hr
  let a := s / (s + r)
  let b := r / (s + r)
  have ha : 0 ≤ a := (div_pos hs hsr).le
  have hb : 0 ≤ b := (div_pos hr hsr).le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self hsr.ne']
  have hst : b * t + a * (s + t + r) = s + t := by
    dsimp [a, b]
    field_simp
    ring
  have htr : a * t + b * (s + t + r) = t + r := by
    dsimp [a, b]
    field_simp
    ring
  have hslog := hlog.2 (show t ∈ Set.Ioi 0 from ht)
    (show s + t + r ∈ Set.Ioi 0 from hend) hb ha (by rw [add_comm, hab])
  have hrlog := hlog.2 (show t ∈ Set.Ioi 0 from ht)
    (show s + t + r ∈ Set.Ioi 0 from hend) ha hb hab
  simp only [smul_eq_mul, hst, htr] at hslog hrlog
  have hstpos := hpos (s + t) (add_pos hs ht)
  have htrpos := hpos (t + r) (add_pos ht hr)
  have hendpos := hpos (s + t + r) hend
  have htpos := hpos t ht
  apply (Real.log_le_log_iff (mul_pos hstpos htrpos) (mul_pos hendpos htpos)).mp
  rw [Real.log_mul hstpos.ne' htrpos.ne', Real.log_mul hendpos.ne' htpos.ne']
  calc
    _ ≤ b * Real.log (f t) + a * Real.log (f (s + t + r)) +
        (a * Real.log (f t) + b * Real.log (f (s + t + r))) := add_le_add hslog hrlog
    _ = (a + b) * Real.log (f (s + t + r)) + (a + b) * Real.log (f t) := by ring
    _ = _ := by rw [hab, one_mul, one_mul]

/-- The two four-point bounds for the positive nonincreasing log-convex kernel. -/
theorem kernel_crossingDominant (f : ℝ → ℝ) (x : ι → ℝ)
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0))
    (hlog : ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (f t)))
    (hx : StrictMono x) : CrossingDominant (kernelWeight f x) := by
  refine ⟨fun i j => ?_, fun i j hij => ?_, ?_⟩
  · unfold kernelWeight
    rw [abs_sub_comm]
  · rw [kernelWeight_of_lt hx hij]
    exact hpos _ (sub_pos.mpr (hx hij))
  intro a b c d hab hbc hcd
  rw [kernelWeight_of_lt hx (hab.trans hbc), kernelWeight_of_lt hx (hbc.trans hcd),
    kernelWeight_of_lt hx hab, kernelWeight_of_lt hx hcd,
    kernelWeight_of_lt hx (hab.trans (hbc.trans hcd)), kernelWeight_of_lt hx hbc]
  let s := x b - x a
  let t := x c - x b
  let r := x d - x c
  have hs : 0 < s := sub_pos.mpr (hx hab)
  have ht : 0 < t := sub_pos.mpr (hx hbc)
  have hr : 0 < r := sub_pos.mpr (hx hcd)
  have hst : s + t = x c - x a := by
    dsimp [s, t]
    ring
  have htr : t + r = x d - x b := by
    dsimp [t, r]
    ring
  have hend : s + t + r = x d - x a := by
    dsimp [s, t, r]
    ring
  rw [← hst, ← htr, ← hend]
  change f (s + t) * f (t + r) ≤ f s * f r ∧ f (s + t) * f (t + r) ≤ f (s + t + r) * f t
  exact ⟨mul_le_mul (hanti hs (add_pos hs ht) (by linarith))
    (hanti hr (add_pos ht hr) (by linarith)) (hpos _ (add_pos ht hr)).le (hpos _ hs).le,
    kernel_nested hpos hlog hs ht hr⟩

section Endpoint

variable {m : ℕ}

/-- Embed the interior `Fin m` in the board with endpoints `0` and `Fin.last (m+1)`. -/
def interior (i : Fin m) : Fin (m + 2) := i.succ.castSucc

private theorem interior_strictMono : StrictMono (interior (m := m)) :=
  fun _ _ hij => Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hij)

private theorem zero_lt_interior (i : Fin m) : 0 < interior i := by
  change 0 < i.val + 1
  omega

private theorem interior_lt_last (i : Fin m) : interior i < Fin.last (m + 1) := by
  change i.val + 1 < m + 1
  exact Nat.succ_lt_succ i.isLt

variable (w : Fin (m + 2) → Fin (m + 2) → ℝ)

/-- The unscaled edge from the first endpoint to interior vertex `i`. -/
def u (i : Fin m) : ℝ := w 0 (interior i)

/-- The normalized edge from interior vertex `i` to the last endpoint. -/
noncomputable def v (i : Fin m) : ℝ := w (interior i) (Fin.last (m + 1)) / u w i

/-- The normalized interior edge weights. -/
noncomputable def B (i j : Fin m) : ℝ := w (interior i) (interior j) / (u w i * u w j)

/-- Scale the endpoints by one and each interior vertex by the inverse first edge. -/
noncomputable def endpointScale (i : Fin (m + 2)) : ℝ :=
  if i = 0 ∨ i = Fin.last (m + 1) then 1 else (w 0 i)⁻¹

private theorem u_pos (hw : CrossingDominant w) (i : Fin m) : 0 < u w i :=
  hw.pos (zero_lt_interior i)

theorem endpointScale_pos (hw : CrossingDominant w) (i : Fin (m + 2)) :
    0 < endpointScale w i := by
  by_cases hi : i = 0 ∨ i = Fin.last (m + 1)
  · simp [endpointScale, hi]
  · rw [endpointScale, ite_eq_right hi]
    exact inv_pos.mpr (hw.pos_of_ne (fun h => hi (Or.inl h.symm)))

/-- The positive congruence on unordered weights. -/
noncomputable def normalized (i j : Fin (m + 2)) : ℝ :=
  w i j * (endpointScale w i * endpointScale w j)

private theorem endpointScale_interior (i : Fin m) :
    endpointScale w (interior i) = (u w i)⁻¹ := by
  simp [endpointScale, u, (zero_lt_interior i).ne', (interior_lt_last i).ne]

@[simp] theorem normalized_corner :
    normalized w 0 (Fin.last (m + 1)) = w 0 (Fin.last (m + 1)) := by
  simp [normalized, endpointScale]

theorem normalized_first (hw : CrossingDominant w) (i : Fin m) :
    normalized w 0 (interior i) = 1 := by
  rw [normalized, endpointScale_interior, show endpointScale w 0 = 1 by simp [endpointScale],
    one_mul]
  exact mul_inv_cancel₀ (u_pos w hw i).ne'

theorem normalized_last (i : Fin m) :
    normalized w (interior i) (Fin.last (m + 1)) = v w i := by
  rw [normalized, endpointScale_interior,
    show endpointScale w (Fin.last (m + 1)) = 1 by simp [endpointScale], mul_one, v, div_eq_mul_inv]

theorem normalized_interior (i j : Fin m) :
    normalized w (interior i) (interior j) = B w i j := by
  rw [normalized, endpointScale_interior, endpointScale_interior, B, div_eq_mul_inv,
    mul_inv_rev, mul_comm ((u w j)⁻¹) ((u w i)⁻¹)]

theorem v_pos (hw : CrossingDominant w) (i : Fin m) : 0 < v w i :=
  div_pos (hw.pos (interior_lt_last i)) (u_pos w hw i)

theorem v_monotone (hw : CrossingDominant w) : Monotone (v w) := by
  apply monotone_iff_forall_lt.mpr
  intro i j hij
  exact (div_le_div_iff₀ (u_pos w hw i) (u_pos w hw j)).mpr (by
    simpa only [u, mul_comm] using
      (hw.fourPoint (zero_lt_interior i) (interior_strictMono hij) (interior_lt_last j)).1)

private theorem normalized_crossingDominant (hw : CrossingDominant w) :
    CrossingDominant (normalized w) := by
  refine ⟨fun i j => ?_, fun i j hij => ?_, ?_⟩
  · simp only [normalized, hw.symm i j, mul_comm (endpointScale w i) (endpointScale w j)]
  · exact mul_pos (hw.pos hij) (mul_pos (endpointScale_pos w hw i) (endpointScale_pos w hw j))
  intro a b c d hab hbc hcd
  let s := endpointScale w
  have hs : 0 ≤ s a * s b * s c * s d := by
    exact (mul_pos (mul_pos (mul_pos (endpointScale_pos w hw a) (endpointScale_pos w hw b))
      (endpointScale_pos w hw c)) (endpointScale_pos w hw d)).le
  have h := hw.fourPoint hab hbc hcd
  change w a c * (s a * s c) * (w b d * (s b * s d)) ≤
      w a b * (s a * s b) * (w c d * (s c * s d)) ∧
    w a c * (s a * s c) * (w b d * (s b * s d)) ≤
      w a d * (s a * s d) * (w b c * (s b * s c))
  constructor
  · convert mul_le_mul_of_nonneg_right h.1 hs using 1 <;> ring
  · convert mul_le_mul_of_nonneg_right h.2 hs using 1 <;> ring

private theorem B_crossingDominant (hw : CrossingDominant w) : CrossingDominant (B w) := by
  simpa only [normalized_interior] using
    (normalized_crossingDominant w hw).restrict interior_strictMono

private theorem B_order (hw : CrossingDominant w) {i j k : Fin m} (hij : i < j) (hjk : j < k) :
    B w i k ≤ B w j k ∧ B w i k ≤ B w i j := by
  simpa only [normalized_first w hw, normalized_interior, one_mul] using
    (normalized_crossingDominant w hw).fourPoint (zero_lt_interior i)
      (interior_strictMono hij) (interior_strictMono hjk)

/-- The mixed difference of an interior array with a zero preceding row and a
zero following column. Interior indices here are zero-based. -/
noncomputable def paddedMixedDifference (b : Fin m → Fin m → ℝ) (p q : Fin m) : ℝ :=
  if hp : 0 < p.val then
    let prev : Fin m := ⟨p.val - 1, by omega⟩
    if hq : q.val + 1 < m then
      let next : Fin m := ⟨q.val + 1, hq⟩
      b p q - b prev q - b p next + b prev next
    else b p q - b prev q
  else if hq : q.val + 1 < m then
    b p q - b p ⟨q.val + 1, hq⟩
  else b p q

private theorem mixed_nonneg {a l r d : ℝ} (hd : 0 < d) (hl : d ≤ l) (hr : d ≤ r)
    (hcross : l * r ≤ a * d) : 0 ≤ a - l - r + d := by
  apply nonneg_of_mul_nonneg_left _ hd
  calc
    0 ≤ (l - d) * (r - d) := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
    _ ≤ (a - l - r + d) * d := by linarith only [hcross]

/-- All interval coefficients of the normalized interior are nonnegative. -/
theorem paddedMixedDifference_nonneg (hw : CrossingDominant w) {p q : Fin m} (hpq : p < q) :
    0 ≤ paddedMixedDifference (B w) p q := by
  have hb := B_crossingDominant w hw
  have hpv := p.isLt
  by_cases hp : 0 < p.val
  · let prev : Fin m := ⟨p.val - 1, by omega⟩
    have hprev : prev < p := by
      change p.val - 1 < p.val
      omega
    by_cases hq : q.val + 1 < m
    · let next : Fin m := ⟨q.val + 1, hq⟩
      have hnext : q < next := Nat.lt_succ_self _
      rw [paddedMixedDifference, dite_eq_left hp, dite_eq_left hq]
      change 0 ≤ B w p q - B w prev q - B w p next + B w prev next
      exact mixed_nonneg (hb.pos (hprev.trans (hpq.trans hnext)))
        (B_order w hw (hprev.trans hpq) hnext).2 (B_order w hw hprev (hpq.trans hnext)).1
        (by simpa only [mul_comm (B w prev next) (B w p q)] using (hb.fourPoint hprev hpq hnext).2)
    · rw [paddedMixedDifference, dite_eq_left hp, dite_eq_right hq]
      exact sub_nonneg.mpr (B_order w hw hprev hpq).1
  · by_cases hq : q.val + 1 < m
    · rw [paddedMixedDifference, dite_eq_right hp, dite_eq_left hq]
      exact sub_nonneg.mpr (B_order w hw hpq (Nat.lt_succ_self _)).2
    · rw [paddedMixedDifference, dite_eq_right hp, dite_eq_right hq]
      exact (hb.pos hpq).le

end Endpoint

end D5.S3.Combinatorics.PerfectMatchings.CrossingDominanceNormalization
