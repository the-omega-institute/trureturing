/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pair prices on six axes can use absolute exceptional labels and row cardinalities. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
import Mathlib.Tactic

/-! Express the one-exception pair minima on six axes using absolute
labels and both row-cardinality residues, independent of the first row. -/

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima

private def start (size : ℤ) (r : ℕ) (root : Bool) : ℤ := if root then size else size * (r : ℤ)

private theorem oriented_offset_as_label_sum {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (odd : r % 2 = 1) (i : Fin (m+1)) :
    orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
        (groupCapacity r) i =
      ∑ g : ↥(groups M), coeff (groupMember rows i g) *
        start (axesAt M g.val).card r (groupMember rows 0 g) := by
  unfold orientedOffset rowOffset
  rw [← Finset.sum_coe_sort]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  have rhsRadius : (r : ℤ) = 1 + 2 * ((r / 2 : ℕ) : ℤ) := by omega
  change rowSign (fun j => (rows j).val) g.val i * low M r g.val +
    2 * (if groupMember rows 0 g then 0 else
      coeff (groupMember rows i g) * groupCapacity r g) = _
  have signEq : rowSign (fun j => (rows j).val) g.val i =
      coeff (groupMember rows i g) := by
    by_cases hi : (rows i).val ∈ g.val <;> simp [rowSign, groupMember, coeff, hi]
  rw [signEq]
  cases groupMember rows 0 g
  · simp only [start, low, groupCapacity, odd, Nat.cast_mul, Nat.cast_one, mul_one,
      Bool.false_eq_true, ↓reduceIte]
    rw [rhsRadius]
    ring
  · simp [start, low, odd]

private def groupSize {k : ℕ} (M : Finset (Finset (Fin k))) (g : ↥(groups M)) : ℤ :=
  (axesAt M g.val).card

private def regularValue (r : ℕ) (a b : Bool) : ℤ :=
  if a && b then r else if !a && !b then -1 else 0

private theorem common_regular_value (r : ℕ) (odd : r % 2 = 1) (size : ℤ)
    (root a b : Bool) :
    (coeff a + coeff b) * start size r root +
      4 * (if a = root ∧ b = root then size * ((r / 2 : ℕ) : ℤ) else 0) =
    2 * (size * regularValue r a b) := by
  have hr : (r : ℤ) = 1 + 2 * ((r / 2 : ℕ) : ℤ) := by omega
  have half : (1 + 2 * ((r / 2 : ℕ) : ℤ)) / 2 = ((r / 2 : ℕ) : ℤ) := by omega
  cases root <;> cases a <;> cases b <;> simp [coeff, start, regularValue] <;>
    rw [hr] <;> simp only [half] <;> ring

/-- The origin-free price of a pair over the regular patterns and the
explicit outstanding exceptional contribution. -/
private theorem doubled_oriented_pair {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (odd : r % 2 = 1)
    (exception : ↥(groups M)) (i j : Fin (m+1)) :
    let C := groupMember rows
    let O := orientedOffset C (rowOffset M r fun j => (rows j).val) (groupCapacity r)
    let G := {g : ↥(groups M) // g ≠ exception}
    O i + O j + 4 * (∑ g : G, if C i g.val = C 0 g.val ∧ C j g.val = C 0 g.val
      then groupCapacity r g.val else 0) =
    2 * (∑ g : G, groupSize M g.val * regularValue r (C i g.val) (C j g.val)) +
      (coeff (C i exception) + coeff (C j exception)) *
        start (groupSize M exception) r (C 0 exception) := by
  classical
  intro C O G
  have split (f : ↥(groups M) → ℤ) : (∑ g, f g) = (∑ g : G, f g.val) + f exception := by
    rw [← sum_erase_add _ _ (mem_univ exception)]
    congr 1
    exact Finset.sum_subtype (univ.erase exception) (p := fun g => g ≠ exception)
      (F := inferInstanceAs (Fintype G)) (by simp) f
  have O' (t : Fin (m+1)) :
      O t = ∑ g : ↥(groups M), coeff (C t g) * start (groupSize M g) r (C 0 g) :=
    oriented_offset_as_label_sum M rows r odd t
  rw [O' i, O' j, ← sum_add_distrib, split]
  rw [add_assoc, add_comm (_ * _ + _ * _) (_ * _), ← add_assoc]
  congr 1
  · rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro g _
    rw [← add_mul]
    change _ + 4 * (if C i g.val = C 0 g.val ∧ C j g.val = C 0 g.val
      then groupCapacity r g.val else 0) = _
    have cap : groupCapacity r g.val = groupSize M g.val * ((r / 2 : ℕ) : ℤ) := by
      simp [groupCapacity, groupSize]
    rw [cap]
    exact common_regular_value r odd (groupSize M g.val) (C 0 g.val) (C i g.val) (C j g.val)
  · ring


open GroupedRounding.FourAxisOddRadiusOnset

private def axisPoint {k : ℕ} (root : Finset (Fin k)) (r : ℕ) (i : Fin k) : ℤ :=
  if i ∈ root then 1 else r

private theorem orientedOffset_eq_axis_score {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (odd : r % 2 = 1) (i : Fin (m+1)) :
    orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
        (groupCapacity r) i =
      signedAxisScore (rows i).val (axisPoint (rows 0).val r) := by
  rw [oriented_offset_as_label_sum M rows r odd i,
    axis_score_by_groups M (rows i).val (rows i).property]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro g _
  have sign : coeff (groupMember rows i g) = if (rows i).val ∈ g.val then 1 else -1 := by
    by_cases hi : (rows i).val ∈ g.val <;> simp [coeff, groupMember, hi]
  rw [sign]
  congr 1
  have valConst (j : Fin k) (hj : j ∈ axesAt M g.val) :
      axisPoint (rows 0).val r j = if groupMember rows 0 g then 1 else r := by
    have eq : mask M j = g.val := (mem_filter.mp hj).2
    have member : (rows 0).val ∈ g.val ↔ j ∈ (rows 0).val := by
      rw [← eq]
      simp [mask, (rows 0).property]
    by_cases h : j ∈ (rows 0).val <;> simp [axisPoint, groupMember, member, h]
  rw [sum_congr rfl valConst, sum_const, nsmul_eq_mul]
  simp only [start]
  cases groupMember rows 0 g <;> simp

private theorem signedAxisScore_all_one {k : ℕ} (S : Finset (Fin k)) :
    signedAxisScore S (fun _ => (1 : ℤ)) = 2 * (S.card : ℤ) - k := by
  unfold signedAxisScore
  simp only [mul_one]
  have signed (i : Fin k) : (if i ∈ S then (1 : ℤ) else -1) =
      2 * (if i ∈ S then 1 else 0) - 1 := by
    by_cases h : i ∈ S <;> simp [h]
  simp_rw [signed, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

/-- At six axes, the integer height is the row cardinality plus a residue
shift that depends on the first row and radius alone. -/
private theorem six_axis_height_mod_two {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (odd : r % 2 = 1) :
    ∃ shift : ℤ, ∀ i,
      let O := orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
        (groupCapacity r)
      ((O i - O 0 % 2) / 2) % 2 = (((rows i).val.card : ℤ) + shift) % 2 := by
  let cap : ℤ := r / 2
  let S := (rows 0).val
  let out (i : Fin (m+1)) : ℤ := ∑ j ∈ Sᶜ, if j ∈ (rows i).val then 1 else -1
  let O := orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
    (groupCapacity r)
  have point (j : Fin 6) : axisPoint S r j = 1 + 2 * cap * (if j ∈ S then 0 else 1) := by
    by_cases h : j ∈ S <;> simp [axisPoint, h, cap]; omega
  have form (i : Fin (m+1)) :
      O i = 2 * ((rows i).val.card : ℤ) - 6 + 2 * cap * out i := by
    rw [show O i = _ from orientedOffset_eq_axis_score M rows r odd i]
    change signedAxisScore (rows i).val (axisPoint S r) = _
    have row := signedAxisScore_all_one (rows i).val
    unfold signedAxisScore at row ⊢
    simp only [mul_one] at row
    simp_rw [point, mul_add, mul_one, sum_add_distrib, row]
    congr 1
    rw [Finset.mul_sum]
    conv_rhs => rw [show Sᶜ = Finset.univ.filter (fun j => j ∉ S) by ext j; simp,
      Finset.sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ S <;> simp [h]
  have firstParity : O 0 % 2 = 0 := by rw [form, mul_assoc]; omega
  have outParity (i : Fin (m+1)) : out i % 2 = (Sᶜ.card : ℤ) % 2 := by
    have split : out i = 2 * ((Sᶜ ∩ (rows i).val).card : ℤ) - (Sᶜ.card : ℤ) := by
      let f (j : Fin 6) : ℤ := if j ∈ (rows i).val then 1 else 0
      have eq (j : Fin 6) : (if j ∈ (rows i).val then (1 : ℤ) else -1) = 2*f j - 1 := by
        by_cases h : j ∈ (rows i).val <;> simp [f, h]
      simp_rw [out, eq, sum_sub_distrib, ← mul_sum]
      congr 1
      · simp only [f, ← Finset.sum_filter, sum_const, Int.nsmul_eq_mul, mul_one]
        congr 2
      · simp
    rw [split]
    omega
  refine ⟨cap * (Sᶜ.card : ℤ) - 3, fun i => ?_⟩
  change ((O i - O 0 % 2) / 2) % 2 = _
  rw [firstParity, form]
  obtain ⟨c, hc⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (show (out i - (Sᶜ.card : ℤ)) % 2 = 0 by have := outParity i; omega)
  have hp : cap * out i = cap * (Sᶜ.card : ℤ) + 2*(cap*c) := by
    calc
      _ = cap * ((Sᶜ.card : ℤ) + (out i - (Sᶜ.card : ℤ))) := by ring_nf
      _ = _ := by rw [hc]; ring
  rw [mul_assoc, hp]
  omega

private noncomputable def orientedClip (l n h cap : ℝ) : ℝ :=
  min n (min (l+cap) (min h ((l+h)/2)))

noncomputable def absoluteClip (l n h lo hi : ℝ) : ℝ :=
  min n (min (l-lo) (min (h+hi) ((l+h)/2)))

/-- Both orientations give the same real score after changing the
exceptional coordinate to the absolute label. -/
private theorem real_clip_transport (l n h lo cap p : ℝ) (root : Bool) :
    let hi := lo + 2*cap
    let left := if root then 2*h+p+lo else 2*l+p+hi
    let right := if root then 2*l+p-lo else 2*h+p-hi
    absoluteClip left (2*n+p) right lo hi = 2*orientedClip l n h cap + p := by
  intro hi left right
  cases root <;> simp only [left, right, absoluteClip, orientedClip, Bool.false_eq_true,
    ↓reduceIte]
  all_goals
    have leftSum : (2*l + p + hi + (2*h+p-hi))/2 = 2*((l+h)/2)+p := by ring
    have rightSum : (2*h+p+lo+(2*l+p-lo))/2 = 2*((l+h)/2)+p := by ring
    simp only [leftSum, rightSum]
    have loShift : 2*l+p+hi-lo = 2*(l+cap)+p := by dsimp [hi]; ring
    have hiShift : 2*l+p-lo+hi = 2*(l+cap)+p := by dsimp [hi]; ring
    have eLo : 2*h+p+lo-lo = 2*h+p := by ring
    have eHi : 2*h+p-hi+hi = 2*h+p := by ring
    simp only [loShift, hiShift, eLo, eHi]
    simp only [min_add_add_right, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  ac_rfl

private def intOriented (l n h cap : ℤ) : ℤ :=
  min n (min (l+cap) (min h ((l+h)/2)))

def intAbsolute (l n h lo cap : ℤ) : ℤ :=
  let a := (l-lo)/2
  let b := (h+lo)/2
  min (n/2) (min a (min (b+cap) ((a+b)/2)))

/-- The integer score in each residue layer transforms by the same
change of exceptional coordinate. -/
private theorem grid_clip_transport (l n h lo cap e : ℤ) (root : Bool) :
    let hi := lo + 2*cap
    let left := if root then 2*(h+e)+lo else 2*(l+e)+hi
    let right := if root then 2*(l+e)-lo else 2*(h+e)-hi
    intAbsolute left (2*(n+e)) right lo cap = intOriented l n h cap + e := by
  intro hi left right
  have base : 2*(n+e)/2 = n+e := by omega
  have mean : (l+e+cap+(h+e-cap))/2 = (l+h)/2+e := by omega
  have mean' : (h+e+(l+e))/2 = (l+h)/2+e := by omega
  cases root
  · have a : (left-lo)/2 = l+e+cap := by dsimp [left, hi]; omega
    have b : (right+lo)/2 = h+e-cap := by dsimp [right, hi]; omega
    dsimp only [intAbsolute, intOriented]
    rw [a,b,base,mean]
    have h₁ : l+e+cap = (l+cap)+e := by ring
    have h₂ : h+e-cap+cap = h+e := by ring
    simp only [h₁,h₂,min_add_add_right]
  · have a : (left-lo)/2 = h+e := by dsimp [left]; omega
    have b : (right+lo)/2 = l+e := by dsimp [right]; omega
    dsimp only [intAbsolute, intOriented]
    rw [a,b,base,mean']
    have h₁ : l+e+cap = (l+cap)+e := by ring
    simp only [h₁,min_add_add_right]
    ac_rfl

open GroupedRounding.OneExceptionOptima

private def opposite (root bit : Bool) : Bool := bit != root

/-- Affine transport of a pair-class minimum, with labels relative to the
first-row bit on the source and absolute labels on the target. -/
private theorem pair_minimum_transport {I : Type} (old new : I → I → ℝ) (member : I → Bool)
    (root a b : Bool) (shift value : ℝ)
    (base : IsLeast (pairCostsWithBits old (opposite root ∘ member)
      (opposite root a) (opposite root b)) value)
    (transport : ∀ i j, member i = a → member j = b → new i j = 2 * old i j + shift) :
    IsLeast (pairCostsWithBits new member a b) (2 * value + shift) := by
  have recover (x y : Bool) (h : opposite root x = opposite root y) : x = y := by
    cases root <;> cases x <;> cases y <;> simp_all [opposite]
  constructor
  · obtain ⟨i, j, hi, hj, hv⟩ := base.1
    have hi' := recover (member i) a hi
    have hj' := recover (member j) b hj
    refine ⟨i, j, hi', hj', ?_⟩
    rw [transport i j hi' hj', hv]
  · rintro v ⟨i, j, hi, hj, rfl⟩
    have bound := base.2 (show old i j ∈ pairCostsWithBits old (opposite root ∘ member)
      (opposite root a) (opposite root b) from
        ⟨i, j, congrArg (opposite root) hi, congrArg (opposite root) hj, rfl⟩)
    rw [transport i j hi hj]
    change value ≤ old i j at bound
    linarith

private theorem pair_minimum_reverse {I : Type} (cost : I → I → ℝ) (member : I → Bool)
    (symmetric : ∀ i j, cost i j = cost j i) (a b : Bool) (v : ℝ)
    (least : IsLeast (pairCostsWithBits cost member a b) v) :
    IsLeast (pairCostsWithBits cost member b a) v := by
  constructor
  · obtain ⟨i, j, hi, hj, hv⟩ := least.1
    exact ⟨j, i, hj, hi, hv.trans (symmetric i j)⟩
  · rintro x ⟨i, j, hi, hj, hx⟩
    exact least.2 ⟨j, i, hj, hi, hx.trans (symmetric i j)⟩


open GroupedRounding.OneExceptionOptima ThresholdRelaxedTick.PairBounds

def regularPrice {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (ex : ↥(groups M)) (i j : Fin (m+1)) : ℤ :=
  ∑ g : {g : ↥(groups M) // g ≠ ex},
    groupSize M g.val * regularValue r (groupMember rows i g.val) (groupMember rows j g.val)

private theorem even_oriented {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (odd : r % 2 = 1) (i : Fin (m+1)) :
    (orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
      (groupCapacity r) i) % 2 = 0 := by
  let O := orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
    (groupCapacity r)
  have axis := orientedOffset_eq_axis_score M rows r odd i
  have step : ∀ j : Fin 6, (axisPoint (rows 0).val r j) % 2 = 1 := by
    intro j
    by_cases h : j ∈ (rows 0).val
    · simp [axisPoint, h]
    · simpa [axisPoint, h] using (show (r : ℤ) % 2 = 1 by omega)
  have point (j : Fin 6) :
      (if j ∈ (rows i).val then (1 : ℤ) else -1) * axisPoint (rows 0).val r j =
      2 * (((if j ∈ (rows i).val then (1 : ℤ) else -1) *
        axisPoint (rows 0).val r j) / 2) + 1 := by
    have hs := step j
    by_cases h : j ∈ (rows i).val <;> simp [h] <;> omega
  change O i = _ at axis
  change O i % 2 = 0
  rw [axis]
  unfold signedAxisScore
  have pointSum (j : Fin 6) :
      (if j ∈ (rows i).val then (1 : ℤ) else -1) * axisPoint (rows 0).val r j =
      2 * (((if j ∈ (rows i).val then (1 : ℤ) else -1) *
        axisPoint (rows 0).val r j) / 2) + 1 := point j
  rw [sum_congr rfl (fun j _ => pointSum j), sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  omega

theorem root_free_real_optimum {m : ℕ}
    (M : Finset (Finset (Fin 6))) (rows : Fin (m+1) → ↥M)
    (r : ℕ) (odd : r % 2 = 1) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    let price (i j : Fin (m+1)) : ℝ := regularPrice M rows r ex i j
    let member (i : Fin (m+1)) := groupMember rows i ex
    let size : ℝ := (axesAt M ex.val).card
    ∃ l n h : ℝ, IsLeast (pairCostsWithBits price member false false) l ∧
      IsLeast (pairCostsWithBits price member false true) n ∧
      IsLeast (pairCostsWithBits price member true true) h ∧
      IsGreatest (realScores M r rows) (absoluteClip l n h size (size*r)) := by
  classical
  intro price member size
  let C := groupMember rows
  let root := member 0
  let O := orientedOffset C (rowOffset M r fun j => (rows j).val) (groupCapacity r)
  let a (i : Fin (m+1)) : ℤ := (O i - O 0 % 2) / 2
  let G := {g : ↥(groups M) // g ≠ ex}
  let B : Matrix (Fin (m+1)) G ℤ := fun i g => opposedCol C i g.val
  let A (i j : Fin (m+1)) : ℝ :=
    pairPrice B (fun t => (a t : ℝ)/2) (fun g => (groupCapacity r g.val : ℝ)) (i,j)
  have even (i : Fin (m+1)) : O i % 2 = 0 := even_oriented M rows r odd i
  have ha (i : Fin (m+1)) : (2 : ℤ) * a i = O i := by
    unfold a
    rw [even 0]
    have := even i
    omega
  have pShift (i j : Fin (m+1)) :
      price i j = 2*A i j -
        ((coeff (member i) + coeff (member j) : ℤ) : ℝ) *
          (start (groupSize M ex) r root : ℝ) / 2 := by
    have h := doubled_oriented_pair M rows r odd ex i j
    change O i + O j + 4 * _ = 2 * regularPrice M rows r ex i j + _ at h
    have cast := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_ite, Int.cast_zero] at cast
    have ha' (t : Fin (m+1)) : (2 : ℝ) * (a t : ℝ) = (O t : ℝ) := by exact_mod_cast ha t
    have terms (g : G) :
        ((if C i g.val = C 0 g.val ∧ C j g.val = C 0 g.val
          then groupCapacity r g.val else 0 : ℤ) : ℝ) =
          if B i g = 0 ∧ B j g = 0 then (groupCapacity r g.val : ℝ) else 0 := by
      by_cases x : C i g.val = C 0 g.val <;> by_cases y : C j g.val = C 0 g.val <;>
        simp [B, opposedCol, x, y]
    have leftSum :
        (∑ g : G, if C i g.val = C 0 g.val ∧ C j g.val = C 0 g.val
          then (groupCapacity r g.val : ℝ) else 0) =
          ∑ g : G, if B i g = 0 ∧ B j g = 0 then (groupCapacity r g.val : ℝ) else 0 := by
      apply sum_congr rfl
      intro g _
      simpa only [Int.cast_ite, Int.cast_zero] using terms g
    rw [leftSum] at cast
    change _ = 2 *
      ((a i : ℝ) / 2 + (a j : ℝ) / 2 +
        ∑ g : G, if B i g = 0 ∧ B j g = 0 then (groupCapacity r g.val : ℝ) else 0) - _
    change _ = (2 : ℝ) * price i j + _ at cast
    simp only [Int.cast_add, member, root] at *
    linarith [ha' i, ha' j, cast]
  have capEq : (groupCapacity r ex : ℝ) = size * ((r / 2 : ℕ) : ℝ) := by
    change (((((axesAt M ex.val).card * (r / 2) : ℕ) : ℤ) : ℝ)) = _
    rw [Int.cast_natCast, Nat.cast_mul]
  have sizeEq : (groupSize M ex : ℝ) = size := by simp [groupSize, size]
  have top : size * (r : ℝ) = size + 2 * (groupCapacity r ex : ℝ) := by
    rw [capEq]
    have hr : (r : ℝ) = 1 + 2*((r / 2 : ℕ) : ℝ) := by exact_mod_cast (show r = 1 + 2*(r/2) by omega)
    nth_rw 1 [hr]
    ring
  obtain ⟨l,n,h,hl,hn,hh,hs⟩ :=
    grouped_real_optimum_one_exception (r := r) M rows ex regular varies
  let relative : Fin (m+1) → Bool := opposite root ∘ member
  change IsLeast (pairCostsWithBits A relative false false) l at hl
  change IsLeast (pairCostsWithBits A relative false true) n at hn
  change IsLeast (pairCostsWithBits A relative true true) h at hh
  change IsGreatest _ (2 * orientedClip l n h (groupCapacity r ex : ℝ) + (O 0 % 2 : ℤ)) at hs
  simp only [even 0, Int.cast_zero, add_zero] at hs
  have symm (i j : Fin (m+1)) : A i j = A j i := by
    change (a i : ℝ)/2+(a j : ℝ)/2+_ = (a j : ℝ)/2+(a i : ℝ)/2+_
    simp only [add_comm ((a i : ℝ)/2), and_comm]
  have hn' := pair_minimum_reverse A relative symm false true n hn
  cases hr : root
  · refine ⟨2*l+size*r, 2*n, 2*h-size*r, ?_, ?_, ?_, ?_⟩
    · apply pair_minimum_transport A price member false false false (size*r) l
      · simpa [relative, hr, opposite] using hl
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · rw [← add_zero (2*n)]
      apply pair_minimum_transport A price member false false true 0 n
      · simpa [relative, hr, opposite] using hn
      · intro i j hi hj
        rw [pShift, hi, hj]
        simp [coeff]
    · rw [sub_eq_add_neg]
      apply pair_minimum_transport A price member false true true (-(size*r)) h
      · simpa [relative, hr, opposite] using hh
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · rw [top]
      have clip := real_clip_transport l n h size (groupCapacity r ex : ℝ) 0 false
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at clip
      rw [clip]
      exact hs
  · refine ⟨2*h+size, 2*n, 2*l-size, ?_, ?_, ?_, ?_⟩
    · apply pair_minimum_transport A price member true false false size h
      · simpa [relative, hr, opposite] using hh
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · rw [← add_zero (2*n)]
      apply pair_minimum_transport A price member true false true 0 n
      · simpa [relative, hr, opposite] using hn'
      · intro i j hi hj
        rw [pShift, hi, hj]
        simp [coeff]
    · rw [sub_eq_add_neg]
      apply pair_minimum_transport A price member true true true (-size) l
      · simpa [relative, hr, opposite] using hl
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · rw [top]
      have clip := real_clip_transport l n h size (groupCapacity r ex : ℝ) 0 true
      simp only [↓reduceIte, add_zero] at clip
      rw [clip]
      exact hs



def gridPrice {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (ex : ↥(groups M)) (e : ℤ)
    (i j : Fin (m+1)) : ℤ :=
  regularPrice M rows r ex i j - (((rows i).val.card : ℤ)-e)%2 -
    (((rows j).val.card : ℤ)-e)%2

set_option maxHeartbeats 1500000 in
/-- The absolute integer optimum using the two row-cardinality residues. -/
theorem root_free_integer_optimum {m : ℕ}
    (M : Finset (Finset (Fin 6))) (rows : Fin (m+1) → ↥M)
    (r : ℕ) (odd : r % 2 = 1) (complete : Function.Surjective rows) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    let price (e : Fin 2) (i j : Fin (m+1)) : ℝ := gridPrice M rows r ex (e.val : ℤ) i j
    let member (i : Fin (m+1)) := groupMember rows i ex
    let size : ℤ := (axesAt M ex.val).card
    ∃ l n h : Fin 2 → ℤ,
      (∀ e, IsLeast (pairCostsWithBits (price e) member false false) (l e : ℝ) ∧
        IsLeast (pairCostsWithBits (price e) member false true) (n e : ℝ) ∧
        IsLeast (pairCostsWithBits (price e) member true true) (h e : ℝ)) ∧
      groupedBest M r rows =
        some (2 * max (intAbsolute (l 0) (n 0) (h 0) size (groupCapacity r ex))
          (intAbsolute (l 1) (n 1) (h 1) size (groupCapacity r ex))) := by
  classical
  intro price member size
  let C := groupMember rows
  let root := member 0
  let O := orientedOffset C (rowOffset M r fun j => (rows j).val) (groupCapacity r)
  let a (i : Fin (m+1)) : ℤ := (O i - O 0 % 2) / 2
  let G := {g : ↥(groups M) // g ≠ ex}
  let B : Matrix (Fin (m+1)) G ℤ := fun i g => opposedCol C i g.val
  let A (e : ℤ) (i j : Fin (m+1)) : ℤ :=
    integerPairCost B (fun t => (a t-e)/2) (fun g => groupCapacity r g.val) i j
  have even (i : Fin (m+1)) : O i % 2 = 0 := even_oriented M rows r odd i
  have ha (i : Fin (m+1)) : (2 : ℤ) * a i = O i := by
    unfold a
    rw [even 0]
    have := even i
    omega
  obtain ⟨shift, residues⟩ := six_axis_height_mod_two M rows r odd
  let flip (e : Fin 2) : Fin 2 := if shift%2 = 0 then e else ⟨1-e.val, by omega⟩
  have flip0 (he : shift%2 = 0) : flip 0 = 0 := by simp [flip, he]
  have flip1 (he : shift%2 = 0) : flip 1 = 1 := by simp [flip, he]
  have swap0 (he : shift%2 ≠ 0) : flip 0 = 1 := by simp [flip, he]
  have swap1 (he : shift%2 ≠ 0) : flip 1 = 0 := by simp [flip, he]
  have residueExact (e : Fin 2) (i : Fin (m+1)) :
      (a i - (e.val : ℤ))%2 = (((rows i).val.card : ℤ)-(flip e).val)%2 := by
    have hh := residues i
    change a i % 2 = _ at hh
    by_cases he : shift%2 = 0
    · simp [flip, he]
      omega
    · simp [flip, he]
      have flipVal : ((1-e.val : ℕ) : ℤ) = 1 - e.val := by
        rw [Nat.cast_sub (by have := e.isLt; omega : e.val ≤ 1)]
        rfl
      rw [flipVal]
      omega
  have gridShift (e : Fin 2) (i j : Fin (m+1)) :
      gridPrice M rows r ex ((flip e).val : ℤ) i j =
        2*(A e.val i j + e.val) -
          (coeff (member i)+coeff (member j)) * start size r root / 2 := by
    have h := doubled_oriented_pair M rows r odd ex i j
    change O i + O j + 4 * _ = 2 * regularPrice M rows r ex i j + _ at h
    have sumEq :
        (∑ g : G, if C i g.val = C 0 g.val ∧ C j g.val = C 0 g.val
          then groupCapacity r g.val else 0) =
          ∑ g : G, if B i g = 0 ∧ B j g = 0 then groupCapacity r g.val else 0 := by
      apply sum_congr rfl
      intro g _
      by_cases x : C i g.val = C 0 g.val <;> by_cases y : C j g.val = C 0 g.val <;>
        simp [B, opposedCol, x, y]
    rw [sumEq, ← ha i, ← ha j] at h
    have hCalc : regularPrice M rows r ex i j =
        a i + a j + 2*(∑ g : G, if B i g = 0 ∧ B j g = 0 then groupCapacity r g.val else 0) -
          (coeff (member i)+coeff (member j)) * start size r root / 2 := by
      change _ = 2 * regularPrice M rows r ex i j +
        (coeff (member i)+coeff (member j))*start size r root at h
      omega
    rw [gridPrice, ← residueExact e i, ← residueExact e j, hCalc]
    unfold A integerPairCost
    beta_reduce
    omega
  have sizeTop : size*(r : ℤ) = size + 2*groupCapacity r ex := by
    change size*(r : ℤ) = size+2*(size*((r/2:ℕ):ℤ))
    rw [show (r : ℤ) = 1+2*((r/2:ℕ):ℤ) by omega]
    ring
  obtain ⟨l₀,n₀,h₀,l₁,n₁,h₁,hl₀,hn₀,hh₀,hl₁,hn₁,hh₁,hbest⟩ :=
    grouped_integer_optimum_one_exception (r := r) M rows complete ex regular varies
  let l (e : Fin 2) := if e = 0 then l₀ else l₁
  let n (e : Fin 2) := if e = 0 then n₀ else n₁
  let h (e : Fin 2) := if e = 0 then h₀ else h₁
  let relative := opposite root ∘ member
  let realA (e : Fin 2) (i j : Fin (m+1)) : ℝ := A e.val i j
  have lows (e : Fin 2) : IsLeast (pairCostsWithBits (realA e) relative false false) (l e : ℝ) := by
    fin_cases e
    · exact hl₀
    · exact hl₁
  have mids (e : Fin 2) : IsLeast (pairCostsWithBits (realA e) relative false true) (n e : ℝ) := by
    fin_cases e
    · exact hn₀
    · exact hn₁
  have highs (e : Fin 2) : IsLeast (pairCostsWithBits (realA e) relative true true) (h e : ℝ) := by
    fin_cases e
    · exact hh₀
    · exact hh₁
  have symmetric (e : Fin 2) (i j : Fin (m+1)) : realA e i j = realA e j i := by
    change ((A e.val i j : ℤ) : ℝ) = (A e.val j i : ℤ)
    apply congrArg (fun z : ℤ => (z : ℝ))
    simp only [A, integerPairCost, add_comm ((a i - (e.val : ℤ))/2), and_comm]
  let u (e : Fin 2) : ℤ := 2*(if root then h e + e.val else l e + e.val) + start size r root
  let v (e : Fin 2) : ℤ := 2*(n e+e.val)
  let w (e : Fin 2) : ℤ := 2*(if root then l e + e.val else h e + e.val) - start size r root
  have low (e : Fin 2) : IsLeast (pairCostsWithBits (price (flip e)) member false false) (u e : ℝ) := by
    cases hr : root
    · have t := pair_minimum_transport (realA e) (price (flip e)) member false false false
        (2*(e.val : ℝ) + (start size r root : ℝ)) (l e : ℝ)
        (by simpa [relative, hr, opposite] using lows e) ?_
      · convert t using 1
        simp only [u, hr, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        ring
      · intro i j hi hj
        change (gridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
        rw [gridShift, hi, hj]
        simp [coeff, realA]
        ring
    · have t := pair_minimum_transport (realA e) (price (flip e)) member true false false
        (2*(e.val : ℝ) + (start size r root : ℝ)) (h e : ℝ)
        (by simpa [relative, hr, opposite] using highs e) ?_
      · convert t using 1
        simp only [u, hr, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        ring
      · intro i j hi hj
        change (gridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
        rw [gridShift, hi, hj]
        simp [coeff, realA]
        ring
  have mid (e : Fin 2) : IsLeast (pairCostsWithBits (price (flip e)) member false true) (v e : ℝ) := by
    have base : IsLeast (pairCostsWithBits (realA e) relative
        (opposite root false) (opposite root true)) (n e : ℝ) := by
      cases hr : root
      · simpa [relative, hr, opposite] using mids e
      · simpa [relative, hr, opposite] using
          pair_minimum_reverse (realA e) relative (symmetric e) false true (n e : ℝ) (mids e)
    have t := pair_minimum_transport (realA e) (price (flip e)) member root false true
      (2*(e.val : ℝ)) (n e : ℝ) base ?_
    · convert t using 1
      simp only [v, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      ring
    · intro i j hi hj
      change (gridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
      rw [gridShift, hi, hj]
      simp [coeff, realA]
      ring
  have high (e : Fin 2) : IsLeast (pairCostsWithBits (price (flip e)) member true true) (w e : ℝ) := by
    cases hr : root
    · have t := pair_minimum_transport (realA e) (price (flip e)) member false true true
        (2*(e.val : ℝ) - (start size r root : ℝ)) (h e : ℝ)
        (by simpa [relative, hr, opposite] using highs e) ?_
      · convert t using 1
        simp only [w, hr, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_add,
          Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        ring
      · intro i j hi hj
        change (gridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
        rw [gridShift, hi, hj]
        simp [coeff, realA]
        ring
    · have t := pair_minimum_transport (realA e) (price (flip e)) member true true true
        (2*(e.val : ℝ) - (start size r root : ℝ)) (l e : ℝ)
        (by simpa [relative, hr, opposite] using lows e) ?_
      · convert t using 1
        simp only [w, hr, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast]
        ring
      · intro i j hi hj
        change (gridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
        rw [gridShift, hi, hj]
        simp [coeff, realA]
        ring
  have clip (e : Fin 2) :
      intAbsolute (u e) (v e) (w e) size (groupCapacity r ex) =
      intOriented (l e) (n e) (h e) (groupCapacity r ex) + e.val := by
    have hs := grid_clip_transport (l e) (n e) (h e) size (groupCapacity r ex) e.val root
    cases hr : root
    · simpa only [u,v,w,hr,start,Bool.false_eq_true,↓reduceIte,sizeTop] using hs
    · simpa only [u,v,w,hr,start,↓reduceIte] using hs
  change groupedBest M r rows = some
    (2 * max (intOriented (l 0) (n 0) (h 0) (groupCapacity r ex))
      (intOriented (l 1) (n 1) (h 1) (groupCapacity r ex) + 1) + O 0 % 2) at hbest
  rw [even 0, add_zero] at hbest
  by_cases he : shift % 2 = 0
  · refine ⟨u,v,w, ?_, ?_⟩
    · intro e
      fin_cases e
      · have h0 := And.intro (low 0) (And.intro (mid 0) (high 0))
        rw [flip0 he] at h0
        exact h0
      · have h1 := And.intro (low 1) (And.intro (mid 1) (high 1))
        rw [flip1 he] at h1
        exact h1
    · rw [clip 0,clip 1]
      simpa only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] using hbest
  · let sw (e : Fin 2) : Fin 2 := if e = 0 then 1 else 0
    refine ⟨u ∘ sw,v ∘ sw,w ∘ sw, ?_, ?_⟩
    · intro e
      fin_cases e
      · have h1 := And.intro (low 1) (And.intro (mid 1) (high 1))
        rw [swap1 he] at h1
        exact h1
      · have h0 := And.intro (low 0) (And.intro (mid 0) (high 0))
        rw [swap0 he] at h0
        exact h0
    · change groupedBest M r rows = some
        (2 * max (intAbsolute (u 1) (v 1) (w 1) size (groupCapacity r ex))
          (intAbsolute (u 0) (v 0) (w 0) size (groupCapacity r ex)))
      rw [clip 1,clip 0,max_comm]
      simpa only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] using hbest

/-- The dimension-independent changes of coordinates and pair minima. -/
namespace PairTransport

export _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
  (start groupSize doubled_oriented_pair axisPoint orientedOffset_eq_axis_score
    signedAxisScore_all_one real_clip_transport orientedClip intOriented grid_clip_transport
    opposite pair_minimum_transport pair_minimum_reverse)

end PairTransport


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
