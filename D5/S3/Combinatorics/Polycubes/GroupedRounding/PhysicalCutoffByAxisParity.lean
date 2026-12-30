/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/PhysicalCutoffByAxisParity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/PhysicalCutoffByAxisParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One-sided affine envelopes give uniform cutoffs linear in the bilateral axis count. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisOddOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual

/-! Absolute pair prices give an affine real score and a divided affine grid
score once the radius exceeds the range of their intercepts. -/


namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity.EvenAxisAbsolutePrice
set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

-- The origin changes and pair-minimum transports are dimension-independent.
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.OneExceptionOptima
open ThresholdRelaxedTick.PairBounds
open GroupedRounding.SixAxisAbsolutePairOptima
open private start oriented_offset_as_label_sum groupSize regularValue doubled_oriented_pair
  axisPoint orientedOffset_eq_axis_score signedAxisScore_all_one real_clip_transport orientedClip
  intOriented grid_clip_transport opposite pair_minimum_transport pair_minimum_reverse from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima

private theorem even_axis_height_mod_two {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (odd : r % 2 = 1) (dimension : k % 2 = 0) :
    ∃ shift : ℤ, ∀ i,
      let O := orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
        (groupCapacity r)
      ((O i - O 0 % 2) / 2) % 2 = (((rows i).val.card : ℤ) + shift) % 2 := by
  let cap : ℤ := r / 2
  let S := (rows 0).val
  let out (i : Fin (m+1)) : ℤ := ∑ j ∈ Sᶜ, if j ∈ (rows i).val then 1 else -1
  let O := orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
    (groupCapacity r)
  have kEven : (k : ℤ) % 2 = 0 := by exact_mod_cast dimension
  have point (j : Fin k) : axisPoint S r j = 1 + 2 * cap * (if j ∈ S then 0 else 1) := by
    by_cases h : j ∈ S <;> simp [axisPoint, h, cap]; omega
  have form (i : Fin (m+1)) :
      O i = 2 * ((rows i).val.card : ℤ) - (k : ℤ) + 2 * cap * out i := by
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
      let f (j : Fin k) : ℤ := if j ∈ (rows i).val then 1 else 0
      have eq (j : Fin k) : (if j ∈ (rows i).val then (1 : ℤ) else -1) = 2*f j - 1 := by
        by_cases h : j ∈ (rows i).val <;> simp [f, h]
      simp_rw [out, eq, sum_sub_distrib, ← mul_sum]
      congr 1
      · simp only [f, ← Finset.sum_filter, sum_const, Int.nsmul_eq_mul, mul_one]
        congr 2
      · simp
    rw [split]
    omega
  refine ⟨cap * (Sᶜ.card : ℤ) - ((k : ℤ) / 2), fun i => ?_⟩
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

private theorem even_oriented {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (odd : r % 2 = 1)
    (dimension : k % 2 = 0) (i : Fin (m+1)) :
    (orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
      (groupCapacity r) i) % 2 = 0 := by
  let O := orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
    (groupCapacity r)
  have kEven : (k : ℤ) % 2 = 0 := by exact_mod_cast dimension
  have axis := orientedOffset_eq_axis_score M rows r odd i
  have step : ∀ j : Fin k, (axisPoint (rows 0).val r j) % 2 = 1 := by
    intro j
    by_cases h : j ∈ (rows 0).val
    · simp [axisPoint, h]
    · simpa [axisPoint, h] using (show (r : ℤ) % 2 = 1 by omega)
  have point (j : Fin k) :
      (if j ∈ (rows i).val then (1 : ℤ) else -1) * axisPoint (rows 0).val r j =
      2 * (((if j ∈ (rows i).val then (1 : ℤ) else -1) *
        axisPoint (rows 0).val r j) / 2) + 1 := by
    have hs := step j
    by_cases h : j ∈ (rows i).val <;> simp [h] <;> omega
  change O i = _ at axis
  change O i % 2 = 0
  rw [axis]
  unfold signedAxisScore
  have pointSum (j : Fin k) :
      (if j ∈ (rows i).val then (1 : ℤ) else -1) * axisPoint (rows 0).val r j =
      2 * (((if j ∈ (rows i).val then (1 : ℤ) else -1) *
        axisPoint (rows 0).val r j) / 2) + 1 := point j
  rw [sum_congr rfl (fun j _ => pointSum j), sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

private theorem root_free_real_optimum {k m : ℕ} (dimension : k % 2 = 0)
    (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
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
  have even (i : Fin (m+1)) : O i % 2 = 0 := even_oriented M rows r odd dimension i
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



private def gridPrice {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (ex : ↥(groups M)) (e : ℤ)
    (i j : Fin (m+1)) : ℤ :=
  regularPrice M rows r ex i j - (((rows i).val.card : ℤ)-e)%2 -
    (((rows j).val.card : ℤ)-e)%2

set_option maxHeartbeats 1500000 in
/-- The absolute integer optimum using the two row-cardinality residues. -/
private theorem root_free_integer_optimum {k m : ℕ} (dimension : k % 2 = 0)
    (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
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
  have even (i : Fin (m+1)) : O i % 2 = 0 := even_oriented M rows r odd dimension i
  have ha (i : Fin (m+1)) : (2 : ℤ) * a i = O i := by
    unfold a
    rw [even 0]
    have := even i
    omega
  obtain ⟨shift, residues⟩ := even_axis_height_mod_two M rows r odd dimension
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


end D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity.EvenAxisAbsolutePrice

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.OddRadiusOneExceptionEventual GroupedRounding.OneExceptionOptima
open GroupedRounding.OneExceptionResidueLoss GroupedRounding.SixAxisAbsolutePairOptima
open GroupedRounding.SevenAxisCutoffDetails.SevenExactGap.OddAxisRowParityProbe

-- Floor division by four can be postponed until after choosing the active bound.
private theorem gridClip_eq_div_four (l n h lo cap : ℤ) :
    intAbsolute l n h lo cap =
      (min (2 * n) (min (2 * (l - lo))
        (min (2 * (h + lo) + 4 * cap)
          (l + h - (l - lo) % 2 - (h + lo) % 2)))) / 4 := by
  have hn : n / 2 = (2 * n) / 4 := by omega
  have hl : (l - lo) / 2 = (2 * (l - lo)) / 4 := by omega
  have hh : (h + lo) / 2 + cap = (2 * (h + lo) + 4 * cap) / 4 := by omega
  have hc : ((l - lo) / 2 + (h + lo) / 2) / 2 =
      (l + h - (l - lo) % 2 - (h + lo) % 2) / 4 := by omega
  have div_min (a b : ℤ) : min (a / 4) (b / 4) = min a b / 4 := by
    rcases le_total a b with ab | ba
    · have hd : a / 4 ≤ b / 4 := by omega
      rw [min_eq_left hd, min_eq_left ab]
    · have hd : b / 4 ≤ a / 4 := by omega
      rw [min_eq_right hd, min_eq_right ba]
  unfold intAbsolute
  dsimp only
  rw [hc, hh, hl, hn, div_min, div_min, div_min]

private theorem fixed_index_by_slope {ι : Type} [Fintype ι] [Nonempty ι]
    (slope intercept : ι → ℤ) (width : ℤ) (hw : 0 ≤ width)
    (bounded : ∀ i, 0 ≤ slope i ∧ intercept i ≤ 0 ∧
      (0 < slope i → -width ≤ intercept i)) (maximal : Bool) :
    ∃ i : ι, ∀ (r : ℤ), width ≤ r → ∀ j,
      if maximal then slope j * r + intercept j ≤ slope i * r + intercept i
      else slope i * r + intercept i ≤ slope j * r + intercept j := by
  classical
  let orient (x : ℤ) := if maximal then -x else x
  obtain ⟨i, _, least⟩ := Finset.exists_min_image Finset.univ (orient ∘ slope) Finset.univ_nonempty
  let tied := Finset.univ.filter fun j => slope j = slope i
  have nonempty : tied.Nonempty := ⟨i, by simp [tied]⟩
  obtain ⟨i₀, hi, least_intercept⟩ :=
    Finset.exists_min_image tied (orient ∘ intercept) nonempty
  have same : slope i₀ = slope i := (Finset.mem_filter.mp hi).2
  refine ⟨i₀, fun r hr j => ?_⟩
  have first := least j (Finset.mem_univ j)
  by_cases eq : slope j = slope i
  · have second := least_intercept j (by simp [tied, eq])
    cases maximal <;> simp [orient] at first second ⊢ <;> rw [same, eq] <;> omega
  · have nonneg := hw.trans hr
    cases maximal <;> simp [orient] at first ⊢
    · have step : slope i₀ + 1 ≤ slope j := by omega
      have comparison := mul_le_mul_of_nonneg_right step nonneg
      rw [add_mul, one_mul] at comparison
      have positive : 0 < slope j := by have := (bounded i₀).1; omega
      have lower := (bounded j).2.2 positive
      have upper := (bounded i₀).2.1
      omega
    · have step : slope j + 1 ≤ slope i₀ := by omega
      have comparison := mul_le_mul_of_nonneg_right step nonneg
      rw [add_mul, one_mul] at comparison
      have positive : 0 < slope i₀ := by have := (bounded j).1; omega
      have lower := (bounded i₀).2.2 positive
      have upper := (bounded j).2.1
      omega

private theorem pair_class_fixed_price {m : ℕ} (member : Fin (m + 1) → Bool)
    (left right : Bool) (cost : ℕ → Fin (m + 1) → Fin (m + 1) → ℤ)
    (has_left : ∃ i, member i = left) (has_right : ∃ j, member j = right)
    (width : ℤ)
    (affine : ∀ i j, ∃ slope intercept : ℤ,
      0 ≤ slope ∧ slope - width ≤ intercept ∧ intercept ≤ 0 ∧
      ∀ r, cost r i j = slope * (r : ℤ) + intercept) :
    ∃ slope intercept : ℤ, 0 ≤ slope ∧ slope - width ≤ intercept ∧ intercept ≤ 0 ∧
      ∀ r : ℕ, width ≤ (r : ℤ) →
        IsLeast (pairCostsWithBits (fun i j => (cost r i j : ℝ)) member left right)
          ((slope * (r : ℤ) + intercept : ℤ) : ℝ) := by
  classical
  obtain ⟨i, hi⟩ := has_left
  obtain ⟨j, hj⟩ := has_right
  let P := {p : Fin (m + 1) × Fin (m + 1) // member p.1 = left ∧ member p.2 = right}
  let _ : Nonempty P := ⟨⟨(i, j), hi, hj⟩⟩
  choose a b nonneg lower upper form using affine
  have hw : 0 ≤ width := by have := nonneg i j; have := lower i j; have := upper i j; omega
  obtain ⟨p, least⟩ := fixed_index_by_slope
    (fun p : P => a p.val.1 p.val.2) (fun p : P => b p.val.1 p.val.2) width hw
    (fun p => ⟨nonneg _ _, upper _ _, fun _ => by have := lower p.val.1 p.val.2; omega⟩) false
  refine ⟨a p.val.1 p.val.2, b p.val.1 p.val.2, nonneg _ _, lower _ _, upper _ _, ?_⟩
  intro r hr
  constructor
  · refine ⟨p.val.1, p.val.2, p.property.1, p.property.2, ?_⟩
    dsimp only
    rw [form]
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    dsimp only
    rw [form u v]
    exact_mod_cast least (r : ℤ) hr ⟨(u, v), hu, hv⟩

private theorem pair_price_coefficients {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M)) (i j : Fin (m + 1)) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ (k : ℤ) - (axesAt M ex.val).card ∧
      ∀ r : ℕ, regularPrice M rows r ex i j = a * (r : ℤ) - b := by
  classical
  let G := {g : ↥(groups M) // g ≠ ex}
  let n (g : ↥(groups M)) : ℤ := (axesAt M g.val).card
  let aTerm (g : G) : ℤ :=
    if groupMember rows i g.val && groupMember rows j g.val then n g.val else 0
  let bTerm (g : G) : ℤ :=
    if !groupMember rows i g.val && !groupMember rows j g.val then n g.val else 0
  have sum_all : (∑ g : ↥(groups M), n g) = (k : ℤ) := by
    unfold n
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ g : ↥(groups M), (axesAt M g.val).card) = k by
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach (groups M) (fun W => (axesAt M W).card)).trans (sum_axesAt M))
  have split : (∑ g : ↥(groups M), n g) = (∑ g : G, n g.val) + n ex := by
    rw [← sum_erase_add _ _ (mem_univ ex)]
    congr 1
    exact sum_subtype (univ.erase ex) (p := fun g => g ≠ ex)
      (F := inferInstanceAs (Fintype G)) (by simp) n
  have priceTerm (g : G) (r : ℕ) :
      n g.val * (if groupMember rows i g.val && groupMember rows j g.val then (r : ℤ)
        else if !groupMember rows i g.val && !groupMember rows j g.val then -1 else 0) =
      aTerm g * r - bTerm g := by
    cases hi : groupMember rows i g.val <;> cases hj : groupMember rows j g.val <;>
      simp [aTerm, bTerm, hi, hj]
  refine ⟨∑ g : G, aTerm g, ∑ g : G, bTerm g, ?_, ?_, ?_, ?_⟩
  · apply sum_nonneg
    intro g _
    unfold aTerm
    split <;> positivity
  · apply sum_nonneg
    intro g _
    unfold bTerm
    split <;> positivity
  · rw [← sum_add_distrib]
    have bound : (∑ g : G, (aTerm g + bTerm g)) ≤ (∑ g : G, n g.val) := by
      apply sum_le_sum
      intro g _
      cases hi : groupMember rows i g.val <;> cases hj : groupMember rows j g.val <;>
        simp [aTerm, bTerm, hi, hj, n]
    have size : n ex = (axesAt M ex.val).card := rfl
    omega
  · intro r
    unfold regularPrice
    change (∑ g : G, n g.val * _) = _
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl (fun g _ => priceTerm g r)

-- On odd radii the remainders in the fourth bound are fixed.
private theorem grid_numerator_intercepts
    (k s loss al bl an bn ah bh : ℤ)
    (hs : 1 ≤ s)
    (hl : 0 ≤ al ∧ al - (k - s + loss) ≤ bl ∧ bl ≤ 0)
    (hn : 0 ≤ an ∧ an - (k - s + loss) ≤ bn ∧ bn ≤ 0)
    (hh : 0 ≤ ah ∧ ah - (k - s + loss) ≤ bh ∧ bh ≤ 0) :
    let a : Fin 4 → ℤ := ![2 * an, 2 * al, 2 * (ah + s), al + ah]
    let b : Fin 4 → ℤ := ![2 * bn, 2 * (bl - s), 2 * bh,
      bl + bh - (al + bl - s) % 2 - (ah + bh + s) % 2]
    (∀ i, 0 ≤ a i ∧ b i ≤ 0 ∧ (0 < a i → -(2 * k + 2 * loss - 1) ≤ b i)) ∧
      ∀ r : ℤ, r % 2 = 1 →
        let L := al * r + bl
        let N := an * r + bn
        let H := ah * r + bh
        let numer : Fin 4 → ℤ := ![2 * N, 2 * (L - s), 2 * (H + s * r),
          L + H - (L - s) % 2 - (H + s) % 2]
        ∀ i, numer i = a i * r + b i := by
  intro a b
  constructor
  · intro i
    fin_cases i <;> dsimp [a, b] <;> omega
  · intro r odd L N H numer i
    have term_mod (u v : ℤ) : (u * r + v) % 2 = (u + v) % 2 := by
      rw [Int.add_emod, Int.mul_emod, odd]
      simp only [mul_one, Int.emod_emod]
      exact (Int.add_emod _ _ _).symm
    have low : (L - s) % 2 = (al + bl - s) % 2 := by
      dsimp [L]
      rw [sub_eq_add_neg, add_assoc, term_mod, ← add_assoc, ← sub_eq_add_neg]
    have high : (H + s) % 2 = (ah + bh + s) % 2 := by
      dsimp [H]
      rw [add_assoc, term_mod, ← add_assoc]
    fin_cases i <;> dsimp [numer, a, b]
    · dsimp [N]; ring
    · dsimp [L]; ring
    · dsimp [H]; ring
    · rw [low, high]
      dsimp [L, H]
      ring

private theorem bounded_gap_affine_step (a b c d p r : ℤ)
    (near : |((a * r + b : ℤ) : ℝ) / 2 - ((2 * ((c * r + d) / 4) + p : ℤ) : ℝ)| ≤ 3)
    (far : |((a * (r + 16) + b : ℤ) : ℝ) / 2 -
      ((2 * ((c * (r + 16) + d) / 4) + p : ℤ) : ℝ)| ≤ 3) :
    ((a * (r + 4) + b : ℤ) : ℝ) / 2 -
      ((2 * ((c * (r + 4) + d) / 4) + p : ℤ) : ℝ) =
    ((a * r + b : ℤ) : ℝ) / 2 - ((2 * ((c * r + d) / 4) + p : ℤ) : ℝ) := by
  let R (r : ℤ) : ℝ := ((a * r + b : ℤ) : ℝ) / 2
  let G (r : ℤ) : ℝ := ((2 * ((c * r + d) / 4) + p : ℤ) : ℝ)
  have stepR (t : ℤ) : R (r + 4 * t) = R r + ((2 * (a * t) : ℤ) : ℝ) := by
    unfold R
    push_cast
    ring
  have stepG (t : ℤ) : G (r + 4 * t) = G r + ((2 * (c * t) : ℤ) : ℝ) := by
    have num : c * (r + 4 * t) + d = c * r + d + 4 * (c * t) := by ring
    have quotient : (c * r + d + 4 * (c * t)) / 4 =
        (c * r + d) / 4 + c * t := by omega
    unfold G
    rw [num, quotient]
    push_cast
    ring
  change |R r - G r| ≤ 3 at near
  change |R (r + 16) - G (r + 16)| ≤ 3 at far
  have stepR4 := stepR 4
  have stepG4 := stepG 4
  norm_num at stepR4 stepG4
  obtain ⟨lower₀, upper₀⟩ := abs_le.mp near
  obtain ⟨lower₄, upper₄⟩ := abs_le.mp far
  rw [stepR4, stepG4] at lower₄ upper₄
  have delta : (-6 : ℝ) ≤ 8 * ((a : ℝ) - c) ∧ 8 * ((a : ℝ) - c) ≤ 6 := by
    constructor <;> linarith
  have lo : (-6 : ℤ) ≤ 8 * (a - c) := by exact_mod_cast delta.1
  have hi : 8 * (a - c) ≤ (6 : ℤ) := by exact_mod_cast delta.2
  have eq : a = c := by omega
  change R (r + 4) - G (r + 4) = R r - G r
  have stepR1 := stepR 1
  have stepG1 := stepG 1
  norm_num at stepR1 stepG1
  rw [stepR1, stepG1, eq]
  ring

private theorem fixed_odd_grid_price {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M)) (e : ℤ)
    (left right : Bool) (has_left : ∃ i, groupMember rows i ex = left)
    (has_right : ∃ j, groupMember rows j ex = right) :
    let g : ℤ := (k : ℤ) - (axesAt M ex.val).card
    ∃ slope intercept : ℤ, 0 ≤ slope ∧ slope - (g + 3) ≤ intercept ∧ intercept ≤ 0 ∧
      ∀ r : ℕ, g + 3 ≤ (r : ℤ) →
        IsLeast (pairCostsWithBits (fun i j => (oddGridPrice M rows r ex e i j : ℝ))
          (fun i => groupMember rows i ex) left right)
          ((slope * (r : ℤ) + intercept : ℤ) : ℝ) := by
  intro g
  apply pair_class_fixed_price _ left right _ has_left has_right (g + 3)
  intro i j
  obtain ⟨a, b, ha, hb, htot, form⟩ := pair_price_coefficients M rows ex i j
  let d : ℤ := (((rows i).val.card : ℤ) - e) % 2 +
    (((rows j).val.card : ℤ) - e) % 2 + 1
  have hd : 1 ≤ d ∧ d ≤ 3 := by dsimp [d]; omega
  change a + b ≤ g at htot
  refine ⟨a, -b - d, ha, by omega, by omega, fun r => ?_⟩
  unfold oddGridPrice
  rw [form r]
  dsimp [d]
  ring

private theorem fixed_regular_price {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M))
    (left right : Bool) (has_left : ∃ i, groupMember rows i ex = left)
    (has_right : ∃ j, groupMember rows j ex = right) :
    let g : ℤ := (k : ℤ) - (axesAt M ex.val).card
    ∃ slope intercept : ℤ, 0 ≤ slope ∧ slope - g ≤ intercept ∧ intercept ≤ 0 ∧
      ∀ r : ℕ, g ≤ (r : ℤ) →
        IsLeast (pairCostsWithBits (fun i j => (regularPrice M rows r ex i j : ℝ))
          (fun i => groupMember rows i ex) left right)
          ((slope * (r : ℤ) + intercept : ℤ) : ℝ) := by
  intro g
  apply pair_class_fixed_price _ left right _ has_left has_right g
  intro i j
  obtain ⟨a, b, ha, hb, htot, form⟩ := pair_price_coefficients M rows ex i j
  change a + b ≤ g at htot
  exact ⟨a, -b, ha, by omega, by omega, fun r => by rw [form r]; ring⟩

private theorem true_and_false {m : ℕ} (u : Fin (m + 1) → Bool)
    (varies : ∃ i, u i ≠ u 0) :
    (∃ i, u i = false) ∧ (∃ i, u i = true) := by
  obtain ⟨i, hi⟩ := varies
  cases hz : u 0 <;> cases hj : u i <;> simp_all
  · exact ⟨⟨0, hz⟩, ⟨i, hj⟩⟩
  · exact ⟨⟨i, hj⟩, ⟨0, hz⟩⟩

private theorem exception_size_pos {k : ℕ} (M : Finset (Finset (Fin k))) (ex : ↥(groups M)) :
    (1 : ℤ) ≤ (axesAt M ex.val).card := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ex.property
  have mem : i ∈ axesAt M ex.val := mem_filter.mpr ⟨mem_univ i, hi⟩
  have positive := Finset.card_pos.mpr ⟨i, mem⟩
  omega

private theorem minimum_four {f : Fin 4 → ℤ} (i : Fin 4) (least : ∀ j, f i ≤ f j) :
    min (f 0) (min (f 1) (min (f 2) (f 3))) = f i := by
  apply le_antisymm
  · simp only [min_le_iff]
    fin_cases i
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inr (Or.inr (Or.inl le_rfl))
    · exact Or.inr (Or.inr (Or.inr le_rfl))
  · simp only [le_min_iff]
    exact ⟨least 0, least 1, least 2, least 3⟩

private theorem grid_layer_tail
    (k s loss al bl an bn ah bh : ℤ)
    (hs : 1 ≤ s)
    (hl : 0 ≤ al ∧ al - (k - s + loss) ≤ bl ∧ bl ≤ 0)
    (hn : 0 ≤ an ∧ an - (k - s + loss) ≤ bn ∧ bn ≤ 0)
    (hh : 0 ≤ ah ∧ ah - (k - s + loss) ≤ bh ∧ bh ≤ 0) :
    ∃ a b : ℤ, 0 ≤ a ∧ b ≤ 0 ∧ (0 < a → -(2 * k + 2 * loss - 1) ≤ b) ∧
      ∀ r : ℕ, 2 * k + 2 * loss - 1 ≤ (r : ℤ) → r % 2 = 1 →
        intAbsolute (al * r + bl) (an * r + bn) (ah * r + bh) s
          (s * ((r / 2 : ℕ) : ℤ)) = (a * r + b) / 4 := by
  let A : Fin 4 → ℤ := ![2 * an, 2 * al, 2 * (ah + s), al + ah]
  let B : Fin 4 → ℤ := ![2 * bn, 2 * (bl - s), 2 * bh,
    bl + bh - (al + bl - s) % 2 - (ah + bh + s) % 2]
  obtain ⟨bounds, numerator⟩ := grid_numerator_intercepts k s loss al bl an bn ah bh hs hl hn hh
  change ∀ i, 0 ≤ A i ∧ B i ≤ 0 ∧ (0 < A i → -(2 * k + 2 * loss - 1) ≤ B i) at bounds
  obtain ⟨i, min_at⟩ := fixed_index_by_slope A B (2 * k + 2 * loss - 1) (by omega) bounds false
  refine ⟨A i, B i, (bounds i).1, (bounds i).2.1, (bounds i).2.2, ?_⟩
  intro r hr odd
  let L := al * (r : ℤ) + bl
  let N := an * (r : ℤ) + bn
  let H := ah * (r : ℤ) + bh
  let f : Fin 4 → ℤ := ![2 * N, 2 * (L - s), 2 * (H + s * r),
    L + H - (L - s) % 2 - (H + s) % 2]
  have forms : ∀ j, f j = A j * r + B j := numerator r (by omega)
  have least : ∀ j, f i ≤ f j := by
    intro j
    rw [forms, forms]
    exact min_at r hr j
  have min_eq := minimum_four i least
  have high : 2 * (H + s) + 4 * (s * ((r / 2 : ℕ) : ℤ)) = 2 * (H + s * r) := by
    have r_eq : (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) + 1 := by omega
    linear_combination -2 * s * r_eq
  change intAbsolute L N H s (s * ((r / 2 : ℕ) : ℤ)) = _
  rw [gridClip_eq_div_four, high]
  change min (f 0) (min (f 1) (min (f 2) (f 3))) / 4 = _
  rw [min_eq, forms]

private theorem real_layer_tail
    (k s al bl an bn ah bh : ℤ)
    (hk : 0 ≤ k) (hs : 1 ≤ s)
    (hl : 0 ≤ al ∧ al - (k - s) ≤ bl ∧ bl ≤ 0)
    (hn : 0 ≤ an ∧ an - (k - s) ≤ bn ∧ bn ≤ 0)
    (hh : 0 ≤ ah ∧ ah - (k - s) ≤ bh ∧ bh ≤ 0) :
    ∃ a b : ℤ, ∀ r : ℕ, 2 * k + 3 ≤ (r : ℤ) →
      absoluteClip ((al * r + bl : ℤ) : ℝ) ((an * r + bn : ℤ) : ℝ)
        ((ah * r + bh : ℤ) : ℝ) (s : ℝ) ((s * r : ℤ) : ℝ) =
      ((a * r + b : ℤ) : ℝ) / 2 := by
  let A : Fin 4 → ℤ := ![2 * an, 2 * al, 2 * (ah + s), al + ah]
  let B : Fin 4 → ℤ := ![2 * bn, 2 * (bl - s), 2 * bh, bl + bh]
  have bounds : ∀ i, 0 ≤ A i ∧ B i ≤ 0 ∧ (0 < A i → -(2*k+3) ≤ B i) := by
    intro i
    fin_cases i <;> dsimp [A, B] <;> omega
  obtain ⟨i, min_at⟩ := fixed_index_by_slope A B (2 * k + 3) (by omega) bounds false
  refine ⟨A i, B i, ?_⟩
  intro r hr
  let L := al * (r : ℤ) + bl
  let N := an * (r : ℤ) + bn
  let H := ah * (r : ℤ) + bh
  let f : Fin 4 → ℤ := ![2 * N, 2 * (L - s), 2 * (H + s * r), L + H]
  have forms (j : Fin 4) : f j = A j * r + B j := by
    fin_cases j <;> dsimp [f, A, B, L, N, H] <;> ring
  have least (j : Fin 4) : f i ≤ f j := by
    rw [forms, forms]
    exact min_at r hr j
  have min_eq := minimum_four i least
  rw [← forms, ← min_eq]
  simp only [Int.cast_min]
  rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2),
    ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2),
    ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  unfold absoluteClip
  congr 1
  · change (N : ℝ) = ((2 * N : ℤ) : ℝ) / 2
    push_cast
    ring
  · change min ((L : ℝ) - s) (min ((H : ℝ) + ((s * r : ℤ) : ℝ))
        (((L : ℝ) + H)/2)) =
      min (((2 * (L - s) : ℤ) : ℝ)/2)
        (min (((2 * (H + s * r) : ℤ) : ℝ)/2) (((L + H : ℤ) : ℝ)/2))
    push_cast
    congr 1
    · ring
    · congr 1
      ring
private theorem odd_real_score_tail {k m : ℕ} (dim : k % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    ∃ a b : ℤ, ∀ r : ℕ, 2 * k + 5 ≤ r → r % 2 = 1 →
      sSup (realScores M r rows) = ((a * r + b : ℤ) : ℝ) / 2 := by
  let s : ℤ := (axesAt M ex.val).card
  have hs : 1 ≤ s := exception_size_pos M ex
  obtain ⟨no, yes⟩ := true_and_false (fun i => groupMember rows i ex) varies
  obtain ⟨al, bl, hal, hbl, bl₀, lo⟩ := fixed_regular_price M rows ex false false no no
  obtain ⟨an, bn, han, hbn, bn₀, mid⟩ := fixed_regular_price M rows ex false true no yes
  obtain ⟨ah, bh, hah, hbh, bh₀, hi⟩ := fixed_regular_price M rows ex true true yes yes
  obtain ⟨a, b, envelope⟩ := real_layer_tail (k : ℤ) s al bl an bn ah bh
    (Int.natCast_nonneg k) hs ⟨hal, hbl, bl₀⟩ ⟨han, hbn, bn₀⟩ ⟨hah, hbh, bh₀⟩
  refine ⟨a, b, fun r hr odd => ?_⟩
  have hr' : 2 * (k : ℤ) + 5 ≤ (r : ℤ) := by exact_mod_cast hr
  have enough : (k : ℤ) - s ≤ (r : ℤ) := by omega
  obtain ⟨l, n, h, low, middle, high, best⟩ :=
    odd_axis_real_optimum dim M rows r odd ex regular varies
  rw [best.csSup_eq, low.unique (lo r enough), middle.unique (mid r enough),
    high.unique (hi r enough)]
  simpa only [s, Int.cast_mul, Int.cast_natCast] using envelope r (by omega)

private theorem odd_grid_score_tail {k m : ℕ} (dim : k % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M))
    (complete : Function.Surjective rows)
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    ∃ a b : ℤ, ∀ r : ℕ, 2 * k + 5 ≤ r → r % 2 = 1 →
      groupedBest M r rows = some (2 * ((a * r + b) / 4) + 1) := by
  let s : ℤ := (axesAt M ex.val).card
  have hs : 1 ≤ s := exception_size_pos M ex
  obtain ⟨no, yes⟩ := true_and_false (fun i => groupMember rows i ex) varies
  choose al bl hal hbl bl₀ lo using fun e : Fin 2 =>
    fixed_odd_grid_price M rows ex (e.val : ℤ) false false no no
  choose an bn han hbn bn₀ mid using fun e : Fin 2 =>
    fixed_odd_grid_price M rows ex (e.val : ℤ) false true no yes
  choose ah bh hah hbh bh₀ hi using fun e : Fin 2 =>
    fixed_odd_grid_price M rows ex (e.val : ℤ) true true yes yes
  choose a b halayer hblayer₀ hblayer layer using fun e : Fin 2 =>
    grid_layer_tail (k : ℤ) s 3 (al e) (bl e) (an e) (bn e) (ah e) (bh e)
      hs ⟨hal e, hbl e, bl₀ e⟩ ⟨han e, hbn e, bn₀ e⟩
      ⟨hah e, hbh e, bh₀ e⟩
  obtain ⟨active, greatest⟩ := fixed_index_by_slope a b (2 * (k : ℤ) + 5) (by positivity)
    (fun e => ⟨halayer e, hblayer₀ e, fun pos => by have h := hblayer e pos; omega⟩) true
  refine ⟨a active, b active, fun r hr odd => ?_⟩
  have hr' : 2 * (k : ℤ) + 5 ≤ (r : ℤ) := by exact_mod_cast hr
  have enough : (k : ℤ) - s + 3 ≤ (r : ℤ) := by omega
  obtain ⟨l, n, h, prices, score⟩ :=
    odd_axis_integer_optimum dim M rows r odd complete ex regular varies
  have l_eq (e) : l e = al e * (r : ℤ) + bl e := by
    exact_mod_cast (prices e).1.unique (lo e r enough)
  have n_eq (e) : n e = an e * (r : ℤ) + bn e := by
    exact_mod_cast (prices e).2.1.unique (mid e r enough)
  have h_eq (e) : h e = ah e * (r : ℤ) + bh e := by
    exact_mod_cast (prices e).2.2.unique (hi e r enough)
  have cap : groupCapacity r ex = s * ((r / 2 : ℕ) : ℤ) := by
    simp [groupCapacity, s]
  have layer_eq (e : Fin 2) :
      intAbsolute (l e) (n e) (h e) s (groupCapacity r ex) =
        (a e * r + b e) / 4 := by
    rw [l_eq, n_eq, h_eq, cap]
    exact layer e r (by omega) odd
  change groupedBest M r rows =
    some (2 * max (intAbsolute (l 0) (n 0) (h 0) s (groupCapacity r ex))
      (intAbsolute (l 1) (n 1) (h 1) s (groupCapacity r ex)) + 1) at score
  rw [score, layer_eq, layer_eq]
  have le_active (e : Fin 2) : (a e * (r : ℤ) + b e) / 4 ≤
      (a active * (r : ℤ) + b active) / 4 := by
    have comparison : a e * (r : ℤ) + b e ≤ a active * (r : ℤ) + b active :=
      greatest r hr' e
    omega
  have max_eq : max ((a 0 * r + b 0) / 4) ((a 1 * r + b 1) / 4) =
      (a active * r + b active) / 4 := by
    apply le_antisymm
    · exact max_le (le_active 0) (le_active 1)
    · fin_cases active
      · exact le_max_left _ _
      · exact le_max_right _ _
  rw [max_eq]

private theorem odd_axis_cutoff (k : ℕ) (dim : k % 2 = 1) :
    PhysicalCutoff k (2 * k + 5) := by
  apply (uniform_physical_cutoff_iff_finite_window k (2*k+5)).2
  intro M m rows ex _ _ _ bij regular varies r lower _ odd
  obtain ⟨a, b, real⟩ := odd_real_score_tail dim M rows ex regular varies
  obtain ⟨c, d, grid⟩ := odd_grid_score_tail dim M rows ex bij.surjective regular varies
  have bounded (t : ℕ) (ht : 2 * k + 5 ≤ t) (ot : t % 2 = 1) :
      |((a * t + b : ℤ) : ℝ) / 2 - ((2 * ((c * t + d) / 4) + 1 : ℤ) : ℝ)| ≤ 3 := by
    let score : ℤ := 2 * ((c * t + d) / 4) + 1
    obtain ⟨_, _, _, _, _, _, best⟩ :=
      grouped_real_optimum_one_exception (r := t) M rows ex regular varies
    have grid_ok : achieves (groupedBest M t rows) score := ⟨score, grid t ht ot, le_rfl⟩
    have bound := best.2 (grid_threshold_real M rows t bij.surjective score grid_ok)
    obtain ⟨p, ⟨value, hvalue, hp⟩, hlower, _⟩ :=
      single_exception_residue_loss M rows bij.surjective ex regular _ best.1
    have hval : value = score := Option.some.inj (hvalue.symm.trans (grid t ht ot))
    subst value
    have hp' : (p : ℝ) ≤ (score : ℝ) := by exact_mod_cast hp
    have real_eq := best.csSup_eq.symm.trans (real t ht ot)
    rw [real_eq] at bound hlower
    change |_ - (score : ℝ)| ≤ 3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have step := bounded_gap_affine_step a b c d 1 r (bounded r lower odd)
    (by
      have tail := bounded (r + 16) (by omega) (by omega)
      simpa only [Nat.cast_add, Nat.cast_ofNat] using tail)
  unfold floorGap
  rw [real (r + 4) (by omega) (by omega), real r lower odd,
    grid (r + 4) (by omega) (by omega), grid r lower odd]
  simp only [Option.getD_some, Nat.cast_add, Nat.cast_ofNat]
  rw [step]

private theorem fixed_even_grid_price {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M)) (e : ℤ)
    (left right : Bool) (has_left : ∃ i, groupMember rows i ex = left)
    (has_right : ∃ j, groupMember rows j ex = right) :
    let g : ℤ := (k : ℤ) - (axesAt M ex.val).card
    ∃ slope intercept : ℤ, 0 ≤ slope ∧ slope - (g + 2) ≤ intercept ∧ intercept ≤ 0 ∧
      ∀ r : ℕ, g + 2 ≤ (r : ℤ) →
        IsLeast (pairCostsWithBits (fun i j => (EvenAxisAbsolutePrice.gridPrice M rows r ex e i j : ℝ))
          (fun i => groupMember rows i ex) left right)
          ((slope * (r : ℤ) + intercept : ℤ) : ℝ) := by
  intro g
  apply pair_class_fixed_price _ left right _ has_left has_right (g + 2)
  intro i j
  obtain ⟨a, b, ha, hb, htot, form⟩ := pair_price_coefficients M rows ex i j
  let d : ℤ := (((rows i).val.card : ℤ) - e) % 2 +
    (((rows j).val.card : ℤ) - e) % 2
  have hd : 0 ≤ d ∧ d ≤ 2 := by dsimp [d]; omega
  change a + b ≤ g at htot
  refine ⟨a, -b - d, ha, by omega, by omega, fun r => ?_⟩
  unfold EvenAxisAbsolutePrice.gridPrice
  rw [form r]
  dsimp [d]
  ring

private theorem even_real_score_tail {k m : ℕ} (dim : k % 2 = 0)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    ∃ a b : ℤ, ∀ r : ℕ, 2 * k + 3 ≤ r → r % 2 = 1 →
      sSup (realScores M r rows) = ((a * r + b : ℤ) : ℝ) / 2 := by
  let s : ℤ := (axesAt M ex.val).card
  have hs : 1 ≤ s := exception_size_pos M ex
  obtain ⟨no, yes⟩ := true_and_false (fun i => groupMember rows i ex) varies
  obtain ⟨al, bl, hal, hbl, bl₀, lo⟩ := fixed_regular_price M rows ex false false no no
  obtain ⟨an, bn, han, hbn, bn₀, mid⟩ := fixed_regular_price M rows ex false true no yes
  obtain ⟨ah, bh, hah, hbh, bh₀, hi⟩ := fixed_regular_price M rows ex true true yes yes
  obtain ⟨a, b, envelope⟩ := real_layer_tail (k : ℤ) s al bl an bn ah bh
    (Int.natCast_nonneg k) hs ⟨hal, hbl, bl₀⟩ ⟨han, hbn, bn₀⟩ ⟨hah, hbh, bh₀⟩
  refine ⟨a, b, fun r hr odd => ?_⟩
  have hr' : 2 * (k : ℤ) + 3 ≤ (r : ℤ) := by exact_mod_cast hr
  have enough : (k : ℤ) - s ≤ (r : ℤ) := by omega
  obtain ⟨l, n, h, low, middle, high, best⟩ :=
    EvenAxisAbsolutePrice.root_free_real_optimum dim M rows r odd ex regular varies
  rw [best.csSup_eq, low.unique (lo r enough), middle.unique (mid r enough),
    high.unique (hi r enough)]
  simpa only [s, Int.cast_mul, Int.cast_natCast, absoluteClip] using envelope r hr'

private theorem even_grid_score_tail {k m : ℕ} (dim : k % 2 = 0)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (ex : ↥(groups M))
    (complete : Function.Surjective rows)
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    ∃ a b : ℤ, ∀ r : ℕ, 2 * k + 3 ≤ r → r % 2 = 1 →
      groupedBest M r rows = some (2 * ((a * r + b) / 4)) := by
  let s : ℤ := (axesAt M ex.val).card
  have hs : 1 ≤ s := exception_size_pos M ex
  obtain ⟨no, yes⟩ := true_and_false (fun i => groupMember rows i ex) varies
  choose al bl hal hbl bl₀ lo using fun e : Fin 2 =>
    fixed_even_grid_price M rows ex (e.val : ℤ) false false no no
  choose an bn han hbn bn₀ mid using fun e : Fin 2 =>
    fixed_even_grid_price M rows ex (e.val : ℤ) false true no yes
  choose ah bh hah hbh bh₀ hi using fun e : Fin 2 =>
    fixed_even_grid_price M rows ex (e.val : ℤ) true true yes yes
  choose a b halayer hblayer₀ hblayer layer using fun e : Fin 2 =>
    grid_layer_tail (k : ℤ) s 2 (al e) (bl e) (an e) (bn e) (ah e) (bh e)
      hs ⟨hal e, hbl e, bl₀ e⟩ ⟨han e, hbn e, bn₀ e⟩
      ⟨hah e, hbh e, bh₀ e⟩
  obtain ⟨active, greatest⟩ := fixed_index_by_slope a b (2 * (k : ℤ) + 3) (by positivity)
    (fun e => ⟨halayer e, hblayer₀ e, fun pos => by have h := hblayer e pos; omega⟩) true
  refine ⟨a active, b active, fun r hr odd => ?_⟩
  have hr' : 2 * (k : ℤ) + 3 ≤ (r : ℤ) := by exact_mod_cast hr
  have enough : (k : ℤ) - s + 2 ≤ (r : ℤ) := by omega
  obtain ⟨l, n, h, prices, score⟩ :=
    EvenAxisAbsolutePrice.root_free_integer_optimum dim M rows r odd complete ex regular varies
  have l_eq (e) : l e = al e * (r : ℤ) + bl e := by
    exact_mod_cast (prices e).1.unique (lo e r enough)
  have n_eq (e) : n e = an e * (r : ℤ) + bn e := by
    exact_mod_cast (prices e).2.1.unique (mid e r enough)
  have h_eq (e) : h e = ah e * (r : ℤ) + bh e := by
    exact_mod_cast (prices e).2.2.unique (hi e r enough)
  have cap : groupCapacity r ex = s * ((r / 2 : ℕ) : ℤ) := by
    simp [groupCapacity, s]
  have layer_eq (e : Fin 2) :
      intAbsolute (l e) (n e) (h e) s (groupCapacity r ex) =
        (a e * r + b e) / 4 := by
    rw [l_eq, n_eq, h_eq, cap]
    exact layer e r (by omega) odd
  change groupedBest M r rows =
    some (2 * max (intAbsolute (l 0) (n 0) (h 0) s (groupCapacity r ex))
      (intAbsolute (l 1) (n 1) (h 1) s (groupCapacity r ex))) at score
  rw [score, layer_eq, layer_eq]
  have le_active (e : Fin 2) : (a e * (r : ℤ) + b e) / 4 ≤
      (a active * (r : ℤ) + b active) / 4 := by
    have comparison : a e * (r : ℤ) + b e ≤ a active * (r : ℤ) + b active :=
      greatest r hr' e
    omega
  have max_eq : max ((a 0 * r + b 0) / 4) ((a 1 * r + b 1) / 4) =
      (a active * r + b active) / 4 := by
    apply le_antisymm
    · exact max_le (le_active 0) (le_active 1)
    · fin_cases active
      · exact le_max_left _ _
      · exact le_max_right _ _
  rw [max_eq]

private theorem even_axis_cutoff (k : ℕ) (dim : k % 2 = 0) :
    PhysicalCutoff k (2 * k + 3) := by
  apply (uniform_physical_cutoff_iff_finite_window k (2*k+3)).2
  intro M m rows ex _ _ _ bij regular varies r lower _ odd
  obtain ⟨a, b, real⟩ := even_real_score_tail dim M rows ex regular varies
  obtain ⟨c, d, grid⟩ := even_grid_score_tail dim M rows ex bij.surjective regular varies
  have bounded (t : ℕ) (ht : 2 * k + 3 ≤ t) (ot : t % 2 = 1) :
      |((a * t + b : ℤ) : ℝ) / 2 - ((2 * ((c * t + d) / 4) : ℤ) : ℝ)| ≤ 3 := by
    let score : ℤ := 2 * ((c * t + d) / 4)
    obtain ⟨_, _, _, _, _, _, best⟩ :=
      grouped_real_optimum_one_exception (r := t) M rows ex regular varies
    have grid_ok : achieves (groupedBest M t rows) score := ⟨score, grid t ht ot, le_rfl⟩
    have bound := best.2 (grid_threshold_real M rows t bij.surjective score grid_ok)
    obtain ⟨p, ⟨value, hvalue, hp⟩, hlower, _⟩ :=
      single_exception_residue_loss M rows bij.surjective ex regular _ best.1
    have hval : value = score := Option.some.inj (hvalue.symm.trans (grid t ht ot))
    subst value
    have hp' : (p : ℝ) ≤ (score : ℝ) := by exact_mod_cast hp
    have real_eq := best.csSup_eq.symm.trans (real t ht ot)
    rw [real_eq] at bound hlower
    change |_ - (score : ℝ)| ≤ 3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have step := bounded_gap_affine_step a b c d 0 r (by simpa only [add_zero] using bounded r lower odd)
    (by
      have tail := bounded (r + 16) (by omega) (by omega)
      simpa only [Nat.cast_add, Nat.cast_ofNat, add_zero] using tail)
  simp only [add_zero] at step
  unfold floorGap
  rw [real (r + 4) (by omega) (by omega), real r lower odd,
    grid (r + 4) (by omega) (by omega), grid r lower odd]
  simp only [Option.getD_some, Nat.cast_add, Nat.cast_ofNat]
  rw [step]



/-- Twice the bilateral axis count plus two in even dimension and plus four in odd dimension
is a sufficient uniform cutoff. -/
theorem physical_cutoff_by_axis_parity (k : ℕ) :
    PhysicalCutoff k (2 * k + 2 + 2 * (k % 2)) := by
  have lower_even {axis c : ℕ} (even : c % 2 = 0) (valid : PhysicalCutoff axis (c + 1)) :
      PhysicalCutoff axis c := by
    intro dim L R D e M m rows ex feasible hk cover complete regular varies r hr odd t1 t2 first next
    exact valid dim L R D e M m rows ex feasible hk cover complete regular varies
      r (by omega) odd t1 t2 first next
  by_cases odd : k % 2 = 1
  · rw [show 2 * k + 2 + 2 * (k % 2) = 2 * k + 4 by omega]
    exact lower_even (by omega) (odd_axis_cutoff k odd)
  · rw [show 2 * k + 2 + 2 * (k % 2) = 2 * k + 2 by omega]
    exact lower_even (by omega) (even_axis_cutoff k (by omega))

end D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity
