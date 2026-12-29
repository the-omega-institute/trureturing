/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisOddOptima
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For odd axis counts, two row-cardinality residues determine the integer optimum. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic
import Batteries.Tactic.OpenPrivate

/-! For odd axis counts, two row-cardinality residues determine the integer optimum. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenExactGap

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

namespace OddAxisRowParityProbe

open private axisPoint orientedOffset_eq_axis_score from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
open GroupedRounding.FourAxisOddRadiusOnset
open GroupedRounding.OneExceptionOptima GroupedRounding.SixAxisAbsolutePairOptima
open ThresholdRelaxedTick.PairBounds

open private groupSize start doubled_oriented_pair orientedClip intOriented opposite
  pair_minimum_transport pair_minimum_reverse real_clip_transport grid_clip_transport from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima


theorem normalized_odd_row_residue {k : ℕ} (x : Fin k → ℤ) (s : Finset (Fin k))
    (odd : ∀ i, x i % 2 = 1) (odd_dimension : k % 2 = 1) :
    let total := ∑ j, x j
    let offset := 2 * (∑ j ∈ s, x j) - total
    offset % 2 = 1 ∧
      ((offset - 1) / 2) % 2 = ((s.card : ℤ) - (total + 1) / 2) % 2 := by
  intro total offset
  have unpack (t : Finset (Fin k)) :
      (∑ i ∈ t, x i) = 2 * (∑ i ∈ t, x i / 2) + t.card := by
    calc
      _ = ∑ i ∈ t, (2 * (x i / 2) + 1) :=
        sum_congr rfl (fun i _ => by have hi := odd i; omega)
      _ = _ := by simp [sum_add_distrib, mul_sum, sum_const]
  have tEq : total = 2 * (∑ i : Fin k, x i / 2) + (k : ℤ) := by simpa [total] using unpack univ
  have selected := unpack s
  have oddZ : (k : ℤ) % 2 = 1 := by omega
  dsimp [offset]
  omega

theorem grouped_odd_axis_row_residue {k m : ℕ} (dim : k % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (r : ℕ) (odd : r % 2 = 1) :
    let O := orientedOffset (groupMember rows) (rowOffset M r fun j => (rows j).val)
      (groupCapacity r)
    (∀ i, O i % 2 = 1) ∧
      ∃ shift : ℤ, ∀ i, ((O i - O 0 % 2) / 2) % 2 = (((rows i).val.card : ℤ) + shift) % 2 := by
  intro O
  let label := axisPoint (rows 0).val r
  have oddLabel (i : Fin k) : label i % 2 = 1 := by
    have cast : (r : ℤ) % 2 = 1 := by omega
    by_cases h : i ∈ (rows 0).val <;> simp [label, axisPoint, h, cast]
  have sum_as_selected (i : Fin (m+1)) :
      O i = 2 * (∑ j ∈ (rows i).val, label j) - ∑ j, label j := by
    rw [show O i = signedAxisScore (rows i).val label from
      orientedOffset_eq_axis_score M rows r odd i]
    unfold signedAxisScore
    rw [mul_sum, show (rows i).val = univ.filter (fun j => j ∈ (rows i).val) by ext j; simp,
      sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ (rows i).val <;> simp [h]
    ring
  have facts (i : Fin (m + 1)) :
      O i % 2 = 1 ∧ ((O i - 1) / 2) % 2 =
        (((rows i).val.card : ℤ) - ((∑ j, label j) + 1) / 2) % 2 := by
    rw [sum_as_selected i]
    exact normalized_odd_row_residue label (rows i).val oddLabel dim
  refine ⟨fun i => (facts i).1, -(((∑ j, label j) + 1) / 2), fun i => ?_⟩
  rw [(facts 0).1, ← sub_eq_add_neg]
  exact (facts i).2

theorem odd_axis_real_optimum {k m : ℕ} (dim : k % 2 = 1)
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
  have oddOffset (i : Fin (m+1)) : O i % 2 = 1 :=
    (grouped_odd_axis_row_residue dim M rows r odd).1 i
  have ha (i : Fin (m+1)) : (2 : ℤ) * a i + 1 = O i := by
    unfold a
    rw [oddOffset 0]
    have := oddOffset i
    omega
  have pShift (i j : Fin (m+1)) :
      price i j = 2*A i j + 1 -
        ((coeff (member i) + coeff (member j) : ℤ) : ℝ) *
          (start (groupSize M ex) r root : ℝ) / 2 := by
    have h := doubled_oriented_pair M rows r odd ex i j
    change O i + O j + 4 * _ = 2 * regularPrice M rows r ex i j + _ at h
    have cast := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_ite, Int.cast_zero] at cast
    have ha' (t : Fin (m+1)) : (2 : ℝ) * (a t : ℝ) + 1 = (O t : ℝ) := by exact_mod_cast ha t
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
        ∑ g : G, if B i g = 0 ∧ B j g = 0 then (groupCapacity r g.val : ℝ) else 0) + 1 - _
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
  simp only [oddOffset 0, Int.cast_one] at hs
  have symm (i j : Fin (m+1)) : A i j = A j i := by
    change (a i : ℝ)/2+(a j : ℝ)/2+_ = (a j : ℝ)/2+(a i : ℝ)/2+_
    simp only [add_comm ((a i : ℝ)/2), and_comm]
  have hn' := pair_minimum_reverse A relative symm false true n hn
  cases hr : root
  · refine ⟨2*l+1+size*r, 2*n+1, 2*h+1-size*r, ?_, ?_, ?_, ?_⟩
    · rw [add_assoc]
      apply pair_minimum_transport A price member false false false (1+size*r) l
      · simpa [relative, hr, opposite] using hl
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · apply pair_minimum_transport A price member false false true 1 n
      · simpa [relative, hr, opposite] using hn
      · intro i j hi hj
        rw [pShift, hi, hj]
        simp [coeff]
    · rw [add_sub_assoc]
      apply pair_minimum_transport A price member false true true (1-size*r) h
      · simpa [relative, hr, opposite] using hh
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · rw [top]
      have clip := real_clip_transport l n h size (groupCapacity r ex : ℝ) 1 false
      simp only [Bool.false_eq_true, ↓reduceIte] at clip
      rw [clip]
      exact hs
  · refine ⟨2*h+1+size, 2*n+1, 2*l+1-size, ?_, ?_, ?_, ?_⟩
    · rw [add_assoc]
      apply pair_minimum_transport A price member true false false (1+size) h
      · simpa [relative, hr, opposite] using hh
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · apply pair_minimum_transport A price member true false true 1 n
      · simpa [relative, hr, opposite] using hn'
      · intro i j hi hj
        rw [pShift, hi, hj]
        simp [coeff]
    · rw [add_sub_assoc]
      apply pair_minimum_transport A price member true true true (1-size) l
      · simpa [relative, hr, opposite] using hl
      · intro i j hi hj
        rw [pShift, hi, hj, hr]
        simp [coeff, start, sizeEq]
        ring
    · rw [top]
      have clip := real_clip_transport l n h size (groupCapacity r ex : ℝ) 1 true
      simp only [↓reduceIte] at clip
      rw [clip]
      exact hs



def oddGridPrice {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (r : ℕ) (ex : ↥(groups M)) (e : ℤ)
    (i j : Fin (m+1)) : ℤ :=
  regularPrice M rows r ex i j - (((rows i).val.card : ℤ)-e)%2 -
    (((rows j).val.card : ℤ)-e)%2 - 1

set_option maxHeartbeats 1500000 in
/-- The absolute integer optimum using the two row-cardinality residues. -/
theorem odd_axis_integer_optimum {k m : ℕ} (dim : k % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (r : ℕ) (odd : r % 2 = 1) (complete : Function.Surjective rows) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    let price (e : Fin 2) (i j : Fin (m+1)) : ℝ := oddGridPrice M rows r ex (e.val : ℤ) i j
    let member (i : Fin (m+1)) := groupMember rows i ex
    let size : ℤ := (axesAt M ex.val).card
    ∃ l n h : Fin 2 → ℤ,
      (∀ e, IsLeast (pairCostsWithBits (price e) member false false) (l e : ℝ) ∧
        IsLeast (pairCostsWithBits (price e) member false true) (n e : ℝ) ∧
        IsLeast (pairCostsWithBits (price e) member true true) (h e : ℝ)) ∧
      groupedBest M r rows =
        some (2 * max (intAbsolute (l 0) (n 0) (h 0) size (groupCapacity r ex))
          (intAbsolute (l 1) (n 1) (h 1) size (groupCapacity r ex)) + 1) := by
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
  have oddOffset (i : Fin (m+1)) : O i % 2 = 1 :=
    (grouped_odd_axis_row_residue dim M rows r odd).1 i
  have ha (i : Fin (m+1)) : (2 : ℤ) * a i + 1 = O i := by
    unfold a
    rw [oddOffset 0]
    have := oddOffset i
    omega
  obtain ⟨shift, residues⟩ := (grouped_odd_axis_row_residue dim M rows r odd).2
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
      oddGridPrice M rows r ex ((flip e).val : ℤ) i j =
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
        a i + a j + 1 + 2*(∑ g : G, if B i g = 0 ∧ B j g = 0 then groupCapacity r g.val else 0) -
          (coeff (member i)+coeff (member j)) * start size r root / 2 := by
      change _ = 2 * regularPrice M rows r ex i j +
        (coeff (member i)+coeff (member j))*start size r root at h
      omega
    rw [oddGridPrice, ← residueExact e i, ← residueExact e j, hCalc]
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
        change (oddGridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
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
        change (oddGridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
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
      change (oddGridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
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
        change (oddGridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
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
        change (oddGridPrice M rows r ex ((flip e).val : ℤ) i j : ℝ) = _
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
  rw [oddOffset 0] at hbest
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
          (intAbsolute (u 0) (v 0) (w 0) size (groupCapacity r ex)) + 1)
      rw [clip 1,clip 0,max_comm]
      simpa only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] using hbest

end OddAxisRowParityProbe

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill
open GroupedRounding.OneExceptionOptima GroupedRounding.SixAxisAbsolutePairOptima
open GroupedRounding.SixAxisEndpointArithmetic.Certificate
open OddAxisRowParityProbe
open GroupedRounding.FiniteOddRadiusOnset
theorem real_score (size r l n h m : ℤ)
    (least : IsLeast (Set.range (realBounds size r l n h)) m) :
    min (n : ℝ) (min (l - size : ℝ) (min (h + size * r : ℝ) ((l + h : ℝ) / 2))) =
      (m : ℝ) / 2 := by
  have below (i : Fin 4) : m ≤ realBounds size r l n h i := least.2 ⟨i, rfl⟩
  have p₀ : m ≤ 2 * n := below 0
  have p₁ : m ≤ 2 * (l - size) := below 1
  have p₂ : m ≤ 2 * (h + size * r) := below 2
  have p₃ : m ≤ l + h := below 3
  apply le_antisymm
  · obtain ⟨i, hi⟩ := least.1
    fin_cases i <;> simp [realBounds] at hi
    · subst m
      exact (min_le_left _ _).trans (by push_cast; linarith)
    · subst m
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by push_cast; linarith))
    · subst m
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by push_cast; linarith)))
    · subst m
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (by push_cast; linarith)))
  · apply le_min
    · linarith [show (m : ℝ) ≤ 2 * n by exact_mod_cast p₀]
    · apply le_min
      · linarith [show (m : ℝ) ≤ 2 * (l - size) by exact_mod_cast p₁]
      · apply le_min
        · linarith [show (m : ℝ) ≤ 2 * (h + size * r) by exact_mod_cast p₂]
        · linarith [show (m : ℝ) ≤ l + h by exact_mod_cast p₃]

theorem integer_score_iff (size cap l n h z : ℤ) :
    z ≤ intAbsolute l n h size cap ↔ ∀ i, 2 * z ≤ gridBounds size cap l n h i := by
  simp [intAbsolute, gridBounds, Fin.forall_fin_succ]
  omega

theorem grid_score (size cap : ℤ) (l n h : Fin 2 → ℤ) (z : ℤ)
    (greatest : IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ gridBounds size cap (l e) (n e) (h e) i} z) :
    max (intAbsolute (l 0) (n 0) (h 0) size cap)
        (intAbsolute (l 1) (n 1) (h 1) size cap) = z := by
  have bound (e : Fin 2) : intAbsolute (l e) (n e) (h e) size cap ≤ z :=
    greatest.2 ⟨e, (integer_score_iff ..).mp le_rfl⟩
  apply le_antisymm (max_le (bound 0) (bound 1))
  obtain ⟨e, ok⟩ := greatest.1
  have wins := (integer_score_iff ..).mpr ok
  fin_cases e
  · exact wins.trans (le_max_left _ _)
  · exact wins.trans (le_max_right _ _)

def leastBound (bound : Fin 4 → ℤ) : ℤ :=
  (List.ofFn bound).min?.getD 0

theorem leastBound_spec (bound : Fin 4 → ℤ) :
    IsLeast (Set.range bound) (leastBound bound) := by
  unfold leastBound
  cases h : (List.ofFn bound).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp h
    exact (by simpa using congrArg List.length empty : False).elim
  | some x =>
    have hx := List.min?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · exact List.mem_ofFn.mp hx.1
    · rintro _ ⟨i, rfl⟩
      exact hx.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

def gridMaximum (bound : Fin 2 → Fin 4 → ℤ) : ℤ :=
  max (leastBound (bound 0) / 2) (leastBound (bound 1) / 2)

theorem gridMaximum_spec (bound : Fin 2 → Fin 4 → ℤ) :
    IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ bound e i} (gridMaximum bound) := by
  have attain (e : Fin 2) (i : Fin 4) : 2 * (leastBound (bound e) / 2) ≤ bound e i := by
    have low : leastBound (bound e) ≤ bound e i := (leastBound_spec (bound e)).2 ⟨i, rfl⟩
    omega
  have upper (e : Fin 2) (z : ℤ) (fit : ∀ i : Fin 4, 2 * z ≤ bound e i) :
      z ≤ leastBound (bound e) / 2 := by
    obtain ⟨i, eq⟩ := (leastBound_spec (bound e)).1
    have h := fit i
    rw [eq] at h
    omega
  constructor
  · by_cases ordered : leastBound (bound 0) / 2 ≤ leastBound (bound 1) / 2
    · rw [gridMaximum, max_eq_right ordered]
      exact ⟨1, attain 1⟩
    · rw [gridMaximum, max_eq_left (le_of_not_ge ordered)]
      exact ⟨0, attain 0⟩
  · rintro z ⟨e, fit⟩
    have h := upper e z fit
    fin_cases e
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)

def profileReal (size : ℤ) (real : Fin 3 → ℤ × ℤ) (r : Nat) : Fin 4 → ℤ :=
  realBounds size r (priceAt r (real 0)) (priceAt r (real 1)) (priceAt r (real 2))

def profileGrid (size : ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (r : Nat) (e : Fin 2) : Fin 4 → ℤ :=
  gridBounds size (size * (r / 2 : Nat)) (priceAt r (grid e 0)) (priceAt r (grid e 1)) (priceAt r (grid e 2))

def profileGap (size : ℤ) (real : Fin 3 → ℤ × ℤ)
    (grid : Fin 2 → Fin 3 → ℤ × ℤ) (r : Nat) : ℤ :=
  (leastBound (profileReal size real r) - 4 * gridMaximum (profileGrid size grid r) - 2) / 4


theorem odd_gap_of_scores (real₂ grid : ℤ) :
    ⌊((real₂ : ℝ) / 2 - ((2 * grid + 1 : ℤ) : ℝ)) / 2⌋ =
      (real₂ - 4 * grid - 2) / 4 := by
  have h := gap_of_scores (real₂ - 2) grid
  have a : ((real₂ : ℝ) / 2 - ((2 * grid+1 : ℤ) : ℝ)) / 2 =
      (((real₂ - 2 : ℤ) : ℝ) / 2 - ((2 * grid : ℤ) : ℝ)) / 2 := by push_cast; ring
  rw [a, h, show real₂ - 2 - 4 * grid = real₂ - 4 * grid - 2 by ring]

theorem odd_gap_from_prices {k m : Nat} (dimension : k % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (r : Nat) (odd : r % 2 = 1) (complete : Function.Surjective rows) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (size : ℤ) (sizeEq : size = (axesAt M ex.val).card)
    (real : Fin 3 → ℤ × ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (realFits : ∀ side : Fin 3,
      IsLeast (pairCostsWithBits (fun i j => (regularPrice M rows r ex i j : ℝ))
        (fun i => groupMember rows i ex) (sides side).1 (sides side).2) (priceAt r (real side) : ℝ))
    (gridFits : ∀ (layer : Fin 2) (side : Fin 3),
      IsLeast (pairCostsWithBits (fun i j => (oddGridPrice M rows r ex (layer.val : ℤ) i j : ℝ))
        (fun i => groupMember rows i ex) (sides side).1 (sides side).2) (priceAt r (grid layer side) : ℝ)) :
    floorGap M rows r = profileGap size real grid r := by
  let re (i : Fin 3) := priceAt r (real i)
  let gr (e : Fin 2) (i : Fin 3) := priceAt r (grid e i)
  let least := leastBound (profileReal size real r)
  let best := gridMaximum (profileGrid size grid r)
  have capEq : groupCapacity r ex = size * ((r / 2 : ℕ) : ℤ) := by
    simp [groupCapacity, sizeEq]
  obtain ⟨l, n, h, hl, hn, hh, realMax⟩ := odd_axis_real_optimum dimension M rows r odd ex regular varies
  have lr : l = (re 0 : ℝ) := hl.unique (realFits 0)
  have nr : n = (re 1 : ℝ) := hn.unique (realFits 1)
  have hr : h = (re 2 : ℝ) := hh.unique (realFits 2)
  have realOpt : sSup (realScores M r rows) = (least : ℝ) / 2 := by
    rw [realMax.csSup_eq, lr, nr, hr]
    have solution := real_score size r (re 0) (re 1) (re 2) least (leastBound_spec _)
    simpa only [absoluteClip, sizeEq, Int.cast_natCast] using solution
  obtain ⟨lg, ng, hg, gprices, gridOpt⟩ :=
    odd_axis_integer_optimum dimension M rows r odd complete ex regular varies
  have lg' (e : Fin 2) : lg e = gr e 0 := by exact_mod_cast (gprices e).1.unique (gridFits e 0)
  have ng' (e : Fin 2) : ng e = gr e 1 := by exact_mod_cast (gprices e).2.1.unique (gridFits e 1)
  have hg' (e : Fin 2) : hg e = gr e 2 := by exact_mod_cast (gprices e).2.2.unique (gridFits e 2)
  have eq := grid_score size (size * (r / 2 : ℕ))
    (fun e => gr e 0) (fun e => gr e 1) (fun e => gr e 2) best (gridMaximum_spec _)
  rw [floorGap, realOpt, gridOpt]
  dsimp only [Option.getD]
  simp only [lg', ng', hg', ← sizeEq, capEq]
  change ⌊((least : ℝ) / 2 - ((2 * max
    (intAbsolute (gr 0 0) (gr 0 1) (gr 0 2) size (size * (r / 2 : ℕ)))
    (intAbsolute (gr 1 0) (gr 1 1) (gr 1 2) size (size * (r / 2 : ℕ))) + 1 : ℤ) : ℝ)) / 2⌋ = _
  rw [eq, odd_gap_of_scores]
  rfl

end SevenExactGap
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
