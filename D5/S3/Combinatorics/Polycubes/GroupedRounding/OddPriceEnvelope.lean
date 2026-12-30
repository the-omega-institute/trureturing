/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddPriceEnvelope
   generality: I
   mirror-B: none(waiver:covered-by-sharp-odd-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Odd one-exception price bounds have a common least slope after the physical quotient. -/
module

public import D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope
import all D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

/-! At the first possible odd radius, taking the physical quotient removes
the remaining reversal between the real bounds. A grid reversal that crosses
a quotient boundary forces two saturated same-class pairs. -/

@[expose] public section

open Finset D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope
namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPriceEnvelope
namespace OddBoundaryCrossPairs


variable {ι : Type*} [DecidableEq ι]
private theorem all_larger_forces_eq (n : ℕ) (a₀ a₁ b₀ b₁ : Finset ι)
    (different : a₀ ≠ a₁) (aSize₀ : a₀.card = n + 1) (aSize₁ : a₁.card = n + 1)
    (bSize₀ : b₀.card = n + 2) (bSize₁ : b₁.card = n + 2)
    (cross : ∀ a ∈ ({a₀,a₁} : Finset (Finset ι)), ∀ b ∈ ({b₀,b₁} : Finset (Finset ι)),
      n < (a ∩ b).card) : b₀ = b₁ := by
  have contains (a : Finset ι) (ha : a ∈ ({a₀,a₁} : Finset (Finset ι)))
      (hs : a.card = n + 1) (b : Finset ι) (hb : b ∈ ({b₀,b₁} : Finset (Finset ι))) :
      a ⊆ b := by
    have tall := cross a ha b hb
    have eq : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact eq ▸ inter_subset_right
  have u₀ := union_subset (contains a₀ (by simp) aSize₀ b₀ (by simp))
    (contains a₁ (by simp) aSize₁ b₀ (by simp))
  have u₁ := union_subset (contains a₀ (by simp) aSize₀ b₁ (by simp))
    (contains a₁ (by simp) aSize₁ b₁ (by simp))
  have strict : a₀ ⊂ a₀ ∪ a₁ := by
    apply ssubset_of_subset_of_ne subset_union_left
    intro eq
    have included : a₁ ⊆ a₀ := eq ▸ subset_union_right
    exact different (eq_of_subset_of_card_le included (by omega)).symm
  have unionSize := card_lt_card strict
  have eq₀ := eq_of_subset_of_card_le u₀ (by omega : b₀.card ≤ (a₀ ∪ a₁).card)
  have eq₁ := eq_of_subset_of_card_le u₁ (by omega : b₁.card ≤ (a₀ ∪ a₁).card)
  exact eq₀.symm.trans eq₁

/-- Two distinct same-class pairs with saturated sizes give a mixed pair
attaining its minimum overlap, when the two class sizes sum to 2n+3. -/
private theorem mixed_pair_attains (n u v : ℕ) (a₀ a₁ b₀ b₁ : Finset ι)
    (distinctA : a₀ ≠ a₁) (distinctB : b₀ ≠ b₁)
    (aSize₀ : a₀.card = u) (aSize₁ : a₁.card = u)
    (bSize₀ : b₀.card = v) (bSize₁ : b₁.card = v) (total : u + v = 2 * n + 3)
    (lower : ∀ a ∈ ({a₀,a₁} : Finset (Finset ι)), ∀ b ∈ ({b₀,b₁} : Finset (Finset ι)),
      n ≤ (a ∩ b).card) :
    ∃ a ∈ ({a₀,a₁} : Finset (Finset ι)), ∃ b ∈ ({b₀,b₁} : Finset (Finset ι)),
      (a ∩ b).card = n ∧ (a ∪ b).card = n + 3 := by
  have attained : ∃ a ∈ ({a₀,a₁} : Finset (Finset ι)), ∃ b ∈ ({b₀,b₁} : Finset (Finset ι)),
      (a ∩ b).card = n := by
    by_contra! no
    have cross (a : Finset ι) (ha : a ∈ ({a₀,a₁} : Finset (Finset ι)))
        (b : Finset ι) (hb : b ∈ ({b₀,b₁} : Finset (Finset ι))) :
        n < (a ∩ b).card :=
      lt_of_le_of_ne (lower a ha b hb) (Ne.symm (no a ha b hb))
    have large := cross a₀ (by simp) b₀ (by simp)
    have ua := card_le_card (inter_subset_left : a₀ ∩ b₀ ⊆ a₀)
    have vb := card_le_card (inter_subset_right : a₀ ∩ b₀ ⊆ b₀)
    by_cases first : u = n + 1
    · apply distinctB
      exact all_larger_forces_eq n a₀ a₁ b₀ b₁ distinctA (by omega) (by omega)
        (by omega) (by omega) cross
    · apply distinctA
      apply all_larger_forces_eq n b₀ b₁ a₀ a₁ distinctB (by omega) (by omega)
        (by omega) (by omega)
      intro b hb a ha
      simpa only [inter_comm a b] using cross a ha b hb
  obtain ⟨a, ha, b, hb, equal⟩ := attained
  have ca : a.card = u := by
    simp only [mem_insert, mem_singleton] at ha
    exact ha.elim (fun h => h ▸ aSize₀) (fun h => h ▸ aSize₁)
  have cb : b.card = v := by
    simp only [mem_insert, mem_singleton] at hb
    exact hb.elim (fun h => h ▸ bSize₀) (fun h => h ▸ bSize₁)
  have sum := card_union_add_card_inter a b
  exact ⟨a, ha, b, hb, equal, by omega⟩


end OddBoundaryCrossPairs

namespace OddBoundaryCrossPairs

variable {ι : Type*} [DecidableEq ι]

private theorem exclude_saturated_combined (whole : Finset ι) (low high : Finset (Finset ι))
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (antiL : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (antiH : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (manyL : 2 ≤ low.card) (manyH : 2 ≤ high.card)
    (lossL lossH : Finset ι → ℕ) (bL : ∀ a ∈ low, lossL a ≤ 1)
    (bH : ∀ a ∈ high, lossH a ≤ 1)
    (a n c da dn dc : ℕ) (size : 6 ≤ whole.card)
    (satL : a + da = whole.card) (satH : c + dc = whole.card)
    (slope : a+c = 2*n+1) (small : dn ≤ 1) (nsmall : n ≤ 1)
    (minL : PairMinimum whole low low lossL lossL a da)
    (minN : PairMinimum whole low high lossL lossH n dn)
    (minH : PairMinimum whole high high lossH lossH c dc) : False := by
  obtain ⟨x₀, hx₀, x₁, hx₁, slopeL, dL⟩ := minL.witness
  obtain ⟨y₀, hy₀, y₁, hy₁, slopeH, dH⟩ := minH.witness
  have distinctL := same_witness_distinct whole low lossL antiL manyL a da minL x₀ x₁ hx₀ hx₁ slopeL
  have distinctH := same_witness_distinct whole high lossH antiH manyH c dc minH y₀ y₁ hy₀ hy₁ slopeH
  have sizesL := saturated_pair_sizes whole x₀ x₁ (insideL x₀ hx₀) (insideL x₁ hx₁)
    (antiL hx₀ hx₁ distinctL) (antiL hx₁ hx₀ distinctL.symm)
    _ _ (bL x₀ hx₀) (bL x₁ hx₁) (by unfold overlap at slopeL; unfold deficit at dL; omega)
  have sizesH := saturated_pair_sizes whole y₀ y₁ (insideH y₀ hy₀) (insideH y₁ hy₁)
    (antiH hy₀ hy₁ distinctH) (antiH hy₁ hy₀ distinctH.symm)
    _ _ (bH y₀ hy₀) (bH y₁ hy₁) (by unfold overlap at slopeH; unfold deficit at dH; omega)
  unfold overlap at slopeL slopeH
  rw [slopeL] at sizesL
  rw [slopeH] at sizesH
  have left (x : Finset ι) (hx : x ∈ ({x₀,x₁} : Finset (Finset ι))) : x ∈ low := by
    simp only [mem_insert, mem_singleton] at hx
    exact hx.elim (fun eq => eq ▸ hx₀) (fun eq => eq ▸ hx₁)
  have right (y : Finset ι) (hy : y ∈ ({y₀,y₁} : Finset (Finset ι))) : y ∈ high := by
    simp only [mem_insert, mem_singleton] at hy
    exact hy.elim (fun eq => eq ▸ hy₀) (fun eq => eq ▸ hy₁)
  obtain ⟨x,hx,y,hy,inter,union⟩ := mixed_pair_attains n (a+1) (c+1) x₀ x₁ y₀ y₁
    distinctL distinctH sizesL.1 sizesL.2.1 sizesH.1 sizesH.2.1 (by omega)
    (fun x hx y hy => minN.least_overlap x (left x hx) y (right y hy))
  have picked := minN.greatest_deficit x (left x hx) y (right y hy) inter
  have count := card_sdiff_add_card_eq_card (union_subset (insideL x (left x hx)) (insideH y (right y hy)))
  unfold deficit at picked
  omega


end OddBoundaryCrossPairs
namespace OddBoundaryGrid

private theorem order_by_slope (p : ClassPrices) (k s r : ℤ) (large : 5 ≤ k)
    (radius : 2 * k - 7 ≤ r) (axisCount : k ≤ r) (pos : 1 ≤ s)
    (low : 0 ≤ p.lowSlope ∧ p.lowSlope + 2 ≤ k - s ∧
      0 ≤ p.lowDeficit ∧ p.lowDeficit ≤ k - s - p.lowSlope)
    (mixed : 0 ≤ p.mixedSlope ∧ p.mixedSlope + 1 ≤ k - s ∧
      0 ≤ p.mixedDeficit ∧ p.mixedDeficit ≤ k - s - p.mixedSlope + 1)
    (high : 0 ≤ p.highSlope ∧ p.highSlope + 2 ≤ k - s ∧
      0 ≤ p.highDeficit ∧ p.highDeficit ≤ k - s - p.highSlope)
    (parity : ∀ i, value p s r i % 2 = 0)
    (endpoints : ∀ i : Fin 4, i ≠ 3 → (value p s r i - 2) % 4 = 0)
    (odd : r % 2 = 1)
    (notFirst : ¬ (s = 1 ∧ p.mixedSlope = 0 ∧ p.lowSlope + p.highSlope = 1 ∧
      p.lowDeficit + p.highDeficit = 2 * k - 3 ∧ p.mixedDeficit = 0))
    (notSecond : ¬ (s = 1 ∧ p.mixedSlope = 1 ∧ p.lowSlope + p.highSlope = 1 ∧
      p.mixedDeficit = k - 1 ∧ p.lowDeficit + p.highDeficit ≤ 1))
    (noSaturated :
      ∀ n : ℤ, 7 ≤ k → s = 1 → n ≤ 1 → p.mixedSlope = n → p.mixedDeficit = 1 - n →
        p.lowSlope + p.highSlope = 2*n+1 →
        p.lowDeficit+p.lowSlope=k-s → p.highDeficit+p.highSlope=k-s → False)
    (i j : Fin 4) (slope : slopes p s i < slopes p s j) :
    (value p s r i - 2) / 4 ≤ (value p s r j - 2) / 4 := by
  have nonneg (l : Fin 4) : 0 ≤ deficits p s l := by
    fin_cases l <;> dsimp [deficits] <;> omega
  have width (l : Fin 4) : deficits p s l ≤ 2*k := by
    fin_cases l <;> dsimp [deficits] <;> omega
  by_cases close : slopes p s j = slopes p s i + 1
  · have usual : deficits p s j - deficits p s i ≤ 2 * k - 4 := by
      by_contra! fails
      exact (adjacent_exceptions p k s (by omega) pos low mixed high i j close fails).elim
        notFirst notSecond
    have enough : value p s r i ≤ value p s r j + 3 := by
      unfold value
      rw [close, add_mul, one_mul]
      omega
    by_cases endpoint : j ≠ 3
    · have multiple := endpoints j endpoint
      omega
    · have combined : j = 3 := by omega
      subst j
      by_contra! failure
      have order : value p s r 3 < value p s r i := by omega
      have remainder := endpoints i (by
        intro eq
        subst i
        exact (lt_irrefl _ slope))
      have ei := parity i
      have ej := parity 3
      have crossing : r + 2 ≤ deficits p s 3 - deficits p s i := by
        unfold value at order ei ej
        rw [close, add_mul, one_mul] at order ej
        omega
      let n := slopes p s i / 2
      have nNonneg : 0 ≤ n := by
        dsimp [n]
        fin_cases i <;> dsimp [slopes] <;> omega
      have exactSlope : slopes p s i = 2*n := by
        dsimp [n]
        fin_cases i <;> dsimp [slopes] at slope ⊢ <;> omega
      have slopeSum : p.lowSlope+p.highSlope = 2*n+1 := by
        rw [exactSlope] at close
        simpa [slopes] using close
      have div : (deficits p s i) % 4 = (2*(n-1)) % 4 := by
        unfold value at remainder
        rw [exactSlope, mul_assoc] at remainder
        have term : (2 * (n * r)) % 4 = (2*n) % 4 := by
          have product : (n * r) % 2 = n % 2 := by
            rw [Int.mul_emod, odd, mul_one, Int.emod_emod]
          omega
        omega
      have sat : s = 1 ∧ n ≤ 1 ∧ deficits p s i = 2*(1-n) ∧
          deficits p s 3 = 2*(k-s)-(2*n+1) := by
        have positive := nonneg i
        have bound : deficits p s 3 ≤ 2*(k-s)-(2*n+1) := by
          dsimp [deficits]
          omega
        omega
      have aSat : p.lowDeficit+p.lowSlope=k-s := by dsimp [deficits] at sat; omega
      have cSat : p.highDeficit+p.highSlope=k-s := by dsimp [deficits] at sat; omega
      have mixSlope : p.mixedSlope = n := by
        fin_cases i <;> dsimp [slopes, deficits] at exactSlope slope sat ⊢ <;> omega
      have mixDef : p.mixedDeficit = 1-n := by
        fin_cases i <;> dsimp [slopes, deficits] at exactSlope slope sat ⊢ <;> omega
      exact noSaturated n (by omega) sat.1 sat.2.1 mixSlope mixDef slopeSum aSat cSat
  · have gap : (2 : ℤ) ≤ slopes p s j - slopes p s i := by omega
    have comparison := mul_le_mul_of_nonneg_right gap (show 0 ≤ r by omega)
    rw [sub_mul] at comparison
    have lower := nonneg i
    have upper := width j
    unfold value
    omega


end OddBoundaryGrid

namespace OddBoundaryGrid

variable {ι : Type*} [DecidableEq ι]

private theorem multiple_class_order {whole : Finset ι} {low high : Finset (Finset ι)}
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (antiL : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (antiH : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (manyL : 2 ≤ low.card) (manyH : 2 ≤ high.card)
    (lossL lossH : Finset ι → ℕ) (bL : ∀ a ∈ low, lossL a ≤ 1)
    (bH : ∀ a ∈ high, lossH a ≤ 1)
    (a b c da db dc s k : ℕ) (blocks : whole.card + s = k) (pos : 1 ≤ s) (big : 5 ≤ k)
    (lowMin : PairMinimum whole low low lossL lossL a da)
    (midMin : PairMinimum whole low high lossL lossH b db)
    (highMin : PairMinimum whole high high lossH lossH c dc)
    (r : ℤ) (large : 2*(k : ℤ)-7 ≤ r) (axisCount : (k : ℤ) ≤ r) (odd : r % 2 = 1)
    (parity : ∀ i, value ⟨a,b,c,da,db,dc⟩ s r i % 2 = 0)
    (endpoints : ∀ i : Fin 4, i ≠ 3 → (value ⟨a,b,c,da,db,dc⟩ s r i - 2) % 4 = 0)
    (i j : Fin 4) (slope : slopes ⟨a,b,c,da,db,dc⟩ s i < slopes ⟨a,b,c,da,db,dc⟩ s j) :
    (value ⟨a,b,c,da,db,dc⟩ s r i - 2)/4 ≤ (value ⟨a,b,c,da,db,dc⟩ s r j - 2)/4 := by
  have l := same_bounds lowMin insideL antiL manyL 1 bL
  have m := mixed_bounds midMin insideL insideH cross 1 bL bH
  have h := same_bounds highMin insideH antiH manyH 1 bH
  let p : ClassPrices := ⟨a,b,c,da,db,dc⟩
  apply order_by_slope p k s r (by omega) large axisCount (by omega)
  · dsimp [p]; omega
  · dsimp [p]; omega
  · dsimp [p]; omega
  · exact parity
  · exact endpoints
  · exact odd
  · rintro ⟨hs, hb, hsum, hsat, hd⟩
    dsimp [p] at hb hsum hsat hd
    have eb : b = 0 := by omega
    have ed : db = 0 := by omega
    subst b db
    exact exclude_first_excess whole low high insideL insideH antiL antiH manyL manyH
      lossL lossH bL bH a c da dc lowMin midMin highMin
      (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨hs, hb, hsum, hd, hsmall⟩
    dsimp [p] at hb hsum hd hsmall
    have eb : b = 1 := by omega
    have ed : db = whole.card := by omega
    subst b db
    exact exclude_second_excess whole low high insideL insideH antiL cross manyL
      lossL lossH bL bH a c da dc lowMin midMin highMin (by omega) (by omega)
  · intro n enough hs nh bm dm sum hsL hsH
    dsimp [p] at bm dm hsL hsH sum
    exact OddBoundaryCrossPairs.exclude_saturated_combined whole low high insideL insideH antiL antiH
      manyL manyH lossL lossH bL bH a b c da db dc (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) lowMin midMin highMin
  · exact slope


end OddBoundaryGrid
private theorem quotient_odd_boundary (r x y u v : ℤ) (nonneg : 0 ≤ r)
    (delta : x + 2 ≤ y) (width : v - u ≤ 2*r) :
    x*r-u ≤ y*r-v := by
  have multiply := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ y-x by omega) nonneg
  rw [sub_mul] at multiply
  omega

/-- At the odd boundary, a reversal in the real bounds changes the raw
minimum by one and cannot change the physical quotient. -/
private theorem real_boundary_order (p : ClassPrices) (s k r : ℤ) (_big : 5 ≤ k)
    (pos : 1 ≤ s) (large : 2*k-7 ≤ r) (axisCount : k ≤ r)
    (low : 0 ≤ p.lowSlope ∧ p.lowSlope + 2 ≤ k - s ∧
      0 ≤ p.lowDeficit ∧ p.lowDeficit ≤ k - s - p.lowSlope - 2)
    (mixed : 0 ≤ p.mixedSlope ∧ p.mixedSlope + 1 ≤ k - s ∧
      0 ≤ p.mixedDeficit ∧ p.mixedDeficit ≤ k - s - p.mixedSlope - 1)
    (high : 0 ≤ p.highSlope ∧ p.highSlope + 2 ≤ k - s ∧
      0 ≤ p.highDeficit ∧ p.highDeficit ≤ k - s - p.highSlope - 2)
    (i j : Fin 4) (less : slopes p s i < slopes p s j) :
    (value p s r i - 2) / 4 ≤ (value p s r j - 2) / 4 := by
  have lower : 0 ≤ deficits p s i := by
    fin_cases i <;> dsimp [deficits] <;> omega
  have posSlope : 0 < slopes p s j := by
    have : 0 ≤ slopes p s i := by fin_cases i <;> dsimp [slopes] <;> omega
    omega
  have upper : deficits p s j ≤ 2*k-6 := by
    fin_cases j <;> dsimp [slopes, deficits] at posSlope ⊢ <;> omega
  by_cases near : slopes p s j = slopes p s i + 1
  · have raised : value p s r i ≤ value p s r j + 1 := by
      unfold value
      rw [near, add_mul, one_mul]
      omega
    by_cases combined : j = 3
    · subst j
      have narrower : deficits p s 3 ≤ 2*k-7 := by
        dsimp [deficits]
        dsimp [slopes] at posSlope
        omega
      have ordered : value p s r i ≤ value p s r 3 := by
        unfold value
        rw [near, add_mul, one_mul]
        omega
      omega
    · have even : value p s r j % 2 = 0 := by
        fin_cases j <;> dsimp [value, slopes, deficits] at combined ⊢ <;>
          first | contradiction | (rw [mul_assoc, ← mul_sub]; omega)
      omega
  · have ordered := quotient_odd_boundary r (slopes p s i) (slopes p s j) (deficits p s i) (deficits p s j)
      (by omega) (by omega) (by omega)
    unfold value
    omega

def quotient (n : ℤ) : ℤ := (n - 2) / 4

theorem quotient_mono : Monotone quotient := by
  intro a b h
  dsimp [quotient]
  omega

/-- Ties between slopes are settled by the largest deficit. Inactive bounds
may be discarded after applying the physical quotient. -/
theorem active_quotient_minimum (p : ClassPrices) (s cut : ℤ) (keep : Fin 4 → Prop)
    (zero : keep 0)
    (ordered : ∀ r : ℤ, cut ≤ r → r % 2 = 1 →
      ∀ i j : Fin 4, keep i → keep j → slopes p s i < slopes p s j →
        quotient (value p s r i) ≤ quotient (value p s r j))
    (dominated : ∀ r : ℤ, cut ≤ r → r % 2 = 1 →
      ∀ i : Fin 4, ¬ keep i → quotient (value p s r 0) ≤ quotient (value p s r i)) :
    ∃ i : Fin 4, keep i ∧ (∀ j, keep j → slopes p s i ≤ slopes p s j) ∧
      ∀ r, cut ≤ r → r % 2 = 1 →
        quotient (affineMin p s r) = quotient (slopes p s i * r - deficits p s i) := by
  classical
  let live := (Finset.univ : Finset (Fin 4)).filter keep
  have nonempty : live.Nonempty := ⟨0, by simp [live, zero]⟩
  obtain ⟨q, qMem, qLeast⟩ := Finset.exists_min_image live (slopes p s) nonempty
  let ties := live.filter (fun j => slopes p s j = slopes p s q)
  have occupied : ties.Nonempty := ⟨q, mem_filter.mpr ⟨qMem, rfl⟩⟩
  obtain ⟨i, iMem, iBest⟩ := Finset.exists_max_image ties (deficits p s) occupied
  have eq := (Finset.mem_filter.mp iMem).2
  have liveI : keep i := (mem_filter.mp (mem_filter.mp iMem).1).2
  have minSlope (j : Fin 4) (hj : keep j) : slopes p s i ≤ slopes p s j :=
    eq ▸ qLeast j (by simp [live, hj])
  refine ⟨i, liveI, minSlope, ?_⟩
  intro r hr odd
  have smaller (j : Fin 4) (hj : keep j) : quotient (value p s r i) ≤ quotient (value p s r j) := by
    rcases (minSlope j hj).eq_or_lt with tied | separated
    · have mem : j ∈ ties := by simp [ties, live, hj, ← tied, eq]
      have tieBest := iBest j mem
      apply quotient_mono
      simp only [value, tied]
      omega
    · exact ordered r hr odd i j liveI hj separated
  have allSmaller (j : Fin 4) : quotient (value p s r i) ≤ quotient (value p s r j) := by
    by_cases hj : keep j
    · exact smaller j hj
    · exact (smaller 0 zero).trans (dominated r hr odd j hj)
  obtain ⟨j, _, best⟩ := Finset.exists_min_image Finset.univ (value p s r)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  rw [affineMin, minimum_is_value _ j (fun l => best l (Finset.mem_univ l))]
  exact le_antisymm (quotient_mono (best i (Finset.mem_univ i))) (allSmaller j)


open OddBoundaryGrid

variable {ι : Type*} [DecidableEq ι]

theorem odd_active_order {whole : Finset ι} {low high : Finset (Finset ι)}
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (antiL : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (antiH : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (lossL lossH : Finset ι → ℕ) (bL : ∀ a ∈ low, lossL a ≤ 1)
    (bH : ∀ a ∈ high, lossH a ≤ 1)
    (a b c da db dc s k : ℕ) (blocks : whole.card+s=k) (pos : 1 ≤ s) (big : 5 ≤ k)
    (lowMin : PairMinimum whole low low lossL lossL a da)
    (midMin : PairMinimum whole low high lossL lossH b db)
    (highMin : PairMinimum whole high high lossH lossH c dc)
    (r : ℤ) (large : 2*(k : ℤ)-7 ≤ r) (axisCount : (k : ℤ) ≤ r) (odd : r % 2 = 1)
    (kind : (lossL = (fun _ => 0) ∧ lossH = (fun _ => 0)) ∨
      ((∀ i, value ⟨a,b,c,da,db,dc⟩ s r i % 2 = 0) ∧
       (∀ i : Fin 4, i ≠ 3 → (value ⟨a,b,c,da,db,dc⟩ s r i - 2) % 4 = 0)))
    (i j : Fin 4) (hi : active low high i) (hj : active low high j)
    (slope : slopes ⟨a,b,c,da,db,dc⟩ s i < slopes ⟨a,b,c,da,db,dc⟩ s j) :
    quotient (value ⟨a,b,c,da,db,dc⟩ s r i) ≤ quotient (value ⟨a,b,c,da,db,dc⟩ s r j) := by
  by_cases many : 2 ≤ low.card ∧ 2 ≤ high.card
  · rcases kind with ⟨l,h⟩ | ⟨parity,endpoints⟩
    · subst lossL lossH
      have l := same_bounds lowMin insideL antiL many.1 0 (by simp)
      have m := mixed_bounds midMin insideL insideH cross 0 (by simp) (by simp)
      have h := same_bounds highMin insideH antiH many.2 0 (by simp)
      apply real_boundary_order ⟨a,b,c,da,db,dc⟩ s k r (by omega) (by omega) large axisCount
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega
      · exact slope
    · exact multiple_class_order insideL insideH antiL antiH cross many.1 many.2 lossL lossH bL bH
        a b c da db dc s k blocks pos big lowMin midMin highMin r large axisCount odd parity endpoints i j slope
  · let p : ClassPrices := ⟨a,b,c,da,db,dc⟩
    have even (t : Fin 4) (ht : active low high t) : slopes p s t % 2 = 0 := by
      fin_cases t <;> dsimp [p, slopes, active] at ht ⊢
      · omega
      · omega
      · omega
      · exact (many ht).elim
    have le : slopes p s i + 2 ≤ slopes p s j := by
      change slopes p s i < slopes p s j at slope
      have ei := even i hi
      have ej := even j hj
      omega
    have d₁ := active_deficit insideL insideH antiL antiH cross lossL lossH bL bH
      a b c da db dc s k blocks pos lowMin midMin highMin i hi
    have d₂ := active_deficit insideL insideH antiL antiH cross lossL lossH bL bH
      a b c da db dc s k blocks pos lowMin midMin highMin j hj
    apply quotient_mono
    change value p s r i ≤ value p s r j
    unfold value
    change 0 ≤ deficits p s i ∧ deficits p s i ≤ 2*k at d₁
    change 0 ≤ deficits p s j ∧ deficits p s j ≤ 2*k at d₂
    exact quotient_odd_boundary r (slopes p s i) (slopes p s j) (deficits p s i) (deficits p s j)
      (by omega) le (by omega)

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPriceEnvelope
