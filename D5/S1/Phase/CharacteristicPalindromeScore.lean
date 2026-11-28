/- GID: D5/S1/Phase/CharacteristicPalindromeScore
   generality: I
   mirror-B: D5/B/S1/Phase/CharacteristicPalindromeScore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the characteristic-palindrome score and obtain finite prefix witnesses. -/

import D5.S1.Phase.CharacteristicPalindromeContinuants
import OmegaBuild.Commands
import D5.S1.Words.Mechanical.MechanicalFactorComplexity
import D5.S1.Words.Palindromes.FridPrefix.PalindromicLength
import D5.S1.Words.ReturnWords.RotationGapArcs
import Mathlib.Tactic.LinearCombination

/-!
# One-palindrome score bounds and characteristic witnesses

Reflection puts a characteristic palindrome's initial and comparison phases
in one open rotation cell. The pinned convergents bound that cell's width and
supply the finite score average. The witnesses use the palindromic length of
the actual characteristic prefixes.
-/

compile_only_with_mathlib

namespace D5.S1.Phase.CharacteristicPalindromeScore

open D5.S1.Phase.CharacteristicPalindromeScoreCore
open D5.S1.Words
open D5.S1.Words.Mechanical (lowerMechanicalFactor lowerMechanicalWord lowerMechanicalLetter
  lowerMechanicalLetter_eq_zero_or_one)
open D5.S1.Words.FridPrefix (PL PalFactors)
open D5.S1.Recurrence.RotationOrbitGapsPartition (rotationOrbit)

noncomputable section

/-- The nontrivial case of the comparison-phase distance supplied by the rotation cells. -/
def ReflectedDistance (α : ℝ) (q : ℕ → ℕ) : Prop :=
  ∀ i j r : ℕ, i < j →
    List.Palindrome (lowerMechanicalFactor α α (j - i) i) →
    q r ≤ j - i → j - i < q (r + 1) → 3 < q r →
    |phase α i - (1 - phase α j)| ≤ 3 / (q r : ℝ)

private theorem rotationCut_mem {α : ℝ} [Fact (Irrational α)] {N : ℕ} [NeZero N]
    (r : Fin (N + 1)) : rotationCut α N r ∈ rotationCutSet α N :=
  Finset.orderEmbOfFin_mem _ _ r

/-- Reflection of the terminal phase of a characteristic palindrome puts it in the
same open rotation cell as the initial phase. -/
theorem reflected_palindrome_cell {α : ℝ} [Fact (Irrational α)]
    (h0 : 0 < α) (h1 : α < 1) {i j : ℕ} (hij : i < j)
    (hpal : List.Palindrome (lowerMechanicalFactor α α (j - i) i)) :
    let L := j - i
    ∃ r : Fin (L + 1),
      phase α i ∈ Set.Ioo (rotationCut α (L + 1) r.castSucc) (rotationCut α (L + 1) r.succ) ∧
      (1 - phase α j) ∈
        Set.Ioo (rotationCut α (L + 1) r.castSucc) (rotationCut α (L + 1) r.succ) := by
  let L := j - i
  let x := phase α i
  let y := 1 - phase α j
  change ∃ r : Fin (L + 1),
    x ∈ Set.Ioo (rotationCut α (L + 1) r.castSucc) (rotationCut α (L + 1) r.succ) ∧
    y ∈ Set.Ioo (rotationCut α (L + 1) r.castSucc) (rotationCut α (L + 1) r.succ)
  have hirr (n : ℕ) (hn : n ≠ 0) : Irrational ((n : ℝ) * α) :=
    (Fact.out : Irrational α).natCast_mul hn
  have hnonint (n : ℕ) (hn : n ≠ 0) : (n : ℝ) * α ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩
    exact (hirr n hn).ne_int z hz.symm
  have hshiftX (s : ℕ) :
      x + (s : ℝ) * α = ((i + 1 + s : ℕ) : ℝ) * α - (⌊orbitPosition α i⌋ : ℝ) := by
    change orbitPosition α i - (⌊orbitPosition α i⌋ : ℝ) + (s : ℝ) * α = _
    unfold orbitPosition
    push_cast
    ring
  have hshiftY (s : ℕ) (hs : s ≤ L) :
      y + (s : ℝ) * α = -((j + 1 - s : ℕ) : ℝ) * α + ((1 + ⌊orbitPosition α j⌋ : ℤ) : ℝ) := by
    have hsj : s ≤ j + 1 := by dsimp [L] at hs; omega
    change 1 - (orbitPosition α j - (⌊orbitPosition α j⌋ : ℝ)) + (s : ℝ) * α = _
    unfold orbitPosition
    rw [Nat.cast_sub hsj]
    push_cast
    ring
  have hfloorX (s : ℕ) :
      ⌊x + (s : ℝ) * α⌋ = ⌊((i + 1 + s : ℕ) : ℝ) * α⌋ - ⌊orbitPosition α i⌋ := by
    rw [hshiftX, Int.floor_sub_intCast]
  have hfloorY (s : ℕ) (hs : s ≤ L) :
      ⌊y + (s : ℝ) * α⌋ = ⌊orbitPosition α j⌋ - ⌊((j + 1 - s : ℕ) : ℝ) * α⌋ := by
    have hpos : j + 1 - s ≠ 0 := by dsimp [L] at hs; omega
    rw [hshiftY s hs, Int.floor_add_intCast, neg_mul, Int.floor_neg,
      (Int.ceil_eq_floor_add_one_iff_notMem _).mpr (hnonint _ hpos)]
    omega
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hy : y ∈ Set.Ico (0 : ℝ) 1 := by
    have hj : Int.fract (orbitPosition α j) ≠ 0 :=
      Int.fract_ne_zero_iff.mpr (hnonint (j + 1) (by omega))
    rw [show y = Int.fract (-orbitPosition α j) from (Int.fract_neg hj).symm]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have havoid (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1)
      (hoff : ∀ s ≤ L, Int.fract (z + (s : ℝ) * α) ≠ 0) :
      z ∉ rotationCutSet α (L + 1) := by
    intro hcut
    rw [rotationCutSet, Finset.mem_insert, rotationOrbit, Finset.mem_image] at hcut
    rcases hcut with he | ⟨s, hs, he⟩
    · exact hz.2.ne he
    · apply hoff s (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
      rw [← he]
      have hsum : Int.fract ((s : ℝ) * -α) + (s : ℝ) * α = (-⌊(s : ℝ) * -α⌋ : ℤ) := by
        unfold Int.fract
        push_cast
        ring
      rw [hsum, Int.fract_intCast]
  have hcutX : x ∉ rotationCutSet α (L + 1) := havoid x hx (by
    intro s _
    rw [hshiftX, Int.fract_sub_intCast]
    exact Int.fract_ne_zero_iff.mpr (hnonint _ (by omega)))
  have hcutY : y ∉ rotationCutSet α (L + 1) := havoid y hy (by
    intro s hs
    have hpos : j + 1 - s ≠ 0 := by dsimp [L] at hs; omega
    rw [hshiftY s hs, Int.fract_add_intCast, neg_mul]
    exact fun he => (Int.fract_ne_zero_iff.mpr (hnonint _ hpos)) (Int.fract_neg_eq_zero.mp he))
  have hincrement (t : ℕ) (ht : t < L) :
      ⌊x + ((t + 1 : ℕ) : ℝ) * α⌋ - ⌊x + (t : ℝ) * α⌋ =
        ⌊y + ((t + 1 : ℕ) : ℝ) * α⌋ - ⌊y + (t : ℝ) * α⌋ := by
    let u := L - 1 - t
    have hpalWord : lowerMechanicalWord α α (i + t) = lowerMechanicalWord α α (i + u) := by
      let w := lowerMechanicalFactor α α L i
      have hr : w.reverse = w := hpal.reverse_eq
      have hwt : t < w.length := by simpa [w, lowerMechanicalFactor] using ht
      have hrt : t < w.reverse.length := by simpa only [List.length_reverse] using hwt
      have he := congrArg (fun l : List Bool => l[t]?.getD false) hr.symm
      change w[t]?.getD false = w.reverse[t]?.getD false at he
      rw [List.getElem?_eq_getElem hrt, List.getElem?_eq_getElem hwt] at he
      simpa only [Option.getD_some, List.getElem_reverse, w, lowerMechanicalFactor, List.length_ofFn,
        List.getElem_ofFn, u] using he
    have hpalLetter : lowerMechanicalLetter α α (i + t) = lowerMechanicalLetter α α (i + u) := by
      rcases lowerMechanicalLetter_eq_zero_or_one (rho := α) h0.le h1 (i + t) with hl | hl <;>
        rcases lowerMechanicalLetter_eq_zero_or_one (rho := α) h0.le h1 (i + u) with hr | hr <;>
        simp_all [lowerMechanicalWord]
    have hchar (k : ℕ) : α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α := by
      push_cast
      ring
    have ex₁ : i + 1 + (t + 1) = i + t + 1 + 1 := by omega
    have ex₂ : i + 1 + t = i + t + 1 := by omega
    have ey₁ : j + 1 - (t + 1) = i + u + 1 := by dsimp only [u, L] at *; omega
    have ey₂ : j + 1 - t = i + u + 1 + 1 := by dsimp only [u, L] at *; omega
    simp only [lowerMechanicalLetter, hchar] at hpalLetter
    rw [hfloorX, hfloorX, hfloorY (t + 1) (by omega), hfloorY t (by omega),
      ex₁, ex₂, ey₁, ey₂]
    omega
  have hfloors (s : ℕ) (hs : s ≤ L) : ⌊x + (s : ℝ) * α⌋ = ⌊y + (s : ℝ) * α⌋ := by
    induction s with
    | zero => simpa using (Int.floor_eq_zero_iff.mpr hx).trans (Int.floor_eq_zero_iff.mpr hy).symm
    | succ s ih =>
      have hprev := ih (by omega)
      have hstep := hincrement s (by omega)
      omega
  have htest (c : ℝ) (hc : c ∈ rotationCutSet α (L + 1)) : c ≤ x ↔ c ≤ y := by
    rw [rotationCutSet, Finset.mem_insert, rotationOrbit, Finset.mem_image] at hc
    rcases hc with rfl | ⟨s, hs, rfl⟩
    · exact iff_of_false (not_le_of_gt hx.2) (not_le_of_gt hy.2)
    · have hfloor := hfloors s (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
      have hthreshold (z : ℝ) :
          Int.fract ((s : ℝ) * -α) ≤ z ↔ -⌊(s : ℝ) * -α⌋ ≤ ⌊z + (s : ℝ) * α⌋ := by
        rw [Int.le_floor]
        simp only [Int.fract, Int.cast_neg, mul_neg]
        constructor <;> intro h <;> linarith
      rw [hthreshold, hthreshold, hfloor]
  have hxUnion : x ∈ ⋃ r : Fin (L + 1), rotationGapArc α (L + 1) r := by
    rwa [iUnion_rotation_gap_arc]
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hxUnion
  change x ∈ Set.Ico _ _ at hr
  have hleft := rotationCut_mem (α := α) r.castSucc
  have hright := rotationCut_mem (α := α) r.succ
  have hyle := (htest _ hleft).mp hr.1
  have hylt := lt_of_not_ge fun he => hr.2.not_ge ((htest _ hright).mpr he)
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun he => hcutX (he ▸ hleft)), hr.2⟩,
    ⟨lt_of_le_of_ne hyle (fun he => hcutY (he ▸ hleft)), hylt⟩⟩

private theorem no_cut_between {α : ℝ} [Fact (Irrational α)] {N : ℕ} [NeZero N]
    (r : Fin N) {z : ℝ} (hz : z ∈ rotationCutSet α N)
    (hl : rotationCut α N r.castSucc < z) (hr : z < rotationCut α N r.succ) : False := by
  have hcut : Set.range (rotationCut α N) = ↑(rotationCutSet α N) :=
    Finset.range_orderEmbOfFin _ _
  obtain ⟨s, rfl⟩ := hcut.symm ▸ (show z ∈ (↑(rotationCutSet α N) : Set ℝ) from hz)
  have h₁ := (rotationCut α N).lt_iff_lt.mp hl
  have h₂ := (rotationCut α N).lt_iff_lt.mp hr
  change r.val < s.val at h₁
  change s.val < r.val + 1 at h₂
  omega

/-- Each sorted cell has width at most three times the reciprocal of any
convergent denominator whose full orbit segment fits among the cuts. -/
private theorem rotation_cell_width_le {α : ℝ} [Fact (Irrational α)] {L k : ℕ}
    (hk : convergentDenominator α k ≤ L) (r : Fin (L + 1)) :
    rotationCut α (L + 1) r.succ - rotationCut α (L + 1) r.castSucc ≤
      3 / (convergentDenominator α k : ℝ) := by
  let a := rotationCut α (L + 1) r.castSucc
  let b := rotationCut α (L + 1) r.succ
  let M := (a + b) / 2
  let q := convergentDenominator α k
  let p := convergentNumerator α k
  let Q := convergentDenominator α (k + 1)
  have hα : Irrational α := Fact.out
  have hbounds := pinned_convergent_bounds hα
  have hq : 0 < (q : ℝ) := by exact_mod_cast hbounds.pos k
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast hbounds.pos (k + 1)
  let h := ⌊(q : ℝ) * M + 1 / 2⌋
  have hround : |(q : ℝ) * M - (h : ℝ)| ≤ 1 / 2 := by
    have hlo := Int.floor_le ((q : ℝ) * M + 1 / 2)
    have hhi := Int.lt_floor_add_one ((q : ℝ) * M + 1 / 2)
    change (h : ℝ) ≤ _ at hlo
    change _ < (h : ℝ) + 1 at hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨u, v, huv⟩ := pinned_convergent_bezout hα k
  change u * (-p) + v * (q : ℤ) = 1 at huv
  have hqInt : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hbounds.pos k
  let t := u * h
  let rem := t % (q : ℤ)
  let s := rem.toNat
  have hrem : (s : ℤ) = rem := Int.toNat_of_nonneg (Int.emod_nonneg _ hqInt.ne')
  have hs : s < q := by
    rw [← Int.ofNat_lt, hrem]
    exact Int.emod_lt_of_pos _ hqInt
  let d := v * h - (t / (q : ℤ)) * p
  have hdiv : (s : ℤ) + (q : ℤ) * (t / (q : ℤ)) = t := by
    rw [hrem]
    exact Int.emod_add_mul_ediv _ _
  have hliftInt : (q : ℤ) * d = h + (s : ℤ) * p := by
    dsimp only [d, t] at hdiv ⊢
    linear_combination h * huv - p * hdiv
  have hlift : (q : ℝ) * (d : ℝ) = (h : ℝ) + (s : ℝ) * (p : ℝ) := by
    exact_mod_cast hliftInt
  let z := (d : ℝ) - (s : ℝ) * α
  have hsQ : (s : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hs.le.trans (hbounds.mono (Nat.le_succ k))
  have herror : |(q : ℝ) * α - (p : ℝ)| ≤ 1 / (Q : ℝ) := hbounds.error_upper k
  have hscaled : (q : ℝ) * |M - z| ≤ 3 / 2 := by
    have heq : (q : ℝ) * (M - z) =
        ((q : ℝ) * M - (h : ℝ)) + (s : ℝ) * ((q : ℝ) * α - (p : ℝ)) := by
      dsimp only [z]
      linear_combination -hlift
    have hterm : (s : ℝ) * |(q : ℝ) * α - (p : ℝ)| ≤ 1 := by
      calc
        _ ≤ (s : ℝ) * (1 / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg _)
        _ = (s : ℝ) / (Q : ℝ) := by ring
        _ ≤ 1 := (div_le_one hQ).mpr hsQ
    rw [← abs_of_pos hq, ← abs_mul, heq]
    calc
      _ ≤ |(q : ℝ) * M - (h : ℝ)| + |(s : ℝ) * ((q : ℝ) * α - (p : ℝ))| :=
        abs_add_le ..
      _ ≤ 3 / 2 := by
        simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)]
        linarith
  have hzOut : z ∉ Set.Ioo a b := by
    intro hz
    have ha : 0 ≤ a := by
      rw [← rotation_cut_zero α (L + 1)]
      exact (rotationCut α (L + 1)).monotone (Fin.zero_le _)
    have hb : b ≤ 1 := calc
      b ≤ rotationCut α (L + 1) (Fin.last (L + 1)) :=
        (rotationCut α (L + 1)).monotone (Fin.le_last _)
      _ = 1 := rotation_cut_last α (L + 1)
    have hzfrac : Int.fract z = z := Int.fract_eq_self.mpr
      ⟨ha.trans hz.1.le, hz.2.trans_le hb⟩
    have hcut : Int.fract z ∈ rotationCutSet α (L + 1) := by
      rw [show z = (s : ℝ) * -α + (d : ℝ) by dsimp only [z]; ring, Int.fract_add_intCast]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨s, Finset.mem_range.mpr (hs.trans_le (hk.trans (Nat.le_succ L))), rfl⟩)
    exact no_cut_between r (hzfrac ▸ hcut) hz.1 hz.2
  have hmid : (b - a) / 2 ≤ |M - z| := by
    by_contra! hlt
    have hmem := abs_lt.mp hlt
    exact hzOut ⟨by dsimp only [M] at hmem; linarith,
      by dsimp only [M] at hmem; linarith⟩
  have hmul := (mul_le_mul_of_nonneg_left hmid hq.le).trans hscaled
  change b - a ≤ 3 / (q : ℝ)
  apply (le_div_iff₀ hq).2
  linarith

/-- The actual reflected rotation-cell estimate supplies the score comparison. -/
theorem pinned_reflected_distance {α : ℝ} (hα : Irrational α)
    (h0 : 0 < α) (h1 : α < 1) : ReflectedDistance α (convergentDenominator α) := by
  let _ : Fact (Irrational α) := ⟨hα⟩
  intro i j k hij hpal hk _ _
  obtain ⟨r, hx, hy⟩ := reflected_palindrome_cell h0 h1 hij hpal
  refine le_trans ?_ (rotation_cell_width_le hk r)
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩

private theorem comparison_small_denominator (α : ℝ) (i j q : ℕ)
    (hpos : 0 < q) (hsmall : q ≤ 3) :
    |phase α i - (1 - phase α j)| ≤ 3 / (q : ℝ) := by
  have hlo (n : ℕ) : 0 ≤ phase α n := Int.fract_nonneg _
  have hhi (n : ℕ) : phase α n < 1 := Int.fract_lt_one _
  have hdist : |phase α i - (1 - phase α j)| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [hlo i, hlo j, hhi i, hhi j]
  refine hdist.trans ((le_div_iff₀ (by exact_mod_cast hpos : 0 < (q : ℝ))).2 ?_)
  have hsmall' : (q : ℝ) ≤ 3 := by exact_mod_cast hsmall
  simpa only [one_mul] using hsmall'

theorem palindrome_score_edge_le {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) (hcomparison : ReflectedDistance α q)
    (m : ℕ) {i j : ℕ} (hij : i < j)
    (hpal : List.Palindrome (lowerMechanicalFactor α α (j - i) i)) :
    |score α q m j - score α q m i| ≤ 32 * Real.pi := by
  obtain ⟨r, hr, hr'⟩ := cutoff_exists h (Nat.sub_pos_of_lt hij)
  apply score_edge_le h hij hr' _ m
  by_cases hsmall : q r ≤ 3
  · exact comparison_small_denominator α i j (q r) (h.pos r) hsmall
  · exact hcomparison i j r hij hpal hr hr' (lt_of_not_ge hsmall)

private theorem lower_factor_append (α : ℝ) (a b i : ℕ) :
    lowerMechanicalFactor α α (a + b) i =
      lowerMechanicalFactor α α a i ++ lowerMechanicalFactor α α b (i + a) := by
  unfold lowerMechanicalFactor
  simpa only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc] using
    (List.ofFn_add (f := fun k : Fin (a + b) => lowerMechanicalWord α α (i + k)))

/-- Telescope over the actual nonempty factors in a minimum factorization. -/
private theorem score_le_cost {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) (hc : ReflectedDistance α q) (m n : ℕ) :
    score α q m n ≤ (32 * Real.pi) * (PL (lowerMechanicalFactor α α n 0) : ℝ) := by
  classical
  have bound (ps : List (List Bool)) (i j : ℕ) (hij : i ≤ j)
      (hword : ps.flatten = lowerMechanicalFactor α α (j - i) i)
      (hpal : ∀ p ∈ ps, p ≠ [] ∧ List.Palindrome p) :
      score α q m j ≤ score α q m i + (32 * Real.pi) * (ps.length : ℝ) := by
    induction ps generalizing i with
    | nil =>
      have hlen := congrArg List.length hword
      simp only [List.flatten_nil, List.length_nil, lowerMechanicalFactor, List.length_ofFn] at hlen
      have he : j = i := by omega
      simp [he]
    | cons head tail ih =>
      have hp := hpal head (by simp)
      have hpos : 0 < head.length := List.length_pos_iff.mpr hp.1
      simp only [List.flatten_cons] at hword
      have hlen : head.length + tail.flatten.length = j - i := by
        simpa only [List.length_append, lowerMechanicalFactor, List.length_ofFn] using
          congrArg List.length hword
      have hsplit : head ++ tail.flatten =
          lowerMechanicalFactor α α head.length i ++
            lowerMechanicalFactor α α tail.flatten.length (i + head.length) := by
        rw [← lower_factor_append, hlen]
        exact hword
      obtain ⟨hhead, htail⟩ := List.append_inj hsplit (by simp [lowerMechanicalFactor])
      have hnext : i + head.length ≤ j := by omega
      have hsuffix :
          tail.flatten = lowerMechanicalFactor α α (j - (i + head.length)) (i + head.length) := by
        rw [show j - (i + head.length) = tail.flatten.length by omega]
        exact htail
      have hfirst :
          List.Palindrome (lowerMechanicalFactor α α (i + head.length - i) i) := by
        rw [show i + head.length - i = head.length by omega, ← hhead]
        exact hp.2
      have hstep := palindrome_score_edge_le h hc m (by omega : i < i + head.length) hfirst
      have hgain := (le_abs_self (score α q m (i + head.length) - score α q m i)).trans hstep
      have hrest := ih (i + head.length) hnext hsuffix (fun w hw => hpal w (by simp [hw]))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨ps, hword, hlen, hpal⟩ : PalFactors (lowerMechanicalFactor α α n 0)
      (PL (lowerMechanicalFactor α α n 0)) := by
    unfold PL
    exact Nat.find_spec _
  have hb := bound ps 0 n (Nat.zero_le n) (by simpa using hword) hpal
  simpa only [score_zero, zero_add, hlen] using hb

theorem characteristic_finite_witness {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) (hc : ReflectedDistance α q) {m : ℕ} (hm : 5 ≤ m) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 * q (m + 1) ∧
      Nat.ceil (((m : ℝ) - 4) / (64 * Real.pi)) ≤ PL (lowerMechanicalFactor α α n 0) := by
  obtain ⟨n, hn, hN, hs⟩ := exists_score_witness h hm
  refine ⟨n, hn, hN, Nat.ceil_le.mpr ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 64 * Real.pi)).2
  have hcost := hs.trans (score_le_cost h hc m n)
  linarith

private theorem pl_le_length {β : Type*} (w : List β) : PL w ≤ w.length := by
  classical
  apply Nat.find_le (show PalFactors w w.length from ?_)
  refine ⟨w.map (fun x => [x]), ?_, by simp, ?_⟩
  · induction w with
    | nil => rfl
    | cons a w ih => simpa using congrArg (List.cons a) ih
  · intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨by simp, List.Palindrome.singleton a⟩

theorem witness_length_lower_bound {α : ℝ} {m n : ℕ}
    (h : Nat.ceil (((m : ℝ) - 4) / (64 * Real.pi)) ≤ PL (lowerMechanicalFactor α α n 0)) :
    Nat.ceil (((m : ℝ) - 4) / (64 * Real.pi)) ≤ n := by
  have hlen := pl_le_length (β := Bool) (lowerMechanicalFactor α α n 0)
  have hlenLength : PL (lowerMechanicalFactor α α n 0) ≤ n := by
    simpa only [lowerMechanicalFactor, List.length_ofFn, Nat.add_zero] using hlen
  exact h.trans hlenLength

theorem witness_lengths_eventually_ge (B : ℕ) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m →
      Nat.ceil (((m : ℝ) - 4) / (64 * Real.pi)) ≤ n → B ≤ n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 + (64 * Real.pi) * (B : ℝ))
  refine ⟨M, ?_⟩
  intro m n hm hn
  have hm' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hreal := (div_le_iff₀ (by positivity : 0 < 64 * Real.pi)).1 (Nat.ceil_le.mp hn)
  by_contra hlt
  have hBn : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show n ≤ B by omega)
  have hmul := mul_le_mul_of_nonneg_left hBn (by positivity : 0 ≤ 64 * Real.pi)
  linarith

/-- Finite palindromic-length witness for every irrational slope in the unit interval. -/
theorem pinned_characteristic_finite_witness {α : ℝ} (hα : Irrational α)
    (h0 : 0 < α) (h1 : α < 1) {m : ℕ} (hm : 5 ≤ m) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 * convergentDenominator α (m + 1) ∧
      Nat.ceil (((m : ℝ) - 4) / (64 * Real.pi)) ≤ PL (lowerMechanicalFactor α α n 0) :=
  characteristic_finite_witness (pinned_convergent_bounds hα)
    (pinned_reflected_distance hα h0 h1) hm

/-- Witness lengths can exceed any prescribed threshold at sufficiently large cutoffs. -/
theorem pinned_characteristic_witnesses_eventually_ge {α : ℝ} (hα : Irrational α)
    (h0 : 0 < α) (h1 : α < 1) (B : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ n : ℕ, 1 ≤ n ∧ B ≤ n ∧
      n ≤ 4 * convergentDenominator α (m + 1) ∧
      Nat.ceil (((m : ℝ) - 4) / (64 * Real.pi)) ≤ PL (lowerMechanicalFactor α α n 0) := by
  obtain ⟨M, hM⟩ := witness_lengths_eventually_ge B
  refine ⟨max M 5, ?_⟩
  intro m hm
  obtain ⟨n, hn, hN, hpl⟩ := pinned_characteristic_finite_witness hα h0 h1 (by omega : 5 ≤ m)
  exact ⟨n, hn, hM m n (by omega) (witness_length_lower_bound hpl), hN, hpl⟩

end

end D5.S1.Phase.CharacteristicPalindromeScore
