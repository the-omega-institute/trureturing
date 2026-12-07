/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Fixed Pauli marginals determine an attained minimum spin CHSH score. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
The three Pauli cuts permit a single coupling to reach all three smallest
absolute character expectations. This gives an attained minimum for the
largest two-axis squared score.
-/

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH

namespace CharacterClip

/-- The four facet inequalities of the even-parity sign tetrahedron. -/
private def EvenTet (a b c : ℝ) : Prop :=
  0 ≤ 1 + a + b + c ∧ 0 ≤ 1 + a - b - c ∧
    0 ≤ 1 - a + b - c ∧ 0 ≤ 1 - a - b + c

/-- The point nearest zero in the one-coordinate XOR compatibility interval. -/
private def clip (x y : ℝ) : ℝ := max 0 (|x + y| - 1) - max 0 (|x - y| - 1)

private theorem tet_bounds {a b c : ℝ} (h : EvenTet a b c) :
    |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private theorem tet_of_abs_sum {a b c : ℝ} (h : |a| + |b| + |c| ≤ 1) :
    EvenTet a b c := by
  have ha := abs_le.mp (le_rfl : |a| ≤ |a|)
  have hb := abs_le.mp (le_rfl : |b| ≤ |b|)
  have hc := abs_le.mp (le_rfl : |c| ≤ |c|)
  exact ⟨by linarith [ha.1, hb.1, hc.1], by linarith [ha.1, hb.2, hc.2],
    by linarith [ha.2, hb.1, hc.2], by linarith [ha.2, hb.2, hc.1]⟩

private theorem clip_comm (x y : ℝ) : clip x y = clip y x := by
  rw [clip, clip, add_comm x y, abs_sub_comm x y]

private theorem clip_neg_left (x y : ℝ) : clip (-x) y = -clip x y := by
  rw [clip, clip, show -x + y = -(x - y) by ring,
    show -x - y = -(x + y) by ring, abs_neg, abs_neg]
  ring

private theorem clip_neg_right (x y : ℝ) : clip x (-y) = -clip x y := by
  rw [clip_comm x (-y), clip_neg_left, clip_comm y x]

private theorem abs_clip_le_left {x y : ℝ} (hy : |y| ≤ 1) : |clip x y| ≤ |x| := by
  have hpos : max 0 (|x + y| - 1) ≤ |x| :=
    max_le (abs_nonneg _) (by linarith [abs_add_le x y])
  have htriangle : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hneg : max 0 (|x - y| - 1) ≤ |x| :=
    max_le (abs_nonneg _) (by linarith)
  apply abs_le.mpr
  unfold clip
  exact ⟨by linarith [le_max_left 0 (|x + y| - 1)],
    by linarith [le_max_left 0 (|x - y| - 1)]⟩

private theorem abs_clip_le_right {x y : ℝ} (hx : |x| ≤ 1) : |clip x y| ≤ |y| := by
  rw [clip_comm]
  exact abs_clip_le_left hx

private def signed (flip : Bool) (x : ℝ) : ℝ := if flip then -x else x

private theorem evenTet_signed (s t : Bool) (a b c : ℝ) :
    EvenTet (signed s a) (signed t b) (signed (s ^^ t) c) ↔ EvenTet a b c := by
  cases s <;> cases t <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, signed, Bool.false_eq_true, ↓reduceIte, EvenTet] <;>
    constructor <;> intro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem abs_sum_or_positive_orientation {a b c : ℝ} (h : EvenTet a b c) :
    |a| + |b| + |c| ≤ 1 ∨ ∃ s t : Bool,
      0 ≤ signed s a ∧ 0 ≤ signed t b ∧ 0 ≤ signed (s ^^ t) c := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  rcases le_or_gt 0 a with ha | ha <;>
    rcases le_or_gt 0 b with hb | hb <;>
    rcases le_or_gt 0 c with hc | hc
  · exact Or.inr ⟨false, false, ha, hb, hc⟩
  · left
    rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonpos hc.le]
    linarith
  · left
    rw [abs_of_nonneg ha, abs_of_nonpos hb.le, abs_of_nonneg hc]
    linarith
  · exact Or.inr ⟨false, true, ha, neg_nonneg.mpr hb.le, neg_nonneg.mpr hc.le⟩
  · left
    rw [abs_of_nonpos ha.le, abs_of_nonneg hb, abs_of_nonneg hc]
    linarith
  · exact Or.inr ⟨true, false, neg_nonneg.mpr ha.le, hb, neg_nonneg.mpr hc.le⟩
  · exact Or.inr ⟨true, true, neg_nonneg.mpr ha.le, neg_nonneg.mpr hb.le, hc⟩
  · left
    rw [abs_of_nonpos ha.le, abs_of_nonpos hb.le, abs_of_nonpos hc.le]
    linarith

private theorem clip_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx₁ : x ≤ 1) (hy₁ : y ≤ 1) : clip x y = max 0 (x + y - 1) := by
  have hdiff : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [clip, abs_of_nonneg (add_nonneg hx hy), max_eq_left (sub_nonpos.mpr hdiff), sub_zero]

private theorem clipped_positive_pair {a b c d e f : ℝ}
    (had : a + d ≤ 2) (hbe : b + e ≤ 2) (hx : a + b - 1 ≤ c) (hy : d + e - 1 ≤ f) :
    max 0 (a + d - 1) + max 0 (b + e - 1) - max 0 (c + f - 1) ≤ 1 := by
  have hC := le_max_right 0 (c + f - 1)
  have hC0 := le_max_left 0 (c + f - 1)
  by_cases hA : a + d - 1 ≤ 0
  · rw [max_eq_left hA]
    have hB : max 0 (b + e - 1) ≤ 1 := max_le (by norm_num) (by linarith)
    linarith
  · rw [max_eq_right (le_of_not_ge hA)]
    by_cases hB : b + e - 1 ≤ 0
    · rw [max_eq_left hB]
      linarith
    · rw [max_eq_right (le_of_not_ge hB)]
      linarith

private theorem positive_clip_preserves_tet {a b c d e f : ℝ}
    (hx : EvenTet a b c) (hy : EvenTet d e f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    EvenTet (clip a d) (clip b e) (clip c f) := by
  obtain ⟨ha₁, hb₁, hc₁⟩ := tet_bounds hx
  obtain ⟨hd₁, he₁, hf₁⟩ := tet_bounds hy
  simp only [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc] at ha₁ hb₁ hc₁
  simp only [abs_of_nonneg hd, abs_of_nonneg he, abs_of_nonneg hf] at hd₁ he₁ hf₁
  rw [clip_of_nonneg ha hd ha₁ hd₁, clip_of_nonneg hb he hb₁ he₁,
    clip_of_nonneg hc hf hc₁ hf₁]
  rcases hx with ⟨_, hx₂, hx₃, hx₄⟩
  rcases hy with ⟨_, hy₂, hy₃, hy₄⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [le_max_left 0 (a + d - 1), le_max_left 0 (b + e - 1), le_max_left 0 (c + f - 1)]
  · have hp := clipped_positive_pair (a := b) (b := c) (c := a) (d := e) (e := f) (f := d)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have hp := clipped_positive_pair (a := a) (b := c) (c := b) (d := d) (e := f) (f := e)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have hp := clipped_positive_pair (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

private theorem clip_signed (s t : Bool) (x y : ℝ) :
    clip (signed s x) (signed t y) = signed (s ^^ t) (clip x y) := by
  cases s <;> cases t <;> simp [signed, clip_neg_left, clip_neg_right]

private theorem xor_interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Coordinatewise nearest-zero clipping preserves the even-parity tetrahedron. -/
private theorem clip_mem_evenTet {a b c d e f : ℝ} (hx : EvenTet a b c) (hy : EvenTet d e f) :
    EvenTet (clip a d) (clip b e) (clip c f) := by
  rcases abs_sum_or_positive_orientation hx with hxSmall | ⟨sx, tx, ha, hb, hc⟩
  · obtain ⟨hd, he, hf⟩ := tet_bounds hy
    apply tet_of_abs_sum
    linarith [abs_clip_le_left (x := a) hd, abs_clip_le_left (x := b) he,
      abs_clip_le_left (x := c) hf]
  · rcases abs_sum_or_positive_orientation hy with hySmall | ⟨sy, ty, hd, he, hf⟩
    · obtain ⟨ha₁, hb₁, hc₁⟩ := tet_bounds hx
      apply tet_of_abs_sum
      linarith [abs_clip_le_right (y := d) ha₁, abs_clip_le_right (y := e) hb₁,
        abs_clip_le_right (y := f) hc₁]
    · have h := positive_clip_preserves_tet ((evenTet_signed sx tx a b c).mpr hx)
        ((evenTet_signed sy ty d e f).mpr hy) ha hb hc hd he hf
      rw [clip_signed, clip_signed, clip_signed, xor_interchange sx tx sy ty] at h
      exact (evenTet_signed (sx ^^ sy) (tx ^^ ty) _ _ _).mp h

/-- The clipped value lies in the compatibility interval and minimizes absolute value there. -/
private theorem clip_nearest_zero {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x + y| - 1 ≤ clip x y ∧ clip x y ≤ 1 - |x - y| ∧
      ∀ z : ℝ, |x + y| - 1 ≤ z → z ≤ 1 - |x - y| → |clip x y| ≤ |z| := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hEnds : |x + y| - 1 ≤ 1 - |x - y| := by
    rcases le_or_gt 0 (x + y) with hsum | hsum <;>
      rcases le_or_gt 0 (x - y) with hdiff | hdiff
    · rw [abs_of_nonneg hsum, abs_of_nonneg hdiff]
      linarith [hx'.2]
    · rw [abs_of_nonneg hsum, abs_of_nonpos hdiff.le]
      linarith [hy'.2]
    · rw [abs_of_nonpos hsum.le, abs_of_nonneg hdiff]
      linarith [hy'.1]
    · rw [abs_of_nonpos hsum.le, abs_of_nonpos hdiff.le]
      linarith [hx'.1]
  let lower := |x + y| - 1
  let upper := 1 - |x - y|
  change lower ≤ clip x y ∧ clip x y ≤ upper ∧
    ∀ z : ℝ, lower ≤ z → z ≤ upper → |clip x y| ≤ |z|
  change lower ≤ upper at hEnds
  have hClip : clip x y = max 0 lower - max 0 (-upper) := by
    unfold clip
    rw [show -upper = |x - y| - 1 by dsimp [upper]; ring]
  by_cases hLower : 0 ≤ lower
  · rw [hClip, max_eq_right hLower, max_eq_left (by linarith : -upper ≤ 0), sub_zero]
    refine ⟨le_rfl, hEnds, ?_⟩
    intro z hz _
    rw [abs_of_nonneg hLower, abs_of_nonneg (hLower.trans hz)]
    exact hz
  · by_cases hUpper : upper ≤ 0
    · rw [hClip, max_eq_left (le_of_not_ge hLower), max_eq_right (by linarith : 0 ≤ -upper)]
      rw [zero_sub, neg_neg]
      refine ⟨hEnds, le_rfl, ?_⟩
      intro z _ hz
      rw [abs_of_nonpos hUpper, abs_of_nonpos (hz.trans hUpper)]
      linarith
    · rw [hClip, max_eq_left (le_of_not_ge hLower), max_eq_left (by linarith : -upper ≤ 0), sub_zero]
      exact ⟨le_of_not_ge hLower, le_of_not_ge hUpper, fun z _ _ => by simp⟩

end CharacterClip

private theorem interval_cut_iff (x y z : ℝ) :
    (|(1-x)/2 - (1-y)/2| ≤ (1-z)/2 ∧
      (1-z)/2 ≤ min ((1-x)/2 + (1-y)/2) (2 - (1-x)/2 - (1-y)/2)) ↔
    (|x+y| - 1 ≤ z ∧ z ≤ 1 - |x-y|) := by
  have a (v w : ℝ) : |v| - 1 ≤ w ↔ - (w+1) ≤ v ∧ v ≤ w+1 := by
    have h₁ : |v|-1≤w ↔ |v|≤w+1 := by constructor <;> intro h <;> linarith
    rw [h₁, abs_le]
  have b (v w : ℝ) : w ≤ 1 - |v| ↔ -(1-w) ≤ v ∧ v ≤ 1-w := by
    have h₁ : w≤1-|v| ↔ |v|≤1-w := by constructor <;> intro h <;> linarith
    rw [h₁, abs_le]
  rw [abs_le, le_min_iff, a, b]
  constructor <;>
    rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩


open Convexity
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts
open CharacterClip

noncomputable section
private abbrev Law := StdSimplex ℝ (Fin 4)

private theorem clip_absolute {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |clip x y| = max 0 (|x| + |y| - 1) := by
  have left (w : ℝ) : |clip |x| w| = |clip x w| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h.le, clip_neg_left, abs_neg]
  have right (w : ℝ) : |clip w (|y|)| = |clip w y| := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h.le, clip_neg_right, abs_neg]
  rw [← left y, ← right |x|, clip_of_nonneg (abs_nonneg x) (abs_nonneg y) hx hy]
  exact abs_of_nonneg (le_max_left 0 _)

/-- The expectation of the nontrivial character with kernel containing the selected label. -/
def characterExpectation (p : Fin 4 → ℝ) (k : Fin 3) : ℝ :=
  2 * (p 0 + p k.succ) - 1

private theorem law_total (p : Law) :
    p.weights 0 + p.weights 1 + p.weights 2 + p.weights 3 = 1 := by
  simpa only [Fin.sum_univ_four] using p.total_of_fintype

private theorem expectations_even (p : Law) :
    EvenTet (characterExpectation p.weights 0) (characterExpectation p.weights 1)
      (characterExpectation p.weights 2) := by
  have ht := law_total p
  have hp0 : 0 ≤ p.weights (0 : Fin 4) := p.nonneg _
  have hp1 : 0 ≤ p.weights (1 : Fin 4) := p.nonneg _
  have hp2 : 0 ≤ p.weights (2 : Fin 4) := p.nonneg _
  have hp3 : 0 ≤ p.weights (3 : Fin 4) := p.nonneg _
  change EvenTet (2*(p.weights 0+p.weights 1)-1) (2*(p.weights 0+p.weights 2)-1)
    (2*(p.weights 0+p.weights 3)-1)
  unfold EvenTet
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem expectation_bound (p : Law) (k : Fin 3) :
    |characterExpectation p.weights k| ≤ 1 := by
  have ⟨h0,h1,h2⟩ := tet_bounds (expectations_even p)
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private def inverseWeights (a b c : ℝ) : Fin 4 → ℝ :=
  ![(1+a+b+c)/4, (1+a-b-c)/4, (1-a+b-c)/4, (1-a-b+c)/4]

private def inverseLaw {a b c : ℝ} (h : EvenTet a b c) : Law where
  weights := Finsupp.equivFunOnFinite.symm (inverseWeights a b c)
  nonneg := by
    rcases h with ⟨h0,h1,h2,h3⟩
    change ∀ i, 0 ≤ inverseWeights a b c i
    intro i
    fin_cases i
    · exact div_nonneg h0 (by norm_num)
    · exact div_nonneg h1 (by norm_num)
    · exact div_nonneg h2 (by norm_num)
    · exact div_nonneg h3 (by norm_num)
  total := by
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    change ∑ i : Fin 4, inverseWeights a b c i = 1
    simp [inverseWeights, Fin.sum_univ_four]
    ring

private theorem inverse_expectations {a b c : ℝ} (h : EvenTet a b c) (k : Fin 3) :
    characterExpectation (inverseLaw h).weights k = (![a,b,c] : Fin 3 → ℝ) k := by
  fin_cases k
  · change 2 * ((1+a+b+c)/4 + (1+a-b-c)/4) - 1 = a
    ring
  · change 2 * ((1+a+b+c)/4 + (1-a+b-c)/4) - 1 = b
    ring
  · change 2 * ((1+a+b+c)/4 + (1-a-b+c)/4) - 1 = c
    ring

private def Clips (P R : Law) (k : Fin 3) : ℝ :=
  clip (characterExpectation P.weights k) (characterExpectation R.weights k)

private theorem clip_law (P R : Law) :
    ∃ Q : Law, ∀ k : Fin 3, characterExpectation Q.weights k = Clips P R k := by
  let h : EvenTet (Clips P R 0) (Clips P R 1) (Clips P R 2) :=
    clip_mem_evenTet (expectations_even P) (expectations_even R)
  refine ⟨inverseLaw h, fun k => (inverse_expectations h k).trans ?_⟩
  fin_cases k <;> rfl

/-- The least possible absolute value of each output character expectation. -/
def Magnitudes (P R : Law) (k : Fin 3) : ℝ :=
  max 0 (|characterExpectation P.weights k| + |characterExpectation R.weights k| - 1)

/-- Four times the largest sum of two squared character expectations. -/
def pairScore (z : Fin 3 → ℝ) : ℝ :=
  4 * max (z 0 ^ 2 + z 1 ^ 2) (max (z 0 ^ 2 + z 2 ^ 2) (z 1 ^ 2 + z 2 ^ 2))

private theorem pairScore_mono {f g : Fin 3 → ℝ} (h : ∀ k, |f k| ≤ |g k|) :
    pairScore f ≤ pairScore g := by
  have hs (k : Fin 3) : f k ^ 2 ≤ g k ^ 2 := sq_le_sq.mpr (h k)
  exact mul_le_mul_of_nonneg_left
    (max_le_max (add_le_add (hs 0) (hs 1)) (max_le_max (add_le_add (hs 0) (hs 2))
      (add_le_add (hs 1) (hs 2)))) (by norm_num)

private theorem clips_absolute (P R : Law) (k : Fin 3) :
    |Clips P R k| = Magnitudes P R k :=
  clip_absolute (expectation_bound P k) (expectation_bound R k)

private theorem score_clipped_eq (P R : Law) : pairScore (Clips P R) = pairScore (Magnitudes P R) := by
  have h (k : Fin 3) : |Clips P R k| = |Magnitudes P R k| := by
    rw [clips_absolute, abs_of_nonneg (le_max_left 0 _)]
  exact le_antisymm (pairScore_mono (fun k => (h k).le))
    (pairScore_mono (fun k => (h k).ge))

private theorem outside_as_character (p : Fin 4 → ℝ) (k : Fin 3) :
    1 - p 0 - p k.succ = (1 - characterExpectation p k) / 2 := by
  unfold characterExpectation
  ring

private theorem coordinatewise_optimum (P R : Law) :
    (∀ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧
        ∀ k, xorWeight m k = Q.weights k) →
      ∀ k : Fin 3, |Clips P R k| ≤ |characterExpectation Q.weights k|) ∧
    ∃ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) ∧
      ∀ k : Fin 3, characterExpectation Q.weights k = Clips P R k := by
  have hMin (k : Fin 3) := clip_nearest_zero (expectation_bound P k) (expectation_bound R k)
  constructor
  · intro Q h k
    have hh := (exists_coupling_iff_cuts P R Q).mp h k.succ (Fin.succ_ne_zero _)
    dsimp at hh
    rw [outside_as_character, outside_as_character, outside_as_character] at hh
    have hIn := (interval_cut_iff _ _ _).mp hh
    exact (hMin k).2.2 _ hIn.1 hIn.2
  · obtain ⟨Q, hQ⟩ := clip_law P R
    refine ⟨Q, (exists_coupling_iff_cuts P R Q).mpr ?_, hQ⟩
    intro k hk
    have hk' : ∃ j : Fin 3, j.succ = k := by
      refine ⟨k.pred hk, ?_⟩
      exact Fin.succ_pred k hk
    obtain ⟨j, rfl⟩ := hk'
    dsimp
    rw [outside_as_character, outside_as_character, outside_as_character, hQ]
    apply (interval_cut_iff _ _ _).mpr
    exact ⟨(hMin j).1, (hMin j).2.1⟩

/-- Under fixed Pauli label marginals, the smallest two-axis squared score is
obtained from the coordinatewise least magnitudes. One joint table attains
the score and all three magnitudes. -/
theorem optimal_spin_chsh_squared (P R : Law) :
    let optimum := pairScore (Magnitudes P R)
    (∀ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧
        ∀ k, xorWeight m k = Q.weights k) →
      optimum ≤ pairScore (characterExpectation Q.weights)) ∧
    ∃ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) ∧
      pairScore (characterExpectation Q.weights) = optimum ∧
      ∀ k : Fin 3, |characterExpectation Q.weights k| = Magnitudes P R k := by
  obtain ⟨hmin, Q, htable, hQ⟩ := coordinatewise_optimum P R
  refine ⟨?_, Q, htable, (congrArg pairScore (funext hQ)).trans (score_clipped_eq P R), ?_⟩
  · intro W hW
    rw [← score_clipped_eq P R]
    exact pairScore_mono (hmin W hW)
  · intro k
    rw [hQ, clips_absolute]

end

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH
