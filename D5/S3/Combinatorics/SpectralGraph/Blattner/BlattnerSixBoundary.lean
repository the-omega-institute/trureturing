/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSixBoundary
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSixBoundary
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerWordEndpoint.degree_three_exclusion_of_ordinary_fold; instance=D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSixBoundary.six_certificate_blocks
   digest: The modular checker eliminates the remaining cubic class at dyadic level six. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSixCertificate
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCorlessMatrix

section

open Polynomial BlattnerContinuants


namespace BlattnerAffine

local notation "sixMismatch" => BlattnerAffine.mismatchSix
local notation "sixBase" => BlattnerAffine.baseSix
local notation "sixColumns" => BlattnerAffine.columnsSix

set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option maxHeartbeats 0


private def sixRowCheck (h : ℕ) (k : ℕ → Bool) (columns : List ℕ) (i : ℕ) : Bool :=
  BlattnerAffine.boundaryRowAgrees h
    (BlattnerAffine.boundaryComputedRow h k (BlattnerAffine.boundarySingletonFlip i))
    (BlattnerAffine.boundaryComputedRow h k (fun _ => false)) ((columns[i]?).getD 0)

private theorem affineRowsAgree_of_parts (h : ℕ) (k : ℕ → Bool) (base : ℕ)
    (columns : List ℕ)
    (hb : BlattnerAffine.boundaryRowAgrees h
      (BlattnerAffine.boundaryComputedRow h k (fun _ => false)) [] base = true)
    (hc : ∀ i < h - 1, sixRowCheck h k columns i = true) :
    BlattnerAffine.boundaryAffineRowsAgree h k base columns = true :=
  Bool.and_eq_true_iff.mpr ⟨hb, List.all_eq_true.mpr (fun i hi => hc i (List.mem_range.mp hi))⟩

theorem six_mismatch_bits :
    ∀ e : Fin (halfSize 6 - 1), (sixMismatch false).testBit e =
      BlattnerAffine.boundaryLabelMismatch (halfSize 6 - 1) false true false e := by
  decide +kernel

private theorem six_origin_row :
    BlattnerAffine.boundaryRowAgrees 31
      (BlattnerAffine.boundaryComputedRow 31 (sixMismatch false).testBit (fun _ => false))
      [] (sixBase false) = true := by
  decide +kernel

private def sixColumnCheck (i : ℕ) : Bool := sixRowCheck 31 (sixMismatch false).testBit (sixColumns false) i

private theorem six_column_0 : sixColumnCheck 0 = true := by decide +kernel
private theorem six_column_1 : sixColumnCheck 1 = true := by decide +kernel
private theorem six_column_2 : sixColumnCheck 2 = true := by decide +kernel
private theorem six_column_3 : sixColumnCheck 3 = true := by decide +kernel
private theorem six_column_4 : sixColumnCheck 4 = true := by decide +kernel
private theorem six_column_5 : sixColumnCheck 5 = true := by decide +kernel
private theorem six_column_6 : sixColumnCheck 6 = true := by decide +kernel
private theorem six_column_7 : sixColumnCheck 7 = true := by decide +kernel
private theorem six_column_8 : sixColumnCheck 8 = true := by decide +kernel
private theorem six_column_9 : sixColumnCheck 9 = true := by decide +kernel
private theorem six_column_10 : sixColumnCheck 10 = true := by decide +kernel
private theorem six_column_11 : sixColumnCheck 11 = true := by decide +kernel
private theorem six_column_12 : sixColumnCheck 12 = true := by decide +kernel
private theorem six_column_13 : sixColumnCheck 13 = true := by decide +kernel
private theorem six_column_14 : sixColumnCheck 14 = true := by decide +kernel
private theorem six_column_15 : sixColumnCheck 15 = true := by decide +kernel
private theorem six_column_16 : sixColumnCheck 16 = true := by decide +kernel
private theorem six_column_17 : sixColumnCheck 17 = true := by decide +kernel
private theorem six_column_18 : sixColumnCheck 18 = true := by decide +kernel
private theorem six_column_19 : sixColumnCheck 19 = true := by decide +kernel
private theorem six_column_20 : sixColumnCheck 20 = true := by decide +kernel
private theorem six_column_21 : sixColumnCheck 21 = true := by decide +kernel
private theorem six_column_22 : sixColumnCheck 22 = true := by decide +kernel
private theorem six_column_23 : sixColumnCheck 23 = true := by decide +kernel
private theorem six_column_24 : sixColumnCheck 24 = true := by decide +kernel
private theorem six_column_25 : sixColumnCheck 25 = true := by decide +kernel
private theorem six_column_26 : sixColumnCheck 26 = true := by decide +kernel
private theorem six_column_27 : sixColumnCheck 27 = true := by decide +kernel
private theorem six_column_28 : sixColumnCheck 28 = true := by decide +kernel
private theorem six_column_29 : sixColumnCheck 29 = true := by decide +kernel

private theorem six_columns_rows (i : ℕ) (hi : i < 30) : sixColumnCheck i = true := by
  interval_cases i
  · exact six_column_0
  · exact six_column_1
  · exact six_column_2
  · exact six_column_3
  · exact six_column_4
  · exact six_column_5
  · exact six_column_6
  · exact six_column_7
  · exact six_column_8
  · exact six_column_9
  · exact six_column_10
  · exact six_column_11
  · exact six_column_12
  · exact six_column_13
  · exact six_column_14
  · exact six_column_15
  · exact six_column_16
  · exact six_column_17
  · exact six_column_18
  · exact six_column_19
  · exact six_column_20
  · exact six_column_21
  · exact six_column_22
  · exact six_column_23
  · exact six_column_24
  · exact six_column_25
  · exact six_column_26
  · exact six_column_27
  · exact six_column_28
  · exact six_column_29

theorem six_affine_rows :
    BlattnerAffine.boundaryAffineRowsAgree 31 (sixMismatch false).testBit
      (sixBase false) (sixColumns false) = true :=
  affineRowsAgree_of_parts 31 (sixMismatch false).testBit (sixBase false) (sixColumns false)
    six_origin_row six_columns_rows

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants


namespace BlattnerAffine

local notation "sixMismatch" => BlattnerAffine.mismatchSix
local notation "sixGenerated" => BlattnerAffine.generatedSix
local notation "sixRawOrigin" => BlattnerAffine.rawOrigin
local notation "sixRawColumns" => BlattnerAffine.rawColumns
local notation "sixOrigin" => BlattnerAffine.originSix
local notation "sixKernel" => BlattnerAffine.kernelSix
local notation "sixEvalWord" => BlattnerAffine.evalWord
local notation "sixBase" => BlattnerAffine.baseSix
local notation "sixColumns" => BlattnerAffine.columnsSix
local notation "sixPivots" => BlattnerAffine.pivotsSix
local notation "six_predict_eq_applyColumns" => BlattnerAffine.predict_eq_applyColumns

set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096

private theorem six_kernel_size :
    2 ^ (sixKernel false).length = 16384 := by decide +kernel

private theorem predict_zero_of_degree_le_three (h : ℕ) (k : ℕ → Bool)
    (base mask : ℕ) (columns : List ℕ)
    (hm : mask < 2^(h-1)) (hlen : columns.length = h-1) (hb : base < 2^(h-3))
    (hcol : columns.all (fun c => decide (c < 2^(h-3))) = true)
    (hag : BlattnerAffine.boundaryAffineRowsAgree h k base columns = true)
    (hd : (signed (fiberWord h k mask.testBit) 0 (2*h+1)).natDegree ≤ 3) :
    BlattnerAffine.boundaryPredict columns base mask = 0 := by
  have hlt := BlattnerAffine.boundaryPredict_lt (h-3) columns base mask hb
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp hcol c hc))
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.zero_testBit]
  by_cases hdegree : d < h-3
  · have hz : (signed (fiberWord h k mask.testBit) 0 (2*h+1)).coeff (d+4) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have H := BlattnerAffine.boundaryMatch_packed_prediction h k base mask columns hlen hm hag d hdegree
    rw [hz, Int.cast_zero] at H
    exact (show ∀ b : Bool, (0 : ZMod 8) = BlattnerAffine.boundaryFourBit b → b = false
      by decide) _ H
  · exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem six_has_certificate_coordinate (s : ℕ → ℤ)
    (hs : EdgeSigns s 6) (hl : ModFourLabel s 6 false true false)
    (hc : s (halfSize 6 - 2) = 1)
    (hd : (matchingPolynomial s 6).natDegree ≤ 3) :
    ∃ x < 16384, matchingPolynomial s 6 =
      signed (fiberWord 31 (sixMismatch false).testBit (sixGenerated false x).testBit) 0 63 := by
  obtain ⟨mask, hm, heq⟩ :=
    BlattnerAffine.boundaryFiber_of_decoded s 6 false true false (by decide) hs hl hc
      (sixMismatch false) six_mismatch_bits
  change mask < 2^30 at hm
  change matchingPolynomial s 6 = signed (fiberWord 31 (sixMismatch false).testBit mask.testBit) 0 63 at heq
  have hlen : (sixColumns false).length = 30 := by decide
  have hd' : (signed (fiberWord 31 (sixMismatch false).testBit mask.testBit) 0 63).natDegree ≤ 3 :=
    heq ▸ hd
  have hzero := predict_zero_of_degree_le_three 31 (sixMismatch false).testBit (sixBase false)
    mask (sixColumns false) hm hlen (by decide) (by decide) six_affine_rows hd'
  rw [six_predict_eq_applyColumns] at hzero
  obtain ⟨x, hx, he⟩ := affine_coordinates (sixColumns false) (sixPivots false) (sixBase false)
    mask (by rw [hlen]; exact hm) hzero
  change x < 2 ^ (sixKernel false).length at hx
  rw [six_kernel_size] at hx
  change mask = sixGenerated false x at he
  rw [he] at heq
  exact ⟨x, hx, heq⟩

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck0 : (List.range' 0 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck1 : (List.range' 2048 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck2 : (List.range' 4096 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck3 : (List.range' 6144 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck4 : (List.range' 8192 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck5 : (List.range' 10240 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck6 : (List.range' 12288 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

namespace BlattnerAffine

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sixCheck7 : (List.range' 14336 2048).all radialCheckSix = true := by
  decide +kernel

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

/-- The complete level-six certificate, split into the eight checked blocks. -/
theorem six_certificate_blocks :
    (List.range' 0 2048).all radialCheckSix = true ∧
    (List.range' 2048 2048).all radialCheckSix = true ∧
    (List.range' 4096 2048).all radialCheckSix = true ∧
    (List.range' 6144 2048).all radialCheckSix = true ∧
    (List.range' 8192 2048).all radialCheckSix = true ∧
    (List.range' 10240 2048).all radialCheckSix = true ∧
    (List.range' 12288 2048).all radialCheckSix = true ∧
    (List.range' 14336 2048).all radialCheckSix = true :=
  ⟨sixCheck0, sixCheck1, sixCheck2, sixCheck3,
    sixCheck4, sixCheck5, sixCheck6, sixCheck7⟩

private theorem six_certificate (x : ℕ) (hx : x < 16384) : radialCheckSix x = true := by
  have get (s : ℕ) (h : (List.range' s 2048).all radialCheckSix = true)
      (h₀ : s ≤ x) (h₁ : x < s + 2048) : radialCheckSix x = true :=
    List.all_eq_true.mp h x (List.mem_range'.mpr ⟨x-s, by omega, by omega⟩)
  by_cases h₀ : x < 2048
  · exact get 0 six_certificate_blocks.1 (by omega) (by omega)
  by_cases h₁ : x < 4096
  · exact get 2048 six_certificate_blocks.2.1 (by omega) (by omega)
  by_cases h₂ : x < 6144
  · exact get 4096 six_certificate_blocks.2.2.1 (by omega) (by omega)
  by_cases h₃ : x < 8192
  · exact get 6144 six_certificate_blocks.2.2.2.1 (by omega) (by omega)
  by_cases h₄ : x < 10240
  · exact get 8192 six_certificate_blocks.2.2.2.2.1 (by omega) (by omega)
  by_cases h₅ : x < 12288
  · exact get 10240 six_certificate_blocks.2.2.2.2.2.1 (by omega) (by omega)
  by_cases h₆ : x < 14336
  · exact get 12288 six_certificate_blocks.2.2.2.2.2.2.1 (by omega) (by omega)
  exact get 14336 six_certificate_blocks.2.2.2.2.2.2.2 (by omega) (by omega)

private theorem cubic_coeff_eq_zero_of_negated (s : ℕ → ℤ) (K : ℕ)
    (hz : (matchingPolynomial (fun i => -s i) K).coeff 3 = 0) :
    (matchingPolynomial s K).coeff 3 = 0 := by
  unfold matchingPolynomial at hz ⊢
  rw [signed_coeff_negate] at hz
  norm_num at hz
  exact hz

theorem quadratic_false_at_six (s : ℕ → ℤ)
    (hs : EdgeSigns s 6) (hl : ModFourLabel s 6 false true false)
    (hd : (matchingPolynomial s 6).natDegree ≤ 3) :
    (matchingPolynomial s 6).coeff 3 = 0 := by
  have core (s : ℕ → ℤ)
      (hs : EdgeSigns s 6) (hl : ModFourLabel s 6 false true false)
      (hd : (matchingPolynomial s 6).natDegree ≤ 3) (hp : s (halfSize 6 - 2) = 1) :
      (matchingPolynomial s 6).coeff 3 = 0 := by
    obtain ⟨x, hx, heq⟩ := six_has_certificate_coordinate s hs hl hp hd
    exact six_check_sound x (six_certificate x hx) (matchingPolynomial s 6) heq hd
  rcases hs (halfSize 6 - 2) (by decide) with hp | hn
  · exact core s hs hl hd hp
  · have hs' : EdgeSigns (fun i => -s i) 6 := by
      intro i hi
      rcases hs i hi with h | h <;> simp [h]
    have hd' : (matchingPolynomial (fun i => -s i) 6).natDegree ≤ 3 :=
      (matchingPolynomial_negate_degree s 6).trans_le hd
    have hz := core (fun i => -s i) hs' (mod_four_label_negate hl) hd' (by simp [hn])
    exact cubic_coeff_eq_zero_of_negated s 6 hz

theorem degree_three_remaining_large (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K)
    (hs : EdgeSigns s K) (hd : (matchingPolynomial s K).natDegree = 3) :
    7 ≤ K ∧ ModFourLabel s K false true false ∧ (8 : ℤ) ∣ (matchingPolynomial s K).coeff 3 := by
  obtain ⟨hlarge, hl, _, hdiv⟩ := degree_three_remaining s K hK hs hd
  have h₃ : (matchingPolynomial s K).coeff 3 ≠ 0 := by
    rw [← hd, ← leadingCoeff, leadingCoeff_ne_zero]
    intro hz
    simp [hz] at hd
  rcases hlarge with rfl | hlarge
  · exact (h₃ (quadratic_false_at_six s hs hl hd.le)).elim
  · exact ⟨hlarge, hl, hdiv hlarge⟩

end BlattnerAffine

end
