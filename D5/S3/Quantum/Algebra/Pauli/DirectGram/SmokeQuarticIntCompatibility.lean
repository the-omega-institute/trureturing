/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/SmokeQuarticIntCompatibility
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite common_integer_Grams_compatible consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/SmokeQuarticIntCompatibility.common_integer_Grams_compatible
   digest: Exact common_integer_Grams_compatible prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticIntLiterals
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/-! Full common-denominator compatibility, proved separately for each actual Gram. -/

namespace PauliDirectGramDraft.Quartic.Generated

private theorem scaled_extract_join {α} {xs ys : Array α} {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hl : xs.extract a b = ys.extract a b)
    (hr : xs.extract b c = ys.extract b c) :
    xs.extract a c = ys.extract a c := by
  have hx := Array.extract_append_extract (as := xs) (i := a) (j := b) (k := c)
  have hy := Array.extract_append_extract (as := ys) (i := a) (j := b) (k := c)
  simp only [Nat.min_eq_left hab, Nat.max_eq_right hbc] at hx hy
  rw [← hx, ← hy, hl, hr]

private theorem scaled_extract_complete {α} {xs ys : Array α} {n : Nat}
    (hx : xs.size = n) (hy : ys.size = n)
    (h : xs.extract 0 n = ys.extract 0 n) : xs = ys := by
  have hx' : xs.extract 0 n = xs := by rw [← hx, Array.extract_size]
  have hy' : ys.extract 0 n = ys := by rw [← hy, Array.extract_size]
  exact hx'.symm.trans (h.trans hy')

private theorem holo0_segment_00 :
    IntegerQuarticData.holo0.extract 0 256 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 0 256 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_01 :
    IntegerQuarticData.holo0.extract 256 512 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 256 512 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_02 :
    IntegerQuarticData.holo0.extract 512 768 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 512 768 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_03 :
    IntegerQuarticData.holo0.extract 768 1024 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 768 1024 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_04 :
    IntegerQuarticData.holo0.extract 1024 1280 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1024 1280 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_05 :
    IntegerQuarticData.holo0.extract 1280 1536 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1280 1536 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_06 :
    IntegerQuarticData.holo0.extract 1536 1792 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1536 1792 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_07 :
    IntegerQuarticData.holo0.extract 1792 2048 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1792 2048 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_08 :
    IntegerQuarticData.holo0.extract 2048 2304 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2048 2304 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_09 :
    IntegerQuarticData.holo0.extract 2304 2560 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2304 2560 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_10 :
    IntegerQuarticData.holo0.extract 2560 2816 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2560 2816 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_11 :
    IntegerQuarticData.holo0.extract 2816 3072 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2816 3072 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_12 :
    IntegerQuarticData.holo0.extract 3072 3328 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 3072 3328 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_13 :
    IntegerQuarticData.holo0.extract 3328 3584 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 3328 3584 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_14 :
    IntegerQuarticData.holo0.extract 3584 3840 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 3584 3840 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_15 :
    IntegerQuarticData.holo0.extract 3840 4096 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 3840 4096 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_16 :
    IntegerQuarticData.holo0.extract 4096 4352 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 4096 4352 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_segment_17 :
    IntegerQuarticData.holo0.extract 4352 4489 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 4352 4489 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  unfold LiteralData.holoGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem holo0_integer_size : IntegerQuarticData.holo0.size = 4489 := by
  unfold IntegerQuarticData.holo0 IntegerQuarticData.holo0Rows000 IntegerQuarticData.holo0Rows032 IntegerQuarticData.holo0Rows064
  simp only [Array.size_append]
  decide +kernel

private theorem holo0_raw_size : LiteralData.holoGram0.numerators.size = 4489 := by
  unfold LiteralData.holoGram0
  simp only [Array.size_append]
  decide +kernel

private theorem holo0_span_0_512 :
    IntegerQuarticData.holo0.extract 0 512 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 0 512 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_00 holo0_segment_01

private theorem holo0_span_512_1024 :
    IntegerQuarticData.holo0.extract 512 1024 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 512 1024 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_02 holo0_segment_03

private theorem holo0_span_0_1024 :
    IntegerQuarticData.holo0.extract 0 1024 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 0 1024 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_span_0_512 holo0_span_512_1024

private theorem holo0_span_1024_1536 :
    IntegerQuarticData.holo0.extract 1024 1536 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1024 1536 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_04 holo0_segment_05

private theorem holo0_span_1792_2304 :
    IntegerQuarticData.holo0.extract 1792 2304 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1792 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_07 holo0_segment_08

private theorem holo0_span_1536_2304 :
    IntegerQuarticData.holo0.extract 1536 2304 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1536 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_06 holo0_span_1792_2304

private theorem holo0_span_1024_2304 :
    IntegerQuarticData.holo0.extract 1024 2304 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 1024 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_span_1024_1536 holo0_span_1536_2304

private theorem holo0_span_0_2304 :
    IntegerQuarticData.holo0.extract 0 2304 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 0 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_span_0_1024 holo0_span_1024_2304

private theorem holo0_span_2304_2816 :
    IntegerQuarticData.holo0.extract 2304 2816 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2304 2816 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_09 holo0_segment_10

private theorem holo0_span_2816_3328 :
    IntegerQuarticData.holo0.extract 2816 3328 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2816 3328 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_11 holo0_segment_12

private theorem holo0_span_2304_3328 :
    IntegerQuarticData.holo0.extract 2304 3328 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2304 3328 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_span_2304_2816 holo0_span_2816_3328

private theorem holo0_span_3328_3840 :
    IntegerQuarticData.holo0.extract 3328 3840 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 3328 3840 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_13 holo0_segment_14

private theorem holo0_span_4096_4489 :
    IntegerQuarticData.holo0.extract 4096 4489 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 4096 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_16 holo0_segment_17

private theorem holo0_span_3840_4489 :
    IntegerQuarticData.holo0.extract 3840 4489 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 3840 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_segment_15 holo0_span_4096_4489

private theorem holo0_span_3328_4489 :
    IntegerQuarticData.holo0.extract 3328 4489 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 3328 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_span_3328_3840 holo0_span_3840_4489

private theorem holo0_span_2304_4489 :
    IntegerQuarticData.holo0.extract 2304 4489 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 2304 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_span_2304_3328 holo0_span_3328_4489

private theorem holo0_span_0_4489 :
    IntegerQuarticData.holo0.extract 0 4489 =
      (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int))).extract 0 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) holo0_span_0_2304 holo0_span_2304_4489

private theorem holo0_scaled :
    integerGrams.holoNumerators[0]! =
      directData.holoGrams[0]!.numerators.map
        (fun x => x * (integerGrams.holoMultipliers[0]! : Int)) := by
  change IntegerQuarticData.holo0 = (LiteralData.holoGram0.numerators.map (fun x => x * (124480700694 : Int)))
  apply scaled_extract_complete holo0_integer_size
      (by simpa only [Array.size_map] using holo0_raw_size)
  exact holo0_span_0_4489

private theorem mixed0_segment_00 :
    IntegerQuarticData.mixed0.extract 0 256 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 0 256 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_01 :
    IntegerQuarticData.mixed0.extract 256 512 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 256 512 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_02 :
    IntegerQuarticData.mixed0.extract 512 768 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 512 768 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_03 :
    IntegerQuarticData.mixed0.extract 768 1024 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 768 1024 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_04 :
    IntegerQuarticData.mixed0.extract 1024 1280 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1024 1280 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_05 :
    IntegerQuarticData.mixed0.extract 1280 1536 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1280 1536 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_06 :
    IntegerQuarticData.mixed0.extract 1536 1792 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1536 1792 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_07 :
    IntegerQuarticData.mixed0.extract 1792 2048 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1792 2048 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_08 :
    IntegerQuarticData.mixed0.extract 2048 2304 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2048 2304 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_09 :
    IntegerQuarticData.mixed0.extract 2304 2560 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2304 2560 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_10 :
    IntegerQuarticData.mixed0.extract 2560 2816 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2560 2816 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_11 :
    IntegerQuarticData.mixed0.extract 2816 3072 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2816 3072 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_12 :
    IntegerQuarticData.mixed0.extract 3072 3328 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 3072 3328 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_13 :
    IntegerQuarticData.mixed0.extract 3328 3584 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 3328 3584 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_14 :
    IntegerQuarticData.mixed0.extract 3584 3840 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 3584 3840 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_15 :
    IntegerQuarticData.mixed0.extract 3840 4096 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 3840 4096 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_16 :
    IntegerQuarticData.mixed0.extract 4096 4352 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 4096 4352 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_segment_17 :
    IntegerQuarticData.mixed0.extract 4352 4489 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 4352 4489 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  unfold LiteralData.mixedGram0
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed0_integer_size : IntegerQuarticData.mixed0.size = 4489 := by
  unfold IntegerQuarticData.mixed0 IntegerQuarticData.mixed0Rows000 IntegerQuarticData.mixed0Rows032 IntegerQuarticData.mixed0Rows064
  simp only [Array.size_append]
  decide +kernel

private theorem mixed0_raw_size : LiteralData.mixedGram0.numerators.size = 4489 := by
  unfold LiteralData.mixedGram0
  simp only [Array.size_append]
  decide +kernel

private theorem mixed0_span_0_512 :
    IntegerQuarticData.mixed0.extract 0 512 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 0 512 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_00 mixed0_segment_01

private theorem mixed0_span_512_1024 :
    IntegerQuarticData.mixed0.extract 512 1024 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 512 1024 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_02 mixed0_segment_03

private theorem mixed0_span_0_1024 :
    IntegerQuarticData.mixed0.extract 0 1024 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 0 1024 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_span_0_512 mixed0_span_512_1024

private theorem mixed0_span_1024_1536 :
    IntegerQuarticData.mixed0.extract 1024 1536 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1024 1536 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_04 mixed0_segment_05

private theorem mixed0_span_1792_2304 :
    IntegerQuarticData.mixed0.extract 1792 2304 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1792 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_07 mixed0_segment_08

private theorem mixed0_span_1536_2304 :
    IntegerQuarticData.mixed0.extract 1536 2304 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1536 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_06 mixed0_span_1792_2304

private theorem mixed0_span_1024_2304 :
    IntegerQuarticData.mixed0.extract 1024 2304 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 1024 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_span_1024_1536 mixed0_span_1536_2304

private theorem mixed0_span_0_2304 :
    IntegerQuarticData.mixed0.extract 0 2304 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 0 2304 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_span_0_1024 mixed0_span_1024_2304

private theorem mixed0_span_2304_2816 :
    IntegerQuarticData.mixed0.extract 2304 2816 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2304 2816 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_09 mixed0_segment_10

private theorem mixed0_span_2816_3328 :
    IntegerQuarticData.mixed0.extract 2816 3328 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2816 3328 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_11 mixed0_segment_12

private theorem mixed0_span_2304_3328 :
    IntegerQuarticData.mixed0.extract 2304 3328 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2304 3328 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_span_2304_2816 mixed0_span_2816_3328

private theorem mixed0_span_3328_3840 :
    IntegerQuarticData.mixed0.extract 3328 3840 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 3328 3840 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_13 mixed0_segment_14

private theorem mixed0_span_4096_4489 :
    IntegerQuarticData.mixed0.extract 4096 4489 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 4096 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_16 mixed0_segment_17

private theorem mixed0_span_3840_4489 :
    IntegerQuarticData.mixed0.extract 3840 4489 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 3840 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_segment_15 mixed0_span_4096_4489

private theorem mixed0_span_3328_4489 :
    IntegerQuarticData.mixed0.extract 3328 4489 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 3328 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_span_3328_3840 mixed0_span_3840_4489

private theorem mixed0_span_2304_4489 :
    IntegerQuarticData.mixed0.extract 2304 4489 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 2304 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_span_2304_3328 mixed0_span_3328_4489

private theorem mixed0_span_0_4489 :
    IntegerQuarticData.mixed0.extract 0 4489 =
      (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int))).extract 0 4489 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed0_span_0_2304 mixed0_span_2304_4489

private theorem mixed0_scaled :
    integerGrams.mixedNumerators[0]! =
      directData.mixedGrams[0]!.numerators.map
        (fun x => x * (integerGrams.mixedMultipliers[0]! : Int)) := by
  change IntegerQuarticData.mixed0 = (LiteralData.mixedGram0.numerators.map (fun x => x * (33055682478 : Int)))
  apply scaled_extract_complete mixed0_integer_size
      (by simpa only [Array.size_map] using mixed0_raw_size)
  exact mixed0_span_0_4489

private theorem mixed1_segment_00 :
    IntegerQuarticData.mixed1.extract 0 256 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 0 256 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed1
  unfold LiteralData.mixedGram1
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed1_segment_01 :
    IntegerQuarticData.mixed1.extract 256 512 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 256 512 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed1
  unfold LiteralData.mixedGram1
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed1_segment_02 :
    IntegerQuarticData.mixed1.extract 512 768 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 512 768 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed1
  unfold LiteralData.mixedGram1
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed1_segment_03 :
    IntegerQuarticData.mixed1.extract 768 1024 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 768 1024 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed1
  unfold LiteralData.mixedGram1
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed1_segment_04 :
    IntegerQuarticData.mixed1.extract 1024 1280 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 1024 1280 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed1
  unfold LiteralData.mixedGram1
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed1_segment_05 :
    IntegerQuarticData.mixed1.extract 1280 1536 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 1280 1536 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed1
  unfold LiteralData.mixedGram1
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed1_segment_06 :
    IntegerQuarticData.mixed1.extract 1536 1600 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 1536 1600 := by
  rw [← Array.map_extract]
  unfold IntegerQuarticData.mixed1
  unfold LiteralData.mixedGram1
  simp only [Array.extract_append, Array.size_append, Array.map_append]
  decide +kernel

private theorem mixed1_integer_size : IntegerQuarticData.mixed1.size = 1600 := by
  unfold IntegerQuarticData.mixed1
  simp only [Array.size_append]
  decide +kernel

private theorem mixed1_raw_size : LiteralData.mixedGram1.numerators.size = 1600 := by
  unfold LiteralData.mixedGram1
  simp only [Array.size_append]
  decide +kernel

private theorem mixed1_span_256_768 :
    IntegerQuarticData.mixed1.extract 256 768 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 256 768 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed1_segment_01 mixed1_segment_02

private theorem mixed1_span_0_768 :
    IntegerQuarticData.mixed1.extract 0 768 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 0 768 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed1_segment_00 mixed1_span_256_768

private theorem mixed1_span_768_1280 :
    IntegerQuarticData.mixed1.extract 768 1280 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 768 1280 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed1_segment_03 mixed1_segment_04

private theorem mixed1_span_1280_1600 :
    IntegerQuarticData.mixed1.extract 1280 1600 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 1280 1600 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed1_segment_05 mixed1_segment_06

private theorem mixed1_span_768_1600 :
    IntegerQuarticData.mixed1.extract 768 1600 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 768 1600 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed1_span_768_1280 mixed1_span_1280_1600

private theorem mixed1_span_0_1600 :
    IntegerQuarticData.mixed1.extract 0 1600 =
      (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int))).extract 0 1600 :=
  scaled_extract_join (by decide +kernel) (by decide +kernel) mixed1_span_0_768 mixed1_span_768_1600

private theorem mixed1_scaled :
    integerGrams.mixedNumerators[1]! =
      directData.mixedGrams[1]!.numerators.map
        (fun x => x * (integerGrams.mixedMultipliers[1]! : Int)) := by
  change IntegerQuarticData.mixed1 = (LiteralData.mixedGram1.numerators.map (fun x => x * (422476915 : Int)))
  apply scaled_extract_complete mixed1_integer_size
      (by simpa only [Array.size_map] using mixed1_raw_size)
  exact mixed1_span_0_1600

private theorem holo1_scaled :
    integerGrams.holoNumerators[1]! =
      directData.holoGrams[1]!.numerators.map
        (fun x => x * (integerGrams.holoMultipliers[1]! : Int)) := by
  decide +kernel

private theorem holo2_scaled :
    integerGrams.holoNumerators[2]! =
      directData.holoGrams[2]!.numerators.map
        (fun x => x * (integerGrams.holoMultipliers[2]! : Int)) := by
  decide +kernel

private theorem holo3_scaled :
    integerGrams.holoNumerators[3]! =
      directData.holoGrams[3]!.numerators.map
        (fun x => x * (integerGrams.holoMultipliers[3]! : Int)) := by
  decide +kernel

private theorem holo4_scaled :
    integerGrams.holoNumerators[4]! =
      directData.holoGrams[4]!.numerators.map
        (fun x => x * (integerGrams.holoMultipliers[4]! : Int)) := by
  decide +kernel

private theorem mixed2_scaled :
    integerGrams.mixedNumerators[2]! =
      directData.mixedGrams[2]!.numerators.map
        (fun x => x * (integerGrams.mixedMultipliers[2]! : Int)) := by
  decide +kernel

private theorem mixed3_scaled :
    integerGrams.mixedNumerators[3]! =
      directData.mixedGrams[3]!.numerators.map
        (fun x => x * (integerGrams.mixedMultipliers[3]! : Int)) := by
  decide +kernel

private theorem mixed4_scaled :
    integerGrams.mixedNumerators[4]! =
      directData.mixedGrams[4]!.numerators.map
        (fun x => x * (integerGrams.mixedMultipliers[4]! : Int)) := by
  decide +kernel

theorem common_integer_Grams_compatible : integerGrams.Compatible directData := by
  unfold CommonGramNumerators.Compatible
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro r
    change Fin 5 at r
    fin_cases r
    · exact ⟨by decide +kernel, by decide +kernel, holo0_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, holo1_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, holo2_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, holo3_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, holo4_scaled⟩
  · intro r
    change Fin 5 at r
    fin_cases r
    · exact ⟨by decide +kernel, by decide +kernel, mixed0_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, mixed1_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, mixed2_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, mixed3_scaled⟩
    · exact ⟨by decide +kernel, by decide +kernel, mixed4_scaled⟩

end PauliDirectGramDraft.Quartic.Generated
